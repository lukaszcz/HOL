structure benchLib :> benchLib =
struct

open Abbrev HolKernel

val ERR = mk_HOL_ERR "benchLib"

(* Force the post-boss carrier registrations into every benchmark image. *)
val _ =
  (intLinarith.instance, realLinarith.instance, ratLinarith.instance)

type provenance = {file : string, line : int, commit : string}

datatype tactic_id =
    Simp
  | Auto
  | Blast
  | Force
  | Fastforce
  | Safe
  | Clarify
  | Clarsimp
  | Aesop
  | Metis
  | Linarith
  | Arith
  | Presburger

type named_thm = {name : string, theorem : thm}

datatype rule_strength = SafeRule | UnsafeRule

datatype method_arg =
    RewriteAdd of named_thm
  | RewriteAddBottomUp of named_thm
  | ParameterRewrite of named_thm
  | RewriteDelete of string
  | SplitAdd of named_thm
  | IntroAdd of rule_strength * named_thm
  | ElimAdd of rule_strength * named_thm
  | DestAdd of rule_strength * named_thm
  | CongruenceAdd of named_thm
  | FactAdd of named_thm
  | DefinitionAdd of named_thm
  | IffAdd of named_thm
  | Ambient of method_arg

datatype method_recipe =
    Invoke of tactic_id * method_arg list
  | Then of method_recipe * method_recipe
  | AllGoals of method_recipe * method_recipe
  | Repeat of method_recipe

type exclusion = {name : string, theorem : thm}

type source_goal = {
  id : string,
  goal : term,
  source_method : string,
  provenance : provenance,
  representative : bool
}

type corpus_goal = {
  id : string,
  goal : term,
  source_method : string,
  recipe : method_recipe,
  excl : exclusion list,
  provenance : provenance,
  representative : bool
}

datatype outcome = SOLVED of Time.time | TIMEOUT | FAILED of string

datatype cause =
    AcceptedGap
  | EngineLimitation
  | Restatement
  | TranslationGap
  | UnderIteration

type shortfall = {
  id : string,
  cause : cause,
  date : string,
  note : string
}

type family_result = {
  gated : (string * outcome) list,
  work : (string * searchWork.work) list,
  preparation : (string * Time.time) list,
  battery : (string * tactic_id * outcome) list
}

val default_budget =
  case Option.mapPartial Int.fromString
         (OS.Process.getEnv "HOLBENCHBUDGET") of
      SOME seconds =>
        if seconds > 0 then Time.fromSeconds (LargeInt.fromInt seconds)
        else Time.fromSeconds 30
    | NONE => Time.fromSeconds 30

fun selftest_level () =
  case OS.Process.getEnv "HOLSELFTESTLEVEL" of
      NONE => 1
    | SOME text =>
        (case Int.fromString text of SOME level => level | NONE => 1)

fun tactic_name Simp = "simp"
  | tactic_name Auto = "AUTO_TAC"
  | tactic_name Blast = "BLAST_TAC"
  | tactic_name Force = "FORCE_TAC"
  | tactic_name Fastforce = "FASTFORCE_TAC"
  | tactic_name Safe = "SAFE_TAC"
  | tactic_name Clarify = "CLARIFY_TAC"
  | tactic_name Clarsimp = "CLARSIMP_TAC"
  | tactic_name Aesop = "AESOP_TAC"
  | tactic_name Metis = "AMBIENT_METIS_TAC"
  | tactic_name Linarith = "LINARITH_TAC"
  | tactic_name Arith = "LINARITH_TAC else presburger"
  | tactic_name Presburger = "presburger"

fun strength_name SafeRule = "safe"
  | strength_name UnsafeRule = "unsafe"

fun named_arg constructor ({name, ...} : named_thm) =
  constructor ^ "(" ^ name ^ ")"

fun strength_arg constructor strength ({name, ...} : named_thm) =
  constructor ^ "-" ^ strength_name strength ^ "(" ^ name ^ ")"

fun method_arg_name (RewriteAdd theorem) = named_arg "rewrite" theorem
  | method_arg_name (RewriteAddBottomUp theorem) =
      named_arg "rewrite-bottom-up" theorem
  | method_arg_name (ParameterRewrite theorem) =
      named_arg "parameter-rewrite" theorem
  | method_arg_name (RewriteDelete name) = "rewrite-delete(" ^ name ^ ")"
  | method_arg_name (SplitAdd theorem) = named_arg "split" theorem
  | method_arg_name (IntroAdd (strength, theorem)) =
      strength_arg "intro" strength theorem
  | method_arg_name (ElimAdd (strength, theorem)) =
      strength_arg "elim" strength theorem
  | method_arg_name (DestAdd (strength, theorem)) =
      strength_arg "dest" strength theorem
  | method_arg_name (CongruenceAdd theorem) = named_arg "cong" theorem
  | method_arg_name (FactAdd theorem) = named_arg "fact" theorem
  | method_arg_name (DefinitionAdd theorem) = named_arg "definition" theorem
  | method_arg_name (IffAdd theorem) = named_arg "iff" theorem
  | method_arg_name (Ambient argument) = method_arg_name argument

fun recipe_name recipe =
  let
    fun render (Invoke (tactic_id, args)) =
          tactic_name tactic_id ^
          (if null args then ""
           else "[" ^ String.concatWith ", " (map method_arg_name args) ^
                "]")
      | render (Then (left, right)) =
          "then(" ^ render left ^ ", " ^ render right ^ ")"
      | render (AllGoals (left, right)) =
          "all-goals(" ^ render left ^ ", " ^ render right ^ ")"
      | render (Repeat inner) = "repeat(" ^ render inner ^ ")"
  in
    render recipe
  end

fun recipe_uses predicate (Invoke (tactic_id, _)) = predicate tactic_id
  | recipe_uses predicate (Then (left, right)) =
      recipe_uses predicate left orelse recipe_uses predicate right
  | recipe_uses predicate (AllGoals (left, right)) =
      recipe_uses predicate left orelse recipe_uses predicate right
  | recipe_uses predicate (Repeat inner) = recipe_uses predicate inner

fun recipe_has_tactic wanted = recipe_uses (equal wanted)

fun cause_name AcceptedGap = "accepted-gap"
  | cause_name EngineLimitation = "engine-limitation"
  | cause_name Restatement = "restatement"
  | cause_name TranslationGap = "translation-gap"
  | cause_name UnderIteration = "under-iteration"

fun outcome_solved (SOLVED _) = true
  | outcome_solved _ = false

fun outcome_text (SOLVED elapsed) = "solved:" ^ Time.toString elapsed
  | outcome_text TIMEOUT = "timeout"
  | outcome_text (FAILED message) = "failed:" ^ message

fun diagnostic_output text =
  case OS.Process.getEnv "HOLBENCHDIAGNOSTICS" of
      NONE => ()
    | SOME "1" => TextIO.print text
    | SOME path =>
        let
          val stream = TextIO.openAppend path
          val _ = TextIO.output (stream, text)
        in
          TextIO.closeOut stream
        end

fun diagnostics_enabled () =
  Option.isSome (OS.Process.getEnv "HOLBENCHDIAGNOSTICS")

fun claset_names name = name :: clasimpLib.installed_iff_rule_names name

(* The view of the product type the translation needs: [prod.case],
   [prod.collapse], [split_paired_All] and [split_paired_Ex] are [simp]
   in Isabelle, and [prod_eq_iff] is the equation it states a pair
   equality by.  This is translation support, not a corpus theorem or a
   persistent simpset change. *)
val translation_frag =
  simpLib.name_ss "bench-translation-base"
    (simpLib.rewrites
       [pairTheory.UNCURRY_DEF, pairTheory.PAIR, pairTheory.FORALL_PROD,
       pairTheory.EXISTS_PROD, pairTheory.PAIR_FST_SND_EQ])
val translation_frag = simpLib.register_frag translation_frag

(* Each primitive set operation with the membership rewrite Isabelle
   states it by.  Isabelle carries the rewrites -- [Un_iff], [Int_iff]
   and [Diff_iff] are [simp] in Set.thy -- and not the defining
   equations, and the difference is not cosmetic: unfolding a definition
   replaces the operator by a set comprehension, and every rule that
   takes a union apart, in the claset and in the simpset alike, keys on
   the operator.  Where the union sits under a constant no membership
   rewrite reaches into -- [Sigma (I UNION J) C] -- the comprehension is
   simply lost work, and [blast] is left with a goal it has no rule for.
   So the definition is supplied exactly where the goal being measured
   is the membership rewrite itself, which withholds it and leaves the
   definition the only thing to reason from. *)
val primitive_definitions =
  [(pred_setTheory.UNION_DEF, pred_setTheory.IN_UNION),
   (pred_setTheory.INTER_DEF, pred_setTheory.IN_INTER),
   (pred_setTheory.DIFF_DEF, pred_setTheory.IN_DIFF)]

(* Legacy Excl uses Thy.Name, not the kernel's Thy$Name spelling used
   by the corpus and claset. Keep it literal (and silent for a claset-only
   rule); ExclX would instead require a matching simplifier target. *)
fun rewrite_exclusion name =
  markerLib.Excl
    (case String.fields (equal #"$") name of
         [thy, rule] => thy ^ "." ^ rule
       | _ => name)

fun classical_controls exclusions =
  List.concat
    (map
      (fn ({name, ...} : exclusion) =>
        map clasetLib.Del (claset_names name))
      exclusions)

local
  (* An eta-shaped binder can still fail the conversion's freshness
     check. Keep the original proof conversion for any candidate. *)
  fun has_beta_eta_candidate term =
    case Term.dest_term term of
        COMB (operator, operand) =>
          Term.is_abs operator orelse has_beta_eta_candidate operator
          orelse has_beta_eta_candidate operand
      | LAMB (binder, body) =>
          (Term.is_comb body andalso Term.aconv binder (Term.rand body))
          orelse has_beta_eta_candidate body
      | _ => false
in
  fun beta_eta_normalise term =
    if has_beta_eta_candidate term then
      boolSyntax.rhs
        (Thm.concl
          (Conv.QCONV
            (Conv.REDEPTH_CONV
              (Conv.ORELSEC (Thm.BETA_CONV, Drule.ETA_CONV))) term))
    else term
end

fun strip_normal_truth_equivalence term =
  if boolSyntax.is_eq term then
    let
      val (left, right) = boolSyntax.dest_eq term
    in
      if Term.aconv right boolSyntax.T then left
      else if Term.aconv left boolSyntax.T then right
      else term
    end
  else term

fun strip_truth_equivalence term =
  strip_normal_truth_equivalence (beta_eta_normalise term)

(* A statement is unchanged when a conjunction or a disjunction is
   reordered, when an equation or an equivalence is turned round, and
   when its free variables or its type variables are renamed.  A
   supplied theorem that is the goal under those symmetries is the
   goal, and comparing
   the two terms as written misses it: a translation lemma whose
   conjuncts happen to stand in the other order would close its own
   goal with nothing to report.

   The quotient is by symmetries only, so two terms with the same
   normal form do state the same thing.  It is incomplete in the other
   direction: the renaming is read off the term before the reordering,
   so two statements whose free variables first occur in different
   orders are not identified.  That direction is the safe one -- a
   missed identification leaves the syntactic comparison in charge,
   and an identification that fires drops a citation, which can only
   ask HOL4 for more.

   A statement is polymorphic in its type variables as it is general in
   its free ones, so they are numbered too: [LIST_TO_SET_MAP] at
   [f : 'a -> 'b] states the goal that calls the same function's type
   ['b -> 'a], turned round. *)
fun type_variables_lr term =
  let
    fun of_type (ty, seen) =
      if Type.is_vartype ty then
        if Lib.mem ty seen then seen else ty :: seen
      else List.foldl of_type seen (#2 (Type.dest_type ty))
    fun of_term (current, seen) =
      case Term.dest_term current of
          VAR (_, ty) => of_type (ty, seen)
        | CONST {Ty, ...} => of_type (Ty, seen)
        | COMB (rator, rand) => of_term (rand, of_term (rator, seen))
        | LAMB (binder, body) => of_term (body, of_term (binder, seen))
  in
    List.rev (of_term (term, []))
  end

fun rename_free term =
  let
    fun numbered_type (variable, (index, substitution)) =
      (index + 1,
       (variable |-> Type.mk_vartype ("'bench" ^ Int.toString index)) ::
       substitution)
    val (_, types) =
      List.foldl numbered_type (0, []) (type_variables_lr term)
    val term = Term.inst types term
    fun numbered (variable, (index, substitution)) =
      (index + 1,
       (variable |->
          Term.mk_var
            ("%bench" ^ Int.toString index, Term.type_of variable)) ::
       substitution)
    val (_, substitution) =
      List.foldl numbered (0, []) (Term.free_vars_lr term)
  in
    Term.subst substitution term
  end

fun symmetry_normalise term =
  case Term.dest_term term of
      COMB (operator, operand) =>
        let
          fun ordinary () =
            let
              val operator' = symmetry_normalise operator
              val operand' = symmetry_normalise operand
            in
              if Portable.pointer_eq (operator, operator') andalso
                 Portable.pointer_eq (operand, operand')
              then term
              else Term.mk_comb (operator', operand')
            end
          fun sorted strip rebuild =
            rebuild (Listsort.sort Term.compare
              (map symmetry_normalise (strip term)))
        in
          if Term.is_comb operator then
            let val (head, left) = Term.dest_comb operator
            in
              if Term.same_const head boolSyntax.conjunction then
                sorted boolSyntax.strip_conj boolSyntax.list_mk_conj
              else if Term.same_const head boolSyntax.disjunction then
                sorted boolSyntax.strip_disj boolSyntax.list_mk_disj
              else if Term.same_const head boolSyntax.equality then
                let
                  val left' = symmetry_normalise left
                  val right' = symmetry_normalise operand
                in
                  case Term.compare (left', right') of
                      GREATER => boolSyntax.mk_eq (right', left')
                    | _ => boolSyntax.mk_eq (left', right')
                end
              else ordinary ()
            end
          else ordinary ()
        end
    | LAMB (variable, body) =>
        (* dest_term may choose a fresh binder to avoid capture. *)
        Term.mk_abs (variable, symmetry_normalise body)
    | _ => term

(* Isabelle has no predecessor constant -- src/HOL/Nat.thy writes the
   predecessor as [n - 1] throughout -- so a translated goal spells an
   index one below another that way where a HOL4 rule spells it
   [PRE n].  The layer's simpset carries the step between the two, so
   they are one term to every tactic that reads a rule, and a
   comparison that counted them as two statements would let a rule be
   the goal in one spelling and not in the other. *)
val predecessor = prim_mk_const {Thy = "prim_rec", Name = "PRE"}

fun predecessor_normalise term =
  case Term.dest_term term of
      COMB (rator, rand) =>
        let
          val rand = predecessor_normalise rand
        in
          if Term.is_const rator andalso Term.same_const rator predecessor
          then numSyntax.mk_minus (rand, numSyntax.term_of_int 1)
          else Term.mk_comb (predecessor_normalise rator, rand)
        end
    | LAMB (variable, body) =>
        Term.mk_abs (variable, predecessor_normalise body)
    | _ => term

fun statement_symmetry_normal_form term =
  let
    val term =
      if Term.free_in predecessor term then predecessor_normalise term
      else term
  in
    symmetry_normalise (rename_free term)
  end

fun statement_normal_form term =
  statement_symmetry_normal_form (beta_eta_normalise term)

(* A rule and the goal can state the same thing and still not look
   alike.  A corpus goal wears the translation's constants and a library
   rule wears HOL4's: [source_lexord] is [LLEX] by definition, so a
   rule about LLEX is the goal of a source_lexord statement, and a
   comparison that reads only the two terms cannot see it.  The
   translation's definitions are ambient for every goal already, so
   comparing under them grants the measurement nothing new; what it
   catches is a rule that closes a goal by recognition through the
   wrapper.

   The context is installed rather than read here, because the
   translation theory is built above this module.  Nothing installed
   means the plain syntactic comparison. *)
val definitional_context : thm list ref = ref []

fun memoized_unfolding definitions =
  memoUtil.keyed_memo
    (fn previous => fn implicit => Portable.pointer_eq (previous, implicit))
    (fn implicit =>
      Conv.QCONV (Rewrite.GEN_REWRITE_CONV Conv.ONCE_DEPTH_CONV
        implicit definitions))

val definitional_conversion = ref (memoized_unfolding [])

(* The names the context defines.  A term mentioning none of them
   unfolds to itself, and the comparison below is called once per
   ambient rule per goal, so recognising that case by a constant scan is
   what keeps the sweep affordable. *)
val definitional_heads : string HOLset.set ref =
  ref (HOLset.empty String.compare)

fun forall_body term =
  if boolSyntax.is_forall term then snd (boolSyntax.strip_forall term)
  else term

fun defined_head theorem =
  let
    val body = forall_body (Thm.concl theorem)
    val (_, equation) = boolSyntax.strip_imp_only body
    val (left, _) = boolSyntax.dest_eq equation
    val (head, _) = boolSyntax.strip_comb left
  in
    SOME (#1 (Term.dest_const head))
  end
  handle HOL_ERR _ => NONE

type 'a susp = 'a Portable.HOLSusp.susp
type symmetry_term = term * term susp
type stripped_reading =
  term option * (int * bool susp) susp * symmetry_term
type premise_groups = symmetry_term list susp list

datatype citation_reading =
    WholeCitation
  | CitationPart of term option * stripped_reading susp

type prepared_citation =
  {statement : term, head : term option,
   contentless : bool susp, whole : stripped_reading susp,
   readings : (premise_groups * citation_reading) seq.seq}
type comparison_statement = prepared_citation * (unit -> prepared_citation)

(* Each ambient sweep compares the same goal against many theorems. *)
val goal_comparison :
    (term * Rewrite.rewrites * (comparison_statement -> bool)) option ref =
    ref NONE

fun set_definitional_context theorems =
  (goal_comparison := NONE;
   definitional_conversion := memoized_unfolding theorems;
   definitional_context := theorems;
   definitional_heads :=
     HOLset.addList
       (HOLset.empty String.compare, List.mapPartial defined_head theorems))

fun mentions_constant_names heads term =
  let
    fun mentions current =
      case Term.dest_term current of
          CONST {Name, ...} => HOLset.member (heads, Name)
        | COMB (rator, rand) => mentions rator orelse mentions rand
        | LAMB (_, body) => mentions body
        | _ => false
  in
    mentions term
  end

(* Bounded rather than exhaustive: one pass strips one wrapper, and a
   wrapper over a wrapper needs as many passes as it has layers.  A
   fixed fuel cannot diverge on a recursive equation, which an
   unbounded rewrite could. *)
val unfolding_passes = 5

fun unfold_with make_conversion rewrites term =
  let
    val conversion = make_conversion rewrites
    fun pass current 0 = current
      | pass current fuel =
          let
            val next = boolSyntax.rhs (Thm.concl (conversion current))
          in
            if Term.aconv next current then current
            else pass next (fuel - 1)
          end
  in
    pass term unfolding_passes
  end
  handle HOL_ERR _ => term

fun unfold term =
  unfold_with (!definitional_conversion) (Rewrite.implicit_rewrites ()) term

fun unfolded term =
  if List.null (!definitional_context) orelse
     not (mentions_constant_names (!definitional_heads) term)
  then term
  else unfold term

fun definitional_theorems () = !definitional_context

(* Unfolding a definition against itself leaves [t = t], and every
   vacuous statement matches every other.  A comparison of two of them
   says nothing, so the unfolded reading is only consulted when it still
   has content. *)
fun contentless term =
  let
    val body = forall_body term
    val (_, conclusion) = boolSyntax.strip_imp_only body
  in
    Term.aconv conclusion boolSyntax.T orelse
    (case total boolSyntax.dest_eq conclusion of
         SOME (left, right) => Term.aconv left right
       | NONE => false)
  end

(* A citation and a goal can be one statement written two ways: the
   quantifier prefix differs, the premises stand in a different order,
   or the citation states the goal alongside other conjuncts.
   Stripping only the citation and comparing what is left against the
   whole goal therefore sees a citation that is a premise-free goal and
   misses one that is a goal carrying premises.

   So the citation is read every way a rule is read from it -- prefix
   off, premises accumulated, conjunction split, since a conjunctive
   rule enters the simpset as one rewrite per conjunct -- and it is the
   goal when one of those readings has the goal's conclusion and every
   premise it carries is one the goal carries too.  Coverage runs that
   way only: a reading with fewer premises is stronger than the goal and
   supplies it outright, while one with a premise the goal does not have
   leaves work and is not the goal.

   A prefix is not always one prefix.  A rule can quantify what its
   premise speaks about, discharge it, and quantify again over what is
   left -- [!x s. x NOTIN s ==> !t. s SUBSET x INSERT t <=> s SUBSET t]
   -- and taking the prefix off once leaves the inner one standing in
   the conclusion, where it is nothing the goal says, and the rule
   would not be read as stating the goal at all.  So a reading with
   premises is read on beyond them, for as
   often as a prefix reappears.  The readings that stop there are kept
   beside the ones that go on, because a conclusion that is the whole
   goal is a reading of it in its own right and reading past its prefix
   loses it.  Moving a prefix out past a premise is an equivalence, so
   this adds readings without admitting any statement the rule does not
   make. *)
fun prepare_symmetry normal_form term =
  (term, Portable.HOLSusp.delay (fn () => normal_form term))

(* PRE cannot be used as a rigid head because its symmetry normal form
   changes its head. *)
fun rigid_head term =
  if Term.is_comb term then rigid_head (Term.rator term)
  else if Term.is_const term andalso not (Term.same_const term predecessor)
  then SOME term
  else NONE

(* Stripping a truth equivalence can expose a different head. *)
fun citation_head term =
  case rigid_head term of
      SOME head =>
        if Term.same_const head boolSyntax.equality then NONE else SOME head
    | NONE => NONE

fun prepare_stripped term =
  let
    open Portable.HOLSusp
    val size = delay (fn () =>
      (Term.term_size term, delay (fn () => Term.free_in predecessor term)))
  in
    (rigid_head term, size,
     prepare_symmetry statement_symmetry_normal_form term)
  end

fun prepare_normal term =
  prepare_stripped (strip_normal_truth_equivalence term)

fun statement_parts term =
  boolSyntax.strip_imp_only (forall_body term)

fun prepare_citation statement : prepared_citation =
  let
    open Portable.HOLSusp
    fun normal_reading term =
      delay (fn () => prepare_normal (beta_eta_normalise term))

    (* The lazy traversal preserves conjunct and nested-prefix order and
       stops at the first matching reading. Premises are shared across
       conjuncts and prepared only once a conclusion matches. *)
    fun read inherited term rest =
      let
        val (premises, conclusion) = statement_parts term
        val inherited =
          if null premises then inherited
          else delay (fn () =>
            map (prepare_symmetry statement_normal_form) premises) ::
            inherited
        val rest =
          if not (null premises) andalso boolSyntax.is_forall conclusion
          then seq.delay (fn () => read inherited conclusion rest)
          else rest
      in
        case total boolSyntax.dest_conj conclusion of
            SOME (left, right) =>
              read inherited left
                (seq.delay (fn () => read inherited right rest))
          | NONE =>
              let
                val reading =
                  if Portable.pointer_eq (conclusion, statement)
                  then WholeCitation
                  else CitationPart
                    (citation_head conclusion, normal_reading conclusion)
              in
                seq.cons (inherited, reading) rest
              end
      end
  in
    {statement = statement, head = citation_head statement,
     contentless = delay (fn () => contentless statement),
     whole = normal_reading statement,
     readings = seq.delay (fn () => read [] statement seq.empty)}
  end

fun expanded_citation (citation : prepared_citation) term =
  if Portable.pointer_eq (term, #statement citation) then citation
  else prepare_citation term

(* Corpus goals repeatedly inspect the same ambient citations. Reuse
   their unfolded readings while the definition and rewrite sources
   which produced them are current. *)
fun memoized_citation statement : comparison_statement =
  let
    val citation = prepare_citation statement
    val mentions = memoUtil.keyed_memo (curry Portable.pointer_eq)
      (fn heads => mentions_constant_names heads statement)
    fun same (previous, old_rewrites) (current, new_rewrites) =
      Portable.pointer_eq (previous, current) andalso
      Portable.pointer_eq (old_rewrites, new_rewrites)
    val expand = memoUtil.keyed_memo same
      (fn (conversion, rewrites) =>
        expanded_citation citation (unfold_with conversion rewrites statement))
  in
    (citation, fn () =>
      if mentions (!definitional_heads) then
        expand (!definitional_conversion, Rewrite.implicit_rewrites ())
      else citation)
  end

fun prepare_statement_comparison goal =
  let
    open Portable.HOLSusp
    val goal = strip_truth_equivalence goal
    fun variants left right =
      can (match_term left) right andalso can (match_term right) left
    fun symmetric (_, left_normal) (_, right_normal) =
      Term.aconv (force left_normal) (force right_normal)
    fun same (left as (a, _)) (right as (b, _)) =
      Term.aconv a b orelse variants a b orelse symmetric left right
    (* Mutual matching and the symmetry normal form preserve rigid heads
       here, after beta and eta reduction and with PRE excluded. *)
    fun same_stripped (left_head, left_size, left as (left_term, _))
                      (right_head, right_size, right as (right_term, _)) =
      (case (left_head, right_head) of
           (SOME a, SOME b) => Term.same_const a b
         | _ => true) andalso
      (Portable.pointer_eq (left_term, right_term) orelse
       let
         val (a, left_pre) = force left_size
         val (b, right_pre) = force right_size
       in
         (* First-order matching can only increase term size. These
            readings already went through beta and eta reduction, so
            only PRE can change size in the symmetry pass. *)
         if a = b then same left right
         else
           (force left_pre orelse force right_pre) andalso symmetric left right
       end)
    val (goal_premises, goal_body) = statement_parts goal
    val whole = prepare_stripped goal
    (* Stripping the prefix and premises preserves the beta-eta normal
       form obtained for the whole goal. *)
    val stripped_body = strip_normal_truth_equivalence goal_body
    val distinct_readings = not (Portable.pointer_eq (stripped_body, goal))
    val conclusion =
      if distinct_readings then prepare_stripped stripped_body else whole
    val premises = map (prepare_symmetry statement_normal_form) goal_premises
    fun covered premise = List.exists (same premise) premises
    (* Beta and eta preserve the heads recorded for raw citations. *)
    fun possible (SOME a) (SOME b, _, _) = Term.same_const a b
      | possible _ _ = true
  in
    fn ({head, whole = citation, readings, ...} : prepared_citation) =>
      let
        val whole_possible = possible head whole
        fun all_covered [] = true
          | all_covered (premises :: earlier) =
              all_covered earlier andalso List.all covered (force premises)
        fun matches (premises, WholeCitation) =
              distinct_readings andalso
              possible head conclusion andalso
              same_stripped (force citation) conclusion andalso
              all_covered premises
          | matches (premises, CitationPart (head, prepared)) =
              (possible head whole andalso
               same_stripped (force prepared) whole) orelse
              (distinct_readings andalso possible head conclusion andalso
               same_stripped (force prepared) conclusion andalso
               all_covered premises)
        fun matches_reading readings =
          case seq.cases readings of
              NONE => false
            | SOME (reading, rest) =>
                matches reading orelse matches_reading rest
      in
        (whole_possible andalso same_stripped (force citation) whole) orelse
        matches_reading readings
      end
  end

fun prepare_goal_comparison goal =
  let
    open Portable.HOLSusp
    val ordinary = prepare_statement_comparison goal
    val expanded =
      delay (fn () =>
        let val term = unfolded goal
        in
          if Portable.pointer_eq (term, goal) then (true, ordinary)
          else (Term.aconv term goal, prepare_statement_comparison term)
        end)
  in
    fn (citation, expand_citation) =>
      ordinary citation orelse
      (not (List.null (!definitional_context)) andalso
       let
         val unfolded_citation = expand_citation ()
         val unfolded_statement = #statement unfolded_citation
         val statement = #statement citation
         val (same_goal, compare) = force expanded
         val original = Portable.pointer_eq (unfolded_statement, statement)
       in
         not (same_goal andalso
              (original orelse Term.aconv unfolded_statement statement))
         andalso
         not (force (#contentless unfolded_citation)) andalso
         compare unfolded_citation
       end)
  end

fun compare_with_goal goal =
  let
    val implicit = Rewrite.implicit_rewrites ()
    fun fresh () =
      let val compare = prepare_goal_comparison goal
      in goal_comparison := SOME (goal, implicit, compare); compare
      end
  in
    case !goal_comparison of
        SOME (previous, rewrites, compare) =>
          (* The stripped reading retains the binder's variable name. *)
          if Portable.pointer_eq (goal, previous) andalso
             Portable.pointer_eq (implicit, rewrites)
          then compare else fresh ()
      | NONE => fresh ()
  end

fun theorem_statement theorem : comparison_statement =
  let val citation = prepare_citation (Thm.concl theorem)
  in
    (citation,
     fn () => expanded_citation citation (unfolded (#statement citation)))
  end

fun theorem_is_goal goal theorem =
  compare_with_goal goal (theorem_statement theorem)

val primitive_citations =
  map (fn (definition, rewrite) =>
         (definition, memoized_citation (Thm.concl rewrite)))
    primitive_definitions

fun withheld_primitives goal =
  let val compare = compare_with_goal goal
  in
    List.mapPartial
      (fn (definition, citation) =>
        if compare citation then SOME definition else NONE)
      primitive_citations
  end

(* The exclusions' rewrites are already out of the simpset the
   invocations run with ([clean_simpset]); their rules are removed from
   the claset here. *)
fun simp_controls goal exclusions =
  withheld_primitives goal @ classical_controls exclusions

fun named_theorem (RewriteAdd theorem) = SOME theorem
  | named_theorem (RewriteAddBottomUp theorem) = SOME theorem
  | named_theorem (ParameterRewrite theorem) = SOME theorem
  | named_theorem (SplitAdd theorem) = SOME theorem
  | named_theorem (IntroAdd (_, theorem)) = SOME theorem
  | named_theorem (ElimAdd (_, theorem)) = SOME theorem
  | named_theorem (DestAdd (_, theorem)) = SOME theorem
  | named_theorem (CongruenceAdd theorem) = SOME theorem
  | named_theorem (FactAdd theorem) = SOME theorem
  | named_theorem (DefinitionAdd theorem) = SOME theorem
  | named_theorem (IffAdd theorem) = SOME theorem
  | named_theorem (RewriteDelete _) = NONE
  | named_theorem (Ambient argument) = named_theorem argument

fun unmarked (Ambient argument) = unmarked argument
  | unmarked argument = argument

(* Ambient method arguments recur across the corpus. Cache their
   syntactic readings, while unfolding still uses the current rewrites. *)
val ambient_citations :
    (term * comparison_statement) Symtab.table ref = ref Symtab.empty

(* The same readings for the crossings, which recur as their rows do; a
   crossing is registered here when [crossed] makes it. *)
val crossing_citations :
    (term * comparison_statement) Symtab.table ref = ref Symtab.empty

(* A class fact's instances, each made once at a sort by
   [class_instances] and kept under the fact's name with the fact, the
   premise it was made at and its reading: every goal fixing the same
   premise is handed the same theorem, so what is prepared from it --
   that reading, its rewrites in the simpset of its scope, its claset
   half -- is prepared once for all of them. *)
val class_instances_made :
    (thm * term * named_thm * comparison_statement) list Symtab.table ref =
  ref Symtab.empty

(* What is derived from the ambient rows, one table for each kind of
   derivation; see [derived_once]. *)
val rewrite_firings : (thm * method_arg list) list Symtab.table ref =
  ref Symtab.empty
val iff_rules_made : (thm * method_arg list) list Symtab.table ref =
  ref Symtab.empty

fun set_ambient_citations arguments =
  let
    fun insert ({name, theorem} : named_thm, table) =
      let val statement = Thm.concl theorem
      in Symtab.update (name, (statement, memoized_citation statement)) table
      end
  in
    ambient_citations :=
      List.foldl insert Symtab.empty (List.mapPartial named_theorem arguments);
    rewrite_firings := Symtab.empty;
    iff_rules_made := Symtab.empty
  end

fun argument_is_goal goal ({name, theorem} : named_thm) =
  let
    fun registered table =
      case Symtab.lookup (!table) name of
          SOME (statement, citation) =>
            if Portable.pointer_eq (Thm.concl theorem, statement)
            then SOME citation
            else NONE
        | NONE => NONE
    val statement = Thm.concl theorem
    fun instance () =
      Option.map #4
        (List.find
           (fn (_, _, made : named_thm, _) =>
              Portable.pointer_eq (Thm.concl (#theorem made), statement))
           (Symtab.lookup_list (!class_instances_made) name))
  in
    case registered ambient_citations of
        SOME citation => compare_with_goal goal citation
      | NONE =>
          (case registered crossing_citations of
               SOME citation => compare_with_goal goal citation
             | NONE =>
                 (case instance () of
                      SOME citation => compare_with_goal goal citation
                    | NONE => theorem_is_goal goal theorem))
  end

(* A direct analogue is excluded by theorem shape as well as by its
   persistent name.  This check happens before controls are appended, so a
   recipe cannot put the measured theorem back under an invocation-private
   name. *)
fun location_name (DB.Local name) = name
  | location_name (DB.Stored name) = KernelSig.name_toString name

fun registered_definition theorem =
  List.exists
    (fn location =>
      let val name = location_name location
      in String.isSuffix "_def" name orelse String.isSuffix "_DEF" name
      end)
    (DB.revlookup theorem)

fun permitted_for goal (Ambient argument) = permitted_for goal argument
  | permitted_for goal (DefinitionAdd (named as {theorem, ...})) =
      not (argument_is_goal goal named) orelse
      registered_definition theorem
  | permitted_for goal arg =
      case named_theorem arg of
          NONE => true
        | SOME named => not (argument_is_goal goal named)

fun permitted_arg ({goal, ...} : corpus_goal) = permitted_for goal

fun consults_simpset Simp = true
  | consults_simpset Auto = true
  | consults_simpset Force = true
  | consults_simpset Fastforce = true
  | consults_simpset Clarsimp = true
  | consults_simpset Aesop = true
  | consults_simpset _ = false

fun consults_claset Auto = true
  | consults_claset Blast = true
  | consults_claset Force = true
  | consults_claset Fastforce = true
  | consults_claset Safe = true
  | consults_claset Clarify = true
  | consults_claset Clarsimp = true
  | consults_claset Aesop = true
  | consults_claset _ = false

fun claset_argument (IntroAdd _) = true
  | claset_argument (ElimAdd _) = true
  | claset_argument (DestAdd _) = true
  | claset_argument (Ambient argument) = claset_argument argument
  | claset_argument _ = false

fun iff_argument (IffAdd _) = true
  | iff_argument (Ambient argument) = iff_argument argument
  | iff_argument _ = false

(* Isabelle's [iff] is one attribute with two effects: the equivalence
   goes to the simpset and the rules derived from it to the claset.  An
   entry declared that way therefore reaches a method that reads either
   half, and carrying it as a rewrite alone leaves [blast], [safe] and
   [clarify] -- which read no simpset -- without a declaration Isabelle
   gave them. *)
fun argument_reaches identifier argument =
  if claset_argument argument then consults_claset identifier
  else if iff_argument argument then
    consults_claset identifier orelse consults_simpset identifier
  else consults_simpset identifier

fun recipe_arguments recipe =
  let
    fun collect (Invoke (_, arguments)) tail = map unmarked arguments @ tail
      | collect (Then (left, right)) tail = collect left (collect right tail)
      | collect (AllGoals (left, right)) tail =
          collect left (collect right tail)
      | collect (Repeat inner) tail = collect inner tail
  in
    collect recipe []
  end

fun direct_recipe_arguments ({goal, recipe, ...} : corpus_goal) =
  List.filter (not o permitted_for goal) (recipe_arguments recipe)

fun direct_argument_name argument =
  case named_theorem argument of
      SOME {name, ...} => name
    | NONE => method_arg_name argument

val argument_name = direct_argument_name

fun raw_goal_diagnostic ({id, ...} : corpus_goal) arguments =
  id ^ "=[" ^
  String.concatWith ", " (map direct_argument_name arguments) ^ "]"

fun validate_raw_goal (goal : corpus_goal) =
  case direct_recipe_arguments goal of
      [] => ()
    | arguments =>
        raise ERR "validate_raw_goal"
          ("forbidden method arguments: " ^
           raw_goal_diagnostic goal arguments)

fun validate_raw_goals family goals =
  let
    val circular =
      List.mapPartial
        (fn goal =>
          case direct_recipe_arguments goal of
              [] => NONE
            | arguments => SOME (raw_goal_diagnostic goal arguments))
        goals
  in
    if null circular then ()
    else
      raise ERR "validate_raw_goals"
        (family ^ ": forbidden method arguments: " ^
         String.concatWith "; " circular)
  end

fun ambient_statement theorem = memoized_citation (Thm.concl theorem)

val ambient_claset_cache :
    (clasetLib.claset * (exclusion * comparison_statement) list) option ref =
  ref NONE

fun cached_ambient_claset claset =
  case !ambient_claset_cache of
      SOME (previous, statements) =>
        if Portable.pointer_eq (previous, claset) then SOME statements
        else NONE
    | NONE => NONE

fun ambient_claset_statements claset =
  case cached_ambient_claset claset of
      SOME statements => statements
    | NONE =>
        let
          val statements =
            map (fn (_, (name, theorem)) =>
              ({name = name, theorem = theorem},
               ambient_statement theorem))
              (clasetLib.rules_of claset)
        in
          ambient_claset_cache := SOME (claset, statements);
          statements
        end

(* The [iff] declarations in force, with their source theorems.  An
   [iff] reaches the claset only as the rules it derives, none of which
   states the equivalence, and the simpset as the theorem with its
   quantifiers stripped, which no persistent name resolves: neither the
   claset rules nor the named rewrites show the declaration that states
   the goal.  Its own statement does, and its name withholds both halves.

   The declarations are read off the claset: a derived rule is named
   below its declaration's name ([clasetLib.iff_stem]), the declaration
   counts where it is installed and derived that rule, and its theorem
   is the one stored under the name.  Each statement is prepared once
   for the theorem under its name. *)
val iff_marker = clasetLib.iff_stem ""

fun iff_declaration_name rule =
  let
    val (prefix, rest) =
      Substring.position iff_marker (Substring.full rule)
  in
    if Substring.isEmpty rest then NONE else SOME (Substring.string prefix)
  end

fun stored_theorem name =
  case String.fields (equal #"$") name of
      [theory, theorem] => Lib.total (DB.fetch theory) theorem
    | _ => NONE

fun claset_iff_declarations claset =
  let
    fun add ((_, (rule, _)), found) =
      case iff_declaration_name rule of
          NONE => found
        | SOME name =>
            if Symtab.defined found name orelse
               not (List.exists (equal rule)
                      (clasimpLib.installed_iff_rule_names name))
            then found
            else
              case stored_theorem name of
                  SOME theorem => Symtab.update (name, theorem) found
                | NONE => found
  in
    Symtab.dest (List.foldl add Symtab.empty (clasetLib.rules_of claset))
  end

val iff_declarations_cache :
    (clasetLib.claset * (string * thm) list) option ref = ref NONE

fun installed_iffs () =
  let
    val claset = clasetLib.the_claset ()
    fun read () =
      let val declarations = claset_iff_declarations claset
      in
        iff_declarations_cache := SOME (claset, declarations);
        declarations
      end
  in
    case !iff_declarations_cache of
        SOME (previous, declarations) =>
          if Portable.pointer_eq (previous, claset) then declarations
          else read ()
      | NONE => read ()
  end

val iff_citations : (thm * comparison_statement) Symtab.table ref =
  ref Symtab.empty

fun ambient_iff_statements () =
  map
    (fn (name, theorem) =>
      let
        fun prepare () =
          let val statement = ambient_statement theorem
          in
            iff_citations :=
              Symtab.update (name, (theorem, statement)) (!iff_citations);
            statement
          end
        val statement =
          case Symtab.lookup (!iff_citations) name of
              SOME (previous, statement) =>
                if Portable.pointer_eq (previous, theorem) then statement
                else prepare ()
            | NONE => prepare ()
      in
        ({name = name, theorem = theorem} : exclusion, statement)
      end)
    (installed_iffs ())

val ambient_simpset_statements =
  memoUtil.keyed_memo (curry Portable.pointer_eq)
    (fn simpset =>
      List.concat
        (map
          (map (fn theorem => (theorem, ambient_statement theorem)) o
           simpLib.frag_rewrites)
          (simpLib.ssfrags_of simpset)))

fun select_analogues goal statements =
  let val compare = compare_with_goal goal
  in
    List.mapPartial
      (fn (entry, statement) =>
        if compare statement then SOME entry else NONE)
      statements
  end

fun current_simpset_statements () =
  ambient_simpset_statements (clasimpLib.clasimp_ss ())

fun simpset_analogues goal =
  select_analogues goal (current_simpset_statements ())

fun named_rewrite theorem =
  map
    (fn location =>
      {name = location_name location, theorem = theorem})
    (DB.revlookup theorem)

val benchmark_safe_solver =
  simpLib.mk_tactic_solver
    ("benchmark clasimp safe",
     Tactical.FIRST
       [Tactical.FIRST_ASSUM Tactic.ACCEPT_TAC,
        Tactic.REFL_TAC,
        Tactic.ACCEPT_TAC boolTheory.TRUTH,
        Tactical.FIRST_ASSUM Tactic.CONTR_TAC])

(* The context's simpset without the rewrites that state the goal (the
   measurement-time counterpart of detector A1).  The filter goes
   through simpLib, which replays the simpset's own history, rather
   than rebuilding it from its fragments: the fragments are not the
   simpset.  Rebuilt from them, what the layer had removed by name
   comes back -- [APPEND_ASSOC], which
   [clasimpLib] drops because it and the equation normalisation that
   respells a trailing cons are each other's reverse, and the pair
   loops.

   The goal's exclusions leave the simpset here too, so the invocations
   pass none: the measured theorem is out of the simpset before the
   clock, as the filtered statements are.  An exclusion an invocation
   passed would remove it again on every run.

   A filter that removes something makes a simpset of the goal's own,
   and the engines' caches, keyed by the simpset, prepare it afresh for
   each new value.  The filtered simpset is kept for its goal, so a goal
   run again meets the simpset its first run prepared, as a goal whose
   simpset is the context's own does. *)
val filtered_simpset =
  memoUtil.bounded_memo 16
    (fn (simpset, goal, names) => fn (simpset', goal', names') =>
       Portable.pointer_eq (simpset, simpset') andalso aconv goal goal'
       andalso names = names')
    (fn (simpset, goal, names) =>
       let
         val statements = ref (ambient_simpset_statements simpset)
         val compare = compare_with_goal goal
         (* The cache and the filter walk the same fragment history.
            Confirm each theorem's identity before reusing its prepared
            statement. *)
         fun keep (_, theorem) =
           case !statements of
               (expected, statement) :: rest =>
                 if Portable.pointer_eq (theorem, expected) then
                   (statements := rest; not (compare statement))
                 else
                   (statements := []; not (theorem_is_goal goal theorem))
             | [] => not (theorem_is_goal goal theorem)
       in
         #1 (simpLib.prepare_rewrite_arguments
               (simpLib.filter_rewrites keep simpset)
               (map rewrite_exclusion names))
       end)

fun clean_simpset ctxt ({goal, excl, ...} : corpus_goal) =
  filtered_simpset (clasimpLib.clasimp_ss_of ctxt, goal, map #name excl)

fun finished_simpset facts simpset =
    simpset
    |> simpLib.set_cond_depth clasimpLib.cond_depth
    |> simpLib.set_safe_solvers [benchmark_safe_solver]
    |> simpLib.add_unsafe_solver
         (linarithLib.linarith_solver_with_facts facts)
    |> simpLib.set_subgoaler clasimpLib.witness_subgoaler

(* The simpset an invocation starts from: the goal's, with the
   translation's view of the product type and the ambient rows of the
   invocation's scope installed and the benchmark's settings, over the
   context's [arith] facts.  It is made once for each
   scope and reused by every goal in it, so the engines' own caches,
   which are keyed by the simpset, prepare the rows once too.  The
   filter above returns the context's simpset itself wherever it removes
   nothing, which is what lets goals share it. *)
val scope_simpset =
  let
    val same = Portable.pointer_eq
  in
    memoUtil.bounded_memo 16
      (fn (simpset, facts, rewrites) => fn (simpset', facts', rewrites') =>
         same (simpset, simpset') andalso
         Lib.list_eq (Lib.curry same) facts facts' andalso
         Lib.list_eq (Lib.curry same) rewrites rewrites')
      (fn (simpset, facts, rewrites) =>
         clasimpLib.derive_simpset
           (fn simpset =>
              let
                val translated = simpLib.++ (simpset, translation_frag)
              in
                finished_simpset facts
                  (case rewrites of
                       [] => translated
                     | _ =>
                         simpLib.++
                           (translated,
                            simpLib.name_ss "BENCHMARK_AMBIENT"
                              (simpLib.rewrites rewrites)))
              end)
           simpset)
  end

fun preserve_target tactic (original as (_, target)) ctxt =
  let
    val (goals, validation) = tactic original ctxt
    fun restore theorems =
      let
        val theorem = validation theorems
      in
        if aconv (concl theorem) target then theorem
        else
          let
            val normalization =
              Conv.QCONV
                (Conv.REDEPTH_CONV
                   (Conv.ORELSEC (Thm.BETA_CONV, Drule.ETA_CONV))) target
            val normalized = boolSyntax.rhs (concl normalization)
          in
            if aconv (concl theorem) normalized then
              EQ_MP (SYM normalization) theorem
            else theorem
          end
      end
  in
    (goals, restore)
  end

(* A seed rewrite restates a seed rule when the rewrite's reverse
   direction is the rule's statement: src/auto/seeds/pairAutoSeedScript.sml
   states [case_prodI2] (Product_Type.thy:596 @ f7e02b7e) as
   UNCURRY_I_AUTO and again as the reverse of UNCURRY_AUTO_IFF.  Isabelle
   declares no such equivalence, so where the measurement withholds the
   rule the rewrite goes with it: a goal that is the rule has nothing
   left that states it.  Only the seeds' own rewrites are read.  A
   rewrite that is Isabelle's own declaration -- IN_BIGINTER, its
   [Inter_iff] [simp], whose reverse is BIGINTER_I_AUTO, its [InterI] --
   is not a restatement, and stays as Isabelle keeps it. *)
fun is_seed name =
  case String.fields (equal #"$") name of
      [theory, _] => String.isSuffix "AutoSeed" theory
    | _ => false

fun same_statement left right =
  let
    val (_, left_body) = boolSyntax.strip_forall left
    val (_, right_body) = boolSyntax.strip_forall right
  in
    Lib.can (Term.match_term left_body) right_body andalso
    Lib.can (Term.match_term right_body) left_body
  end

fun reverse_statement theorem =
  case Lib.total boolSyntax.dest_eq
         (#2 (boolSyntax.strip_forall (concl theorem))) of
      SOME (left, right) =>
        if type_of left = bool then
          SOME (boolSyntax.mk_imp (right, left))
        else NONE
    | NONE => NONE

val seed_restatements =
  memoUtil.keyed_memo
    (fn (claset, simpset) => fn (claset', simpset') =>
       Portable.pointer_eq (claset, claset') andalso
       Portable.pointer_eq (simpset, simpset'))
    (fn (claset, simpset) =>
       let
         val rules =
           List.filter (is_seed o #1) (map #2 (clasetLib.rules_of claset))
         fun restatements theorem name =
           case reverse_statement theorem of
               NONE => []
             | SOME reverse =>
                 List.mapPartial
                   (fn (rule, statement) =>
                     if same_statement reverse (concl statement) then
                       SOME {rule = rule,
                             rewrite = {name = name, theorem = theorem}}
                     else NONE)
                   rules
         fun of_rewrite theorem =
           List.concat
             (map
               (fn location =>
                 let val name = location_name location
                 in
                   if is_seed name then restatements theorem name else []
                 end)
               (DB.revlookup theorem))
       in
         List.concat
           (map of_rewrite
             (List.concat
               (map simpLib.frag_rewrites (simpLib.ssfrags_of simpset))))
       end)

fun restating_rewrites () =
  seed_restatements (clasetLib.the_claset (), clasimpLib.clasimp_ss ())

fun restates withheld name =
  List.exists
    (fn {rule, rewrite} =>
       #name rewrite = name andalso List.exists (equal rule) withheld)
    (restating_rewrites ())

fun restatements withheld =
  listUtil.distinct_by String.compare #name
    (List.mapPartial
      (fn {rule, rewrite} =>
        if List.exists (equal rule) withheld then SOME rewrite else NONE)
      (restating_rewrites ()))

(* Preparation derives only the clean invocation-local context.  Raw recipe
   validation happens before any ambient declarations are inspected, so a
   forbidden argument is an error rather than something preparation hides. *)
fun prepare_goal recipe
      ({id, goal, source_method, provenance,
        representative} : source_goal) : corpus_goal =
  let
    val _ = validate_raw_goal
      {id = id, goal = goal, source_method = source_method,
       recipe = recipe, excl = [], provenance = provenance,
       representative = representative}
    val ambient =
      select_analogues goal
        (ambient_claset_statements (clasetLib.the_claset ()))
    val candidates =
      ambient @ List.concat (map named_rewrite (simpset_analogues goal)) @
      select_analogues goal (ambient_iff_statements ())
    val analogues = listUtil.distinct_by String.compare #name candidates
    val exclusions = analogues @ restatements (map #name analogues)
  in
    {id = id, goal = goal, source_method = source_method,
     recipe = recipe, excl = exclusions,
     provenance = provenance, representative = representative}
  end

(* Isabelle's [iff] is a theory declaration, not a method modifier: its
   [blast], [safe] and [clarify] take intro:, elim: and dest: and nothing
   else, and what they see of an [iff] is the rules it derived into the
   claset.  A claset-only front end is therefore handed those rules, one
   marker apiece, where a front end holding a simpset is handed the
   declaration itself and derives them for both halves.  Dropping the
   declaration instead would leave the claset without rules Isabelle's
   had; passing it on would be rejected, a claset alone having nowhere
   to put the equivalence.  [iff_claset_half] is that half as recipe
   arguments, which is also what a [simp del:] of the declaration
   leaves behind. *)
fun iff_claset_half ({name, theorem} : named_thm) =
  map
    (fn ({kind, safe, ...} : clasetLib.rulespec, (rule_name, rule)) =>
      let
        val strength = if safe then SafeRule else UnsafeRule
        val entry = {name = rule_name, theorem = rule}
      in
        case kind of
            clasetRules.Intro => IntroAdd (strength, entry)
          | clasetRules.Elim => ElimAdd (strength, entry)
          | clasetRules.Dest => DestAdd (strength, entry)
          | _ =>
              raise mk_HOL_ERR "benchLib" "iff_claset_half"
                ("[iff] derived a rule no classical marker names: " ^ name)
      end)
    (clasetLib.iff_rules name theorem)

(* A derivation from a theorem, made once and kept in [table] under the
   theorem's name: the theorem is looked up among those of that name by
   identity, and [derive] runs only where it is not there yet. *)
fun derived_once table ({name, theorem} : named_thm) derive =
  case List.find (fn (source, _) => Portable.pointer_eq (source, theorem))
         (Symtab.lookup_list (!table) name) of
      SOME (_, derived) => derived
    | NONE =>
        let
          val derived = derive ()
        in
          table := Symtab.cons_list (name, (theorem, derived)) (!table);
          derived
        end

(* What the ambient context derives from a row -- whether a rewrite
   fires, an [iff] row's claset half -- is derived once per theorem and
   kind and kept, so that every invocation in the row's scope meets the
   same rules and adds them to the claset it starts from, rather than
   deriving them again. *)
fun ambient_iff_rules named =
  derived_once iff_rules_made named (fn () => iff_claset_half named)

fun class_args (RewriteAdd {theorem, ...}) = [clasetLib.Simp theorem]
  (* Installed in the simpset the invocation runs with, by
     [with_normalised_subjects] below, and so named in no marker: the
     low priority is the fragment's, and an invocation rewrite has
     none. *)
  | class_args (RewriteAddBottomUp _) = []
  (* Applied to the parameters before the invocation ([run_goal]). *)
  | class_args (ParameterRewrite _) = []
  | class_args (RewriteDelete name) =
      map clasetLib.Del (claset_names name) @ [rewrite_exclusion name]
  | class_args (SplitAdd {theorem, ...}) = [simpLib.Split theorem]
  | class_args (IntroAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SIntro theorem]
  | class_args (IntroAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Intro theorem]
  | class_args (ElimAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SElim theorem]
  | class_args (ElimAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Elim theorem]
  | class_args (DestAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SDest theorem]
  | class_args (DestAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Dest theorem]
  | class_args (CongruenceAdd {theorem, ...}) = [simpLib.Cong theorem]
  | class_args (FactAdd _) = []
  | class_args (DefinitionAdd {theorem, ...}) =
      [clasetLib.Simp theorem]
  | class_args (IffAdd {theorem, ...}) = [clasetLib.Iff theorem]
  | class_args (Ambient argument) = class_args argument

fun all_class_args args = List.concat (map class_args args)

(* Where an argument an invocation is handed comes from: the method
   itself (or the class facts declared at the goal's sort), or the
   ambient context -- its own classical rows and their crossings, and
   the claset half of an ambient [iff] row.  [scope_split] says which. *)
datatype origin = Supplied | Declared

(* The ambient classical rules -- the [intro]/[elim]/[dest]
   declarations the ambient context carries -- are the same
   theorems for every goal in their scope.  As markers they would be
   declared afresh at every invocation, each rule's canonical forms
   derived again; they are added instead to the claset the invocation
   starts from, once per claset and scope, ahead of the invocation's
   own rules. *)
fun ambient_rule (Supplied, _) = NONE
  | ambient_rule (_, argument) =
      let
        fun rule kind strength ({name, theorem} : named_thm) =
          SOME ({kind = kind, safe = strength = SafeRule, prio = NONE},
                (name, theorem))
      in
        case argument of
            IntroAdd (strength, named) =>
              rule clasetRules.Intro strength named
          | ElimAdd (strength, named) => rule clasetRules.Elim strength named
          | DestAdd (strength, named) => rule clasetRules.Dest strength named
          | _ => NONE
      end

val claset_with_rules =
  memoUtil.keyed_memo
    (fn (claset, rules) => fn (claset', rules') =>
       Portable.pointer_eq (claset, claset') andalso
       Lib.list_eq
         (fn (spec, (_, theorem)) => fn (spec', (_, theorem')) =>
            spec = spec' andalso Portable.pointer_eq (theorem, theorem'))
         rules rules')
    (fn (claset, rules) =>
       List.foldl
         (fn ((spec, named), claset) => clasetLib.add_rule spec named claset)
         claset rules)

(* The claset an invocation starts from, with the ambient rules among
   [handed] added, and the arguments the invocation is handed itself. *)
fun invocation_start handed =
  (claset_with_rules
     (clasetLib.the_claset (), List.mapPartial ambient_rule handed),
   map #2 (List.filter (not o Option.isSome o ambient_rule) handed))

fun processed_clasimp simpset body handed controls =
  let
    val (claset, own) = invocation_start handed
  in
    clasimpLib.process_clasimp_args
      (fn claset => fn processed_simpset => fn _ =>
        preserve_target (body claset processed_simpset))
      claset simpset (all_class_args own @ controls)
  end

fun classical_arg (RewriteDelete name) =
      map clasetLib.Del (claset_names name)
  | classical_arg (IntroAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SIntro theorem]
  | classical_arg (IntroAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Intro theorem]
  | classical_arg (ElimAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SElim theorem]
  | classical_arg (ElimAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Elim theorem]
  | classical_arg (DestAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SDest theorem]
  | classical_arg (DestAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Dest theorem]
  | classical_arg (IffAdd named) =
      List.concat (map classical_arg (iff_claset_half named))
  | classical_arg _ = []

fun all_classical_args args = List.concat (map classical_arg args)

fun blast_arg (IntroAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SIntro theorem]
  | blast_arg (IntroAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Intro theorem]
  | blast_arg (ElimAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SElim theorem]
  | blast_arg (ElimAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Elim theorem]
  | blast_arg (DestAdd (SafeRule, {theorem, ...})) =
      [clasetLib.SDest theorem]
  | blast_arg (DestAdd (UnsafeRule, {theorem, ...})) =
      [clasetLib.Dest theorem]
  | blast_arg (IffAdd named) =
      List.concat (map classical_arg (iff_claset_half named))
  | blast_arg (FactAdd _) = []
  | blast_arg _ = []

fun all_blast_args args = List.concat (map blast_arg args)

(* The search the [blast] method runs, on the claset the invocation
   starts from ([invocation_start]): the ambient rules are added to it
   once per claset and scope, as for the clasimp tactics, rather than
   inserted at every call, and only the method's own rules are handed
   to the call. *)
fun blast_with_ambient handed controls =
  let
    val (claset, own) = invocation_start handed
  in
    tableauLib.CS_BLAST_TAC claset (all_blast_args own @ controls)
  end

(* A [simp add:] argument the simplifier can make no firing rewrite of is
   not passed to one: such a rewrite matches every equation and calls the
   solver on an existential at each.  The front ends route it to their
   claset. *)
fun simp_arg (RewriteAdd {theorem, ...}) =
      if clasimpLib.simp_argument_can_fire theorem then SOME theorem
      else NONE
  (* Not a rewrite of the invocation: see [class_args] above. *)
  | simp_arg (RewriteAddBottomUp _) = NONE
  | simp_arg (ParameterRewrite _) = NONE
  | simp_arg (RewriteDelete name) = SOME (rewrite_exclusion name)
  | simp_arg (SplitAdd {theorem, ...}) = SOME (simpLib.Split theorem)
  | simp_arg (CongruenceAdd {theorem, ...}) = SOME (simpLib.Cong theorem)
  | simp_arg (DefinitionAdd {theorem, ...}) = SOME theorem
  (* The other half of the same declaration: Isabelle's [iff] is a simp
     rule as well as a source of classical rules, so a front end reading
     its arguments as rewrites sees the equivalence. *)
  | simp_arg (IffAdd {theorem, ...}) = SOME theorem
  | simp_arg _ = NONE

fun fact_arg (FactAdd {theorem, ...}) = SOME theorem
  | fact_arg _ = NONE

fun bottom_up_arg (RewriteAddBottomUp {theorem, ...}) = SOME theorem
  | bottom_up_arg _ = NONE

(* Where a low-priority argument is installed: in the simpset the
   invocation runs with, so that every engine reading a simpset --
   the simplifier's own pass and the classical search's alike -- offers
   the rule the same subject. *)
fun with_normalised_subjects simpset args =
  case List.mapPartial bottom_up_arg args of
      [] => simpset
    | rewrites =>
        simpLib.++ (simpset, clasimpLib.normalised_subject_fragment rewrites)

(* The engines' own insertion: a [using] fact reaches the goal through
   [clasetLib.INSERT_FACTS_TAC], instances and order included, so the
   corpus measures what a caller gets. *)
val insert_facts = clasetLib.INSERT_FACTS_TAC

fun with_facts args tactic =
  let
    val facts = List.mapPartial fact_arg args
  in
    Tactical.ORELSE
      (Tactical.FIRST (map Tactic.MATCH_ACCEPT_TAC facts),
       Tactical.THEN (insert_facts facts, tactic))
  end

(* Restricted higher-order pattern instantiation.  If the target is
   [predicate argument], try a universally quantified assumption at the set
   (predicate) [predicate].  The quantified variable is instantiated only
   by a well-typed term already present at the target head; SPEC performs the
   kernel type/scope checks and no non-pattern term is guessed. *)
(* The tracing switches below are read once, when this module is
   loaded: a process's environment is fixed when it starts. *)
val pattern_tracing = OS.Process.getEnv "HOLBENCHPATTERNTRACE" = SOME "1"
val blast_residual_tracing =
  OS.Process.getEnv "HOLBENCHBLASTRESIDUAL" = SOME "1"

fun predicate_abstraction_core
      (goal as (_, target)) =
  let
    fun trace prefix term =
      if pattern_tracing then
        TextIO.print (prefix ^ Parse.term_to_string term ^ "\n")
      else
        ()
    val _ = trace "pattern target: " target
    val (predicate, _) = dest_comb target
    val (_, predicate_range) = dom_rng (type_of predicate)
    val _ =
      if predicate_range = Type.bool then ()
      else
        raise ERR "predicate_abstraction_tac" "target head is not a predicate"
    fun use assumption =
      let
        val _ = boolSyntax.dest_forall (concl assumption)
        val instantiated =
          Rewrite.REWRITE_RULE [pred_setTheory.SPECIFICATION]
            (SPEC predicate assumption)
        val (_, result) = boolSyntax.strip_imp_only (concl instantiated)
        val _ = trace "pattern candidate: " result
      in
        if aconv result target then
          Tactical.THEN
            (Tactic.MATCH_MP_TAC instantiated,
             Tactical.THEN
               (Tactic.BETA_TAC,
                Tactical.THEN
                  (Tactical.REPEAT Tactic.CONJ_TAC,
                   Tactical.FIRST_ASSUM Tactic.MATCH_ACCEPT_TAC)))
        else
          Tactical.NO_TAC
      end
  in
    Tactical.FIRST_ASSUM use goal
  end
  handle HOL_ERR _ => Tactical.NO_TAC goal

fun predicate_abstraction_tac goal =
  Tactical.THEN
    (Tactical.REPEAT
       (Tactical.FIRST
          [Tactic.GEN_TAC,
           Thm_cont.DISCH_THEN Tactic.STRIP_ASSUME_TAC]),
     predicate_abstraction_core) goal

fun recipe_args entry args =
  if List.all (permitted_arg entry) args then args
  else
    raise ERR "compile_recipe"
      (#id entry ^ ": recipe supplies the measured theorem")

(* An ambient correspondence rewrites a goal out of the translation's
   predicate and into HOL4's -- [source_sorted_wrt] into SORTED -- and a
   rule the recipe supplies in the translation's spelling then stops
   meeting the goal it was cited for.  Each supplied rule is offered on
   the far side of the correspondence as well, in the same role.  The
   crossing is an equivalence, so the offered rule states the same fact,
   and the condition the equivalence rests on is kept as the rule's last
   premise -- after the rule's own, so a destruction rule's major
   premise stays first -- for the search to discharge rather than
   assumed here.  A [using] fact is not offered: it is inserted into
   the goal, and whatever rewrites the goal across rewrites it too.

   Installed rather than read, for the reason the definitional context
   is: the translation theory is built above this module. *)
val correspondence_heads : string HOLset.set ref =
  ref (HOLset.empty String.compare)

fun correspondence_head theorem =
  let
    val body = forall_body (Thm.concl theorem)
    val (_, equation) = boolSyntax.strip_imp_only body
    val (left, _) = boolSyntax.dest_eq equation
    val (head, _) = boolSyntax.strip_comb left
  in
    SOME (#1 (Term.dest_const head))
  end
  handle HOL_ERR _ => NONE

(* A conditional correspondence is instantiated at each occurrence it
   crosses, so its condition is stated about the term that occurrence
   is about: [source_sorted_wrt_bridge] crosses a rule stated at [le]
   with [transitive le].  Stored with its variables free, the
   correspondence would only cross an order spelled like its own
   variable. *)
fun crossing_conversion theorem =
  if boolSyntax.is_imp_only (Thm.concl theorem) then
    fn term =>
      Drule.UNDISCH_ALL
        (Drule.PART_MATCH
          (boolSyntax.lhs o snd o boolSyntax.strip_imp_only) theorem term)
  else Conv.REWR_CONV theorem

val crossing = ref (Conv.ALL_CONV : conv)

(* A crossing is a function of the theorem and the correspondences
   alone, and an ambient row is crossed for every goal in its scope, so
   each theorem is crossed once per set of correspondences. *)
val crossings_made : (thm * named_thm option) list Symtab.table ref =
  ref Symtab.empty

fun set_correspondences theorems =
  let
    val readings =
      List.concat
        (map (Drule.CONJUNCTS o Drule.SPEC_ALL) theorems)
  in
    crossings_made := Symtab.empty;
    crossing_citations := Symtab.empty;
    crossing :=
      Conv.TOP_DEPTH_CONV (Conv.FIRST_CONV (map crossing_conversion readings));
    correspondence_heads :=
      HOLset.addList
        (HOLset.empty String.compare,
         List.mapPartial correspondence_head theorems)
  end

fun crossing_of ({name, theorem} : named_thm) =
  if not (mentions_constant_names (!correspondence_heads) (Thm.concl theorem))
  then
    NONE
  else
    let
      val specialised = Drule.SPEC_ALL theorem
      val rewritten =
        Rewrite.REWRITE_RULE []
          (Conv.CONV_RULE (Conv.CHANGED_CONV (!crossing)) specialised)
      val crossed_conclusion = Thm.concl rewritten
    in
      if aconv crossed_conclusion boolSyntax.T then
        NONE
      else
        let
          val premises = fst (boolSyntax.strip_imp_only crossed_conclusion)
          val conditions = HOLset.listItems (Thm.hypset rewritten)
          val core = Drule.UNDISCH_ALL rewritten
          val ordered =
            List.foldr (fn (term, current) => Thm.DISCH term current)
              core (premises @ conditions)
        in
          SOME {name = name ^ "[bridged]", theorem = Drule.GEN_ALL ordered}
        end
    end
  handle HOL_ERR _ => NONE

fun crossed entry =
  derived_once crossings_made entry
    (fn () =>
        let
          val crossing = crossing_of entry
        in
          Option.app
            (fn {name, theorem} =>
               let val statement = Thm.concl theorem
               in
                 crossing_citations :=
                   Symtab.update
                     (name, (statement, memoized_citation statement))
                     (!crossing_citations)
               end)
            crossing;
          crossing
        end)

fun crossed_arg arg =
  case arg of
      RewriteAdd entry => Option.map RewriteAdd (crossed entry)
    | RewriteAddBottomUp entry =>
        Option.map RewriteAddBottomUp (crossed entry)
    | IffAdd entry => Option.map IffAdd (crossed entry)
    | IntroAdd (strength, entry) =>
        Option.map (fn crossing => IntroAdd (strength, crossing))
          (crossed entry)
    | ElimAdd (strength, entry) =>
        Option.map (fn crossing => ElimAdd (strength, crossing))
          (crossed entry)
    | DestAdd (strength, entry) =>
        Option.map (fn crossing => DestAdd (strength, crossing))
          (crossed entry)
    | _ => NONE

(* Each argument with its crossing, where it has one.  A crossing that
   states the goal is dropped rather than reported: it is derived here,
   not cited, so it is not a recipe supplying its own answer. *)
fun crossings entry args =
  List.mapPartial
    (fn argument =>
       case crossed_arg (unmarked argument) of
           SOME crossed =>
             if permitted_arg entry crossed then SOME (argument, crossed)
             else NONE
         | NONE => NONE)
    args

(* Isabelle installs a [simp] declaration in its simpset once, where the
   theory declares it; a method reads it there, and neither re-prepares
   it at every call nor holds it as a classical fact.  The ambient rows
   of an invocation -- the arguments [benchRecipe.to_recipe] marks
   [Ambient], and their crossings -- are taken apart accordingly: a
   rewrite, and an [iff] row's equivalence where the method reads a
   simpset, go to the simpset the invocation starts from, prepared once
   per scope ([scope_simpset]); an [iff] row's rules, and a classical
   row and its crossing, go to the claset the invocation starts from
   ([ambient_rule]).  A class fact's instance at the goal's sort is
   such a row: made once for every goal fixing that premise
   ([class_instances]), it is prepared with the scope's.  A rewrite
   HOL4's simplifier cannot fire is left out: in the simpset it would
   do nothing.  The method's own arguments are handed to the
   invocation.  The first result is the rewrites, in argument order;
   the second the arguments the invocation is handed, each with its
   origin. *)
fun scope_split entry identifier args =
  let
    val reads_simpset = consults_simpset identifier
    fun row (Ambient argument) =
          (case argument of
               RewriteAdd _ => SOME argument
             | IffAdd _ => SOME argument
             | IntroAdd _ => SOME argument
             | ElimAdd _ => SOME argument
             | DestAdd _ => SOME argument
             | _ => NONE)
      | row _ = NONE
    fun scoped argument =
      case argument of
          RewriteAdd named =>
            (derived_once rewrite_firings named
               (fn () =>
                  if clasimpLib.simp_argument_can_fire (#theorem named)
                  then [argument]
                  else []) |>
             List.mapPartial
               (fn RewriteAdd {theorem, ...} => SOME theorem | _ => NONE),
             [])
        | IffAdd (named as {theorem, ...}) =>
            (if reads_simpset then [theorem] else [],
             map (fn rule => (Declared, rule)) (ambient_iff_rules named))
        | _ => ([], [(Declared, argument)])
    fun own argument =
      case row argument of
          SOME scope_row => scoped scope_row
        | NONE => ([], [(Supplied, unmarked argument)])
    fun crossing (argument, crossed) =
      if Option.isSome (row argument) then scoped crossed
      else ([], [(Supplied, crossed)])
    val parts = map own args @ map crossing (crossings entry args)
  in
    (List.concat (map #1 parts), List.concat (map #2 parts))
  end

(* The layer's own [asm_full_simp] is the analogue of the method being
   measured -- asm_full_simp_tac, premises simplified mutually -- where
   HOL4's [FULL_SIMP_TAC] offers a premise only the premises before it.
   A source result states its premises as the antecedents of its
   conclusion, which is where the difference is felt. *)
(* The set-equality pass below reads an equation as a membership,
   which is the reading HOL4's set and list facts are stated on.  It
   reaches the conclusion only -- the antecedents of a goal are its
   premises, which the engines simplify as assumptions with their own
   reading -- and of each equation it reaches it asks two questions,
   both of them the engines' own: the pass runs before the engine ever
   sees the equation, and run first it puts the equation out of the
   other reading's reach for good.

   The first is the method's own rewrite: where it named one that states
   a reading of the equation, that is the one meant, and [fun_eq_iff]
   names the applied reading outright.  Only a rewrite of equations
   between functions states one, and only the invocation's supplied
   rewrites are asked: the ambient rows are in its simpset
   ([scope_split]), and between them they would match almost any
   statement.  [these_empty_eq] states when
   [these B] is empty, so the equation [these B = {}] inside the goal
   is its to read, wherever it stands.

   The second is the equation's own shape: the membership reading is the
   right one only where a side is headed by a constant the simpset
   states a membership fact about, which is what
   [clasimpLib.reads_as_membership] decides.  A constant-headed side
   that is a predicate short of an argument, and no set, meets none of
   the facts the predicate's own are stated on.  A source lemma stating
   when two sets are equal -- an iff between set equations -- has no
   equation at its conclusion at all, and its sides are reached in
   turn.

   Both are the decisions [clasimpLib.extensional_normalize] takes
   inside the engines, and the conclusion is the one
   [clasimpLib.with_extensionality] reaches. *)

(* An equation with a variable on a side the other side does not
   mention is one the engines eliminate by substituting it, where it is
   a hypothesis: blast's [HypSubst], and the safe [hyp_subst] of the
   clasimp methods. *)
fun substituted_variable term =
  case Lib.total boolSyntax.dest_eq term of
      NONE => NONE
    | SOME (left, right) =>
        if Term.is_var left andalso not (Term.free_in left right) then
          SOME left
        else if Term.is_var right andalso not (Term.free_in right left)
        then SOME right
        else NONE

val substitutable = Option.isSome o substituted_variable

(* Where a formula stands in a goal decides whether a proof can make it
   a hypothesis: the operand of a negation and the antecedent of an
   implication can be, a side of an equivalence can be either. *)
datatype polarity = Positive | Negative | Mixed

fun opposite Positive = Negative
  | opposite Negative = Positive
  | opposite Mixed = Mixed

(* [leaf] at each formula the connectives and quantifiers of [term]
   lead to, with the polarity it stands at and the quantifiers it
   stands under, innermost first, each with the body it binds in. *)
fun polar_conv leaf polarity binders term =
  let
    val same = polar_conv leaf polarity binders
  in
    if boolSyntax.is_neg term then
      Conv.RAND_CONV (polar_conv leaf (opposite polarity) binders) term
    else if boolSyntax.is_imp_only term then
      Conv.THENC
        (Conv.LAND_CONV (polar_conv leaf (opposite polarity) binders),
         Conv.RAND_CONV same) term
    else if boolSyntax.is_conj term orelse boolSyntax.is_disj term then
      Conv.BINOP_CONV same term
    else if boolSyntax.is_forall term orelse boolSyntax.is_exists term then
      Conv.QUANT_CONV
        (polar_conv leaf polarity (Term.dest_abs (Term.rand term) :: binders))
        term
    else if boolSyntax.is_eq term andalso
            Type.compare (type_of (boolSyntax.lhs term), Type.bool) =
              EQUAL then
      Conv.BINOP_CONV (polar_conv leaf Mixed binders) term
    else leaf polarity binders term
  end

(* The term [variable] is bound in, standing at a formula under
   [binders] in [goal]: the body of the innermost of them that binds it,
   or else of the innermost quantifier of the goal's own outer prefix
   that does -- [clasimpLib.conclusion_conv] has gone under those --
   or else the goal, where it is free. *)
fun scope_of goal binders variable =
  case List.find (fn (bound, _) => Term.aconv bound variable) binders of
      SOME (_, body) => body
    | NONE =>
        let
          fun prefix term found =
            if boolSyntax.is_forall term then
              let val (bound, body) = boolSyntax.dest_forall term
              in
                prefix body
                  (if Term.aconv bound variable then body else found)
              end
            else if boolSyntax.is_imp_only term then
              prefix (Term.rand term) found
            else found
        in
          prefix goal goal
        end

(* Whether [term], the scope [variable] is bound in, uses the set
   [variable] other than through its members: as an argument of a
   function the simpset states nothing about membership of, such as
   [the_elem].  A membership reading of an equation for the set reaches
   only the uses read through membership -- [x IN A], [A x],
   [A UNION B], an equation between sets -- and leaves the others no
   term to rewrite.  A binder of the same name inside the scope starts
   another variable's, whose uses are not this one's. *)
fun used_as_value reads_as_membership variable =
  let
    fun read_through_membership application =
      Term.aconv (fst (boolSyntax.strip_comb application)) variable orelse
      (case Lib.total pred_setSyntax.dest_in application of
           SOME (element, set) =>
             Term.aconv set variable andalso
             not (Term.aconv element variable)
         | NONE => false) orelse
      boolSyntax.is_eq application orelse
      reads_as_membership (boolSyntax.mk_eq (application, application))
      handle HOL_ERR _ => false
    fun walk term =
      case Term.dest_term term of
          Term.LAMB (bound, body) =>
            not (Term.aconv bound variable) andalso walk body
        | Term.COMB _ =>
            let
              val (head, arguments) = boolSyntax.strip_comb term
            in
              (List.exists (fn argument => Term.aconv argument variable)
                 arguments andalso
               not (read_through_membership term)) orelse
              walk head orelse List.exists walk arguments
            end
        | _ => false
  in
    walk
  end

(* A supplied rewrite whose left-hand side is an abstraction
   ([clasimpLib.abstraction_sides]) states a side of an equation it
   matches ([clasimpLib.states_a_side]), and the membership reading would
   reduce that side away: read member by member, [ran_distinct]'s range
   becomes an existential over the map's keys that no rule settles.
   Isabelle's simp rewrites the side, so the equation is left at the
   function level for the method's own simplifier to meet.  A side a
   constant heads, as in [Pow_def], stays a subterm of its membership,
   where the rewrite still meets it. *)
fun set_equality_pass simpset rewrites =
  let
    (* What the invocation states on membership comes from both its
       simpset and its supplied rewrites. Isabelle's [iff] declarations
       such as [mem_Sigma_iff] reach this pass as arguments. *)
    val stated =
      if null rewrites then simpset
      else simpLib.++ (simpset, simpLib.rewrites rewrites)
    val reads_as_membership = clasimpLib.reads_as_membership stated
    val patterns = clasimpLib.abstraction_sides rewrites
    (* An emptiness claim is the simpset's to read: SET_EQ_EMPTY_AUTO
       reads it once the set is normal, as Isabelle's innermost-first
       simp offers Collect_empty_eq only a normal set.  Read here first,
       [these B = {}] is a membership in [these B] that [these_def] then
       unfolds, where Isabelle unfolds [these B] and image_is_empty
       reads the image's emptiness as [!x:B. x = None]. *)
    fun emptiness term =
      boolSyntax.is_eq term andalso
      (pred_setSyntax.is_empty (boolSyntax.lhs term) orelse
       pred_setSyntax.is_empty (boolSyntax.rhs term))
    fun take_to_membership term =
      if clasimpLib.reads_as_supplied rewrites term then
        raise ERR "set_equality_pass" "a supplied rewrite reads the equation"
      else if clasimpLib.states_a_side patterns term then
        raise ERR "set_equality_pass" "a supplied rewrite states a side"
      else if emptiness term then
        raise ERR "set_equality_pass" "the simpset reads an emptiness claim"
      else if reads_as_membership term then hurdUtils.SET_EQ_CONV term
      else raise ERR "set_equality_pass" "the equation is read applied"
    val anywhere = Conv.ONCE_DEPTH_CONV take_to_membership
    (* An equation the engines would substitute, standing where the
       proof can make it a hypothesis, is left for them where the goal
       also uses the set as a value: taking it to membership would leave
       that use no term to rewrite, where substituting it rewrites every
       use.  Isabelle's [auto] substitutes it there.  Where the goal
       reads the set only through its members the membership reading
       stays: leaving every such equation to the engines doubles
       set_L872 and set_L875 (0.71 -> 1.50 s and 0.67 -> 1.34 s, eleven
       alternating runs) for under 5 ms saved anywhere else. *)
    fun at goal polarity binders term =
      if polarity <> Positive andalso
         (case substituted_variable term of
              SOME variable =>
                used_as_value reads_as_membership variable
                  (scope_of goal binders variable)
            | NONE => false)
      then Conv.SUB_CONV anywhere term
      else anywhere term
  in
    Tactical.TRY
      (Tactic.CONV_TAC
         (fn goal =>
            Conv.CHANGED_CONV
              (clasimpLib.conclusion_conv
                 (polar_conv (at goal) Positive []))
              goal))
  end

(* HOL4 has no sorts, so the translation states a type class as a
   premise on the operation the class provides: Isabelle's [linorder]
   'a, read through its <=, is the premise [WeakLinearOrder le].  The
   premise is the goal's sort, and is fixed with its parameters: moved
   to the assumptions, wherever the goal states it, its relation
   becoming a parameter too when a binder inside the goal introduces
   it.  A fact Isabelle declares for the class -- stated here as
   [!r. C r ==> P r] -- then holds of that relation as of Isabelle's
   [<=] at the fixed type, and is declared at it, under the attribute
   Isabelle gives the fact.  [set_class_facts] installs the carried
   facts; their outermost premises name the classes. *)
val class_facts = ref ([] : thm list)

fun class_of fact =
  #1 (boolSyntax.strip_comb
        (#1 (boolSyntax.dest_imp_only
               (#2 (boolSyntax.dest_forall (Thm.concl fact))))))

val class_constants = ref ([] : term list)

fun set_class_facts facts =
  (class_facts := facts;
   class_constants := Lib.op_mk_set Term.same_const (map class_of facts))

fun is_class_premise term =
  case Lib.total Term.dest_comb term of
      SOME (head, _) =>
        List.exists (fn class => Term.same_const class head)
          (!class_constants)
    | NONE => false

(* Every simp knows the goal's sort, by which Isabelle discharges a
   rule's class constraint, and which form it knows it in follows from
   the simp's own form.  One that reads the goal's assumptions reads
   the sort there, and no rule rewrites it.  One that reads none of
   them -- presburger's, and blast's pass and the normaliser of its
   facts -- takes the class premises fixed as the sort as rewrites:
   these. *)
fun sort_rewrites assumptions =
  map Thm.ASSUME (List.filter is_class_premise assumptions)

(* The blast pass's simpset: [bool_ss] with the pass's rewrites installed
   in it, made once for each list of them rather than at every run.  The
   lists are compared by statement, since a run makes its controls
   afresh. *)
val pass_simpset =
  memoUtil.bounded_memo 16
    (Lib.list_eq
       (fn left => fn right =>
          Portable.pointer_eq (left, right) orelse
          (aconv (concl left) (concl right) andalso
           HOLset.equal (Thm.hypset left, Thm.hypset right))))
    (fn theorems =>
       let
         val (simpset, rewrites) =
           simpLib.prepare_rewrite_arguments boolSimps.bool_ss theorems
       in
         simpLib.++ (simpset, simpLib.rewrites rewrites)
       end)

fun linarith_tac args =
  with_facts args (linarithLib.LINARITH_TAC (all_class_args args))

(* Isabelle's [presburger] is cooper.ML's [tac]: the chained facts are
   inserted as antecedents in their order, [simp_tac] -- whose
   [imp_cong] makes each antecedent a contextual rewrite of what
   follows it -- normalises with the method's [add:] rules in its
   simpset and its [del:] rules out of it, and the decision procedure
   runs on what is left.  The simp stage is [bool_ss] here and the
   procedure intLib's Cooper, the algorithm cooper.ML implements; the
   Omega test is another procedure, and one that does not return on
   PresburgerEx.thy:32.  A [presburger] that
   closes a goal by its facts closes it in the first two stages, which
   no arithmetic tactic has.  Its simp takes the goal's
   [sort_rewrites].  The method's parser has no other modifier, so
   any other argument is a recipe error. *)
fun presburger_rewrite (RewriteAdd {theorem, ...}) = theorem
  | presburger_rewrite (RewriteAddBottomUp {theorem, ...}) = theorem
  | presburger_rewrite (RewriteDelete name) = rewrite_exclusion name
  | presburger_rewrite argument =
      raise ERR "presburger_tac"
        (method_arg_name argument ^
         " has no counterpart in presburger's add: and del:")

fun presburger_tac args (goal as (assumptions, _)) =
  let
    val facts = List.mapPartial fact_arg args
    val sorts = sort_rewrites assumptions
    val rewrites =
      map presburger_rewrite
        (List.filter (not o Option.isSome o fact_arg) args)
  in
    Tactical.THEN
      (Tactical.MAP_EVERY Tactic.MP_TAC (List.rev facts),
       Tactical.THEN
         (simpLib.SIMP_TAC boolSimps.bool_ss (sorts @ rewrites),
          intLib.COOPER_TAC))
      goal
  end

(* Isabelle's [arith] is [linarith] and then the Arith_Data tactics,
   [presburger] among them, which is the order kept here:
   [presburger_L102]'s nine nested [ABS] splits are linarith's and time
   intLib out.  The method takes chained facts and no modifier. *)
fun arith_tac args =
  case List.find (not o Option.isSome o fact_arg) args of
      SOME argument =>
        raise ERR "arith_tac"
          (method_arg_name argument ^ " has no counterpart in arith")
    | NONE => Tactical.ORELSE (linarith_tac args, presburger_tac args)

fun tactic_for simpset goal Simp _ args exclusions =
      let
        val facts = List.mapPartial fact_arg args
        val simps = List.mapPartial simp_arg args
        val simplify =
          clasimpLib.with_extensionality simpset
            (clasimpLib.asm_full_simp simpset
               (simps @ simp_controls goal exclusions))
      in
        Tactical.THEN
          (insert_facts facts, simplify)
      end
  (* Isabelle's [auto] simplifies first itself, so the method's simp
     rules reach the engine and no simp runs before it. *)
  | tactic_for simpset goal Auto handed args exclusions =
      with_facts args
        (Tactical.ORELSE
          (predicate_abstraction_tac,
           Tactical.THEN
             (set_equality_pass simpset (List.mapPartial simp_arg args),
              processed_clasimp simpset
                (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2})
                handed (simp_controls goal exclusions))))
  | tactic_for _ goal Blast handed args exclusions =
      (fn state as (assumptions, _) =>
      let
        (* Neither the pass nor the normaliser of the facts reads an
           assumption, so both take the sort as rewrites. *)
        val sorts = sort_rewrites assumptions
        (* Isabelle's [blast] has no [iff:] modifier, so an [iff]
           argument here is ambient and reaches the search as the
           rules the declaration derived, never as an equivalence.
           Letting it into the pass below would turn that pass on for
           every blast goal an [iff] is in scope of. *)
        val simps =
          List.mapPartial simp_arg (List.filter (not o iff_argument) args)
        (* Isabelle's [blast] never unfolds an equation.  One with a
           variable on a side it eliminates by substituting it, and so
           does this search: [blastSearch]'s [HypSubst], oriented on
           exactly that side.  Taking such an equation to membership
           spends the step instead.  [set_L1125_image_Pow_surj] arrives
           as [IMAGE f A = B ==> ...], and dissolving the hypothesis
           loses two things at once -- the equation the search would
           have substituted, and the last [IMAGE] standing under a
           [SUBSET], which is the major premise of [subset_imageE], the
           rule the method itself supplies.  With nothing for that rule
           to match the search is blind.  What the pass is for is
           the equation no substitution reaches, which is the one with
           the same variable on both sides. *)
        fun set_eq_conv term =
          if substitutable term then
            raise ERR "tactic_for" "the search substitutes the equation"
          else hurdUtils.SET_EQ_CONV term
        val set_equality_step =
          Tactic.CONV_TAC
            (Conv.CHANGED_CONV (Conv.ONCE_DEPTH_CONV set_eq_conv))
        val controls_for_simp = simp_controls goal exclusions
        (* The pass is a form pass and not a simplification: the
           rewrites the method unfolds with, and set formers read as the
           predicates they are -- a membership in an abstraction, which
           the set-equality step writes, and a set comprehension over a
           variable, which unfolding a definition stated as one leaves
           and which Isabelle's mem_Collect_eq [iff] takes apart.  The
           search reads a membership in an abstraction the same way
           wherever an instantiation creates one. *)
        fun form_rewrites rewrites =
          pred_setTheory.GSPEC_ETA :: pred_setTheory.IN_ABS ::
          sorts @ rewrites @ controls_for_simp
        val simplify =
          Tactic.CONV_TAC
            (simpLib.SIMP_CONV (pass_simpset (form_rewrites simps)) [])
        (* Isabelle's [blast] never simplifies, so the pass below is
           the [unfolding] the method asked for and nothing else: it
           runs unconditionally exactly where there is a rewrite to run
           it with, and otherwise wherever the goal has a set equality
           the step above will take -- which is not only a goal whose
           own conclusion is one, an equality under a quantifier or a
           connective being reached just the same.  Gating it on the
           argument list instead would make it depend on arguments
           that are not rewrites -- a [dest:] the method named, or the
           ambient claset, which by construction the method did not
           name and which would turn the pass on for every blast goal:
           [classical_L803], a Hilbert-system goal with no rewrite in
           sight, would then exceed the budget. *)
        val preprocess =
          if null simps then
            Tactical.TRY
              (Tactical.THEN
                (set_equality_step, simplify))
          else
            Tactical.THEN
              (Tactical.TRY set_equality_step,
               simplify)
        (* A fact the method supplied is stated in the vocabulary the
           method's own goal had, and the pass above rewrites the goal
           out of it: [finite_dom_map_of] states the finiteness of a
           domain the pass turns into an existential, leaving the
           search two spellings of one set and no way to see they are
           the same.  Isabelle's [unfolding] rewrites the chained facts
           with the goal; here the facts go through the pass wherever
           it runs on the goal -- which is what the test below decides,
           exactly as the tactic does -- and both forms reach the
           search. *)
        fun preprocess_fires () =
          not (null simps) orelse
          Lib.can
            (Conv.CHANGED_CONV (Conv.ONCE_DEPTH_CONV set_eq_conv))
            goal
        fun normalise_with rewrites =
          Conv.QCONV
            (Conv.THENC
              (Conv.TRY_CONV
                 (Conv.ONCE_DEPTH_CONV set_eq_conv),
               simpLib.SIMP_CONV boolSimps.bool_ss
                 (form_rewrites rewrites)))
        fun normalised_by conversion theorem =
          case Lib.total (Conv.CONV_RULE conversion) theorem of
              SOME normalised => normalised
            | NONE => theorem
        fun carried_fact (FactAdd {name, theorem}) =
              let
                (* The pass a fact goes through is the goal's, and the
                   goal is not the fact: a fact left among the rewrites
                   normalises itself to [T], which states nothing. *)
                val others =
                  List.filter
                    (fn rewrite =>
                      not (aconv (Thm.concl rewrite) (Thm.concl theorem)))
                    simps
                val rewritten = normalised_by (normalise_with others) theorem
              in
                if aconv (Thm.concl theorem) (Thm.concl rewritten) then []
                else [FactAdd {name = name, theorem = rewritten}]
              end
          | carried_fact _ = []
        (* Only a fact is carried, so without one there is nothing to
           ask the pass about. *)
        val fact_args =
          args @
          (if List.exists (Option.isSome o fact_arg) args andalso
              preprocess_fires ()
           then List.concat (map carried_fact args)
           else [])
        fun trace_residual (goal as (_, target)) =
          (if blast_residual_tracing then
             TextIO.print
               ("blast residual: " ^ Parse.term_to_string target ^ "\n")
           else
             ();
           Tactical.ALL_TAC goal)
      in
        with_facts fact_args
          (Tactical.THEN
            (preprocess,
             Tactical.THEN
               (trace_residual,
                blast_with_ambient handed
                  (classical_controls exclusions))))
          state
      end)
  (* Isabelle's [force] clarifies before it simplifies. *)
  | tactic_for simpset goal Force handed args exclusions =
      with_facts args
        (Tactical.THEN
          (set_equality_pass simpset (List.mapPartial simp_arg args),
           processed_clasimp simpset clasimpLib.CS_FORCE_TAC
             handed (simp_controls goal exclusions)))
  | tactic_for simpset goal Fastforce handed args exclusions =
      with_facts args
        (Tactical.THEN
          (set_equality_pass simpset (List.mapPartial simp_arg args),
           processed_clasimp simpset clasimpLib.CS_FASTFORCE_TAC
             handed (simp_controls goal exclusions)))
  | tactic_for _ _ Safe _ args exclusions =
      with_facts args
        (classicalLib.SAFE_TAC
          (all_classical_args args @ classical_controls exclusions))
  | tactic_for _ _ Clarify _ args exclusions =
      with_facts args
        (classicalLib.CLARIFY_TAC
          (all_classical_args args @ classical_controls exclusions))
  | tactic_for simpset goal Clarsimp handed args exclusions =
      with_facts args
        (processed_clasimp simpset clasimpLib.CS_CLARSIMP_TAC
          handed (simp_controls goal exclusions))
  | tactic_for simpset goal Aesop handed args exclusions =
      with_facts args
        (processed_clasimp simpset
          (aesopLib.CS_AESOP_TAC aesopLib.default_config)
          handed (simp_controls goal exclusions))
  (* Isabelle's metis reads its facts in the normal form its simp leaves
     goals in; the ambient simpset here imposes normal forms the library
     does not state its lemmas in, so the facts enter in both. *)
  | tactic_for _ _ Metis _ args _ =
      benchMetis.AMBIENT_METIS_TAC (List.mapPartial fact_arg args)
  | tactic_for _ _ Linarith _ args _ = linarith_tac args
  | tactic_for _ _ Arith _ args _ = arith_tac args
  | tactic_for _ _ Presburger _ args _ = presburger_tac args

(* Each invocation's simpset is prepared before the goal runs and handed
   to the tactic its invocation compiles to: the goal's context with the
   ambient rows of the invocation's scope installed ([scope_split]).  A
   recipe cannot change what it would contain: it is derived from the
   goal and the ambient declarations, and compiling a recipe reads both
   without touching either.  The preparations are listed in the order
   the recipe's invocations are met left to right, which is the order
   [compile_recipe] takes them in. *)
type prepared_invocation =
  {handed : (origin * method_arg) list, simpset : simpLib.simpset}

fun invocation_splits entry recipe =
  let
    fun collect (Invoke (tactic_id, args)) tail =
          scope_split entry tactic_id (recipe_args entry args) :: tail
      | collect (Then (left, right)) tail = collect left (collect right tail)
      | collect (AllGoals (left, right)) tail =
          collect left (collect right tail)
      | collect (Repeat inner) tail = collect inner tail
  in
    collect recipe []
  end

(* The splits depend on the goal, the recipe and what the setters above
   install -- the definitional context, the ambient citations, the
   correspondences, the class facts -- and on the implicit rewrites the
   goal comparison unfolds with; the tables they fill on the way only
   remember what those determine.  A goal run again is a run of the
   same entry, which the timing harness makes in blocks, so the splits
   of the goals run most recently are kept while the same declarations
   are installed. *)
fun installed_declarations () =
  (!definitional_context, !ambient_citations, !crossing, !class_facts,
   Rewrite.implicit_rewrites ())

val remembered_splits =
  let
    val same = Portable.pointer_eq
    fun same_declarations (a, b, c, d, e) (a', b', c', d', e') =
      same (a, a') andalso same (b, b') andalso same (c, c') andalso
      same (d, d') andalso same (e, e')
  in
    memoUtil.bounded_memo 16
      (fn (entry, recipe, declarations) =>
       fn (entry', recipe', declarations') =>
         same (entry, entry') andalso same (recipe, recipe') andalso
         same_declarations declarations declarations')
      (fn (entry, recipe, _) => invocation_splits entry recipe)
  end

fun prepared_invocations simpset_for (entry : corpus_goal) recipe =
  map (fn (rewrites, handed) =>
         {handed = handed, simpset = simpset_for rewrites})
    (remembered_splits (entry, recipe, installed_declarations ()))

fun compile_recipe (prepared : prepared_invocation list) entry recipe =
  let
    fun compile (Invoke (tactic_id, _))
                (({handed, simpset} : prepared_invocation) :: rest) =
          (tactic_for (with_normalised_subjects simpset (map #2 handed))
             (#goal entry) tactic_id handed (map #2 handed) (#excl entry),
           rest)
      | compile (Invoke _) [] =
          raise ERR "compile_recipe" "an invocation was not prepared"
      | compile (Then (left, right)) prepared =
          let
            val (first, rest) = compile left prepared
            val (second, rest) = compile right rest
          in
            (Tactical.THEN1 (first, second), rest)
          end
      | compile (AllGoals (left, right)) prepared =
          let
            val (first, rest) = compile left prepared
            val (second, rest) = compile right rest
          in
            (Tactical.THEN (first, second), rest)
          end
      (* Isabelle's [+] applies its method once and then repeats it, so
         a recipe that never applies fails rather than passing the goal
         on. *)
      | compile (Repeat inner) prepared =
          let val (step, rest) = compile inner prepared
          in (Tactical.THEN (step, Tactical.REPEAT step), rest)
          end
  in
    #1 (compile recipe prepared)
  end

(* Compare the declarations that would survive deletion. This check
   needs their names and statements, so the rule indexes can stay shared. *)
fun remaining_claset_comparison goal (excl : exclusion list) =
  let
    val names =
      HOLset.fromList String.compare
        (List.concat (map (claset_names o #name) excl))
  in
    (fn name => not (HOLset.member (names, name)), compare_with_goal goal)
  end

fun has_remaining_claset_analogue claset goal excl =
  let
    val (retained, compare) = remaining_claset_comparison goal excl
  in
    case cached_ambient_claset claset of
        SOME statements =>
          List.exists (fn ({name, ...}, statement) =>
            retained name andalso compare statement) statements
      | NONE =>
          (* One-off clasets can validate without replacing the snapshot
             that corpus preparation will reuse. *)
          List.exists (fn (_, (name, theorem)) =>
            retained name andalso compare (theorem_statement theorem))
            (clasetLib.rules_of claset)
  end

fun remaining_iff_analogues goal (excl : exclusion list) =
  let
    val compare = compare_with_goal goal
  in
    List.mapPartial
      (fn ({name, ...} : exclusion, statement) =>
        if not (List.exists (equal name o #name) excl) andalso
           compare statement
        then SOME name
        else NONE)
      (ambient_iff_statements ())
  end

fun exclusions_effective claset ({goal, excl, ...} : corpus_goal) =
  let
    val base_names = map #name excl
    fun supplied_is_analogue ({name, theorem} : exclusion) =
      theorem_is_goal goal theorem orelse restates base_names name
    fun has_remaining_rewrite () =
      let
        val statements = current_simpset_statements ()
        val compare = compare_with_goal goal
        fun unexcluded (theorem, statement) =
          compare statement andalso
          List.exists
            (fn location =>
              not (List.exists (equal (location_name location)) base_names))
            (DB.revlookup theorem)
      in
        List.exists unexcluded statements
      end
  in
    List.all supplied_is_analogue excl andalso
    not (has_remaining_claset_analogue claset goal excl)
    andalso
    not (has_remaining_rewrite ()) andalso
    null (remaining_iff_analogues goal excl)
  end

fun exclusion_diagnostic claset ({goal, excl, ...} : corpus_goal) =
  let
    val bad_supplied =
      map
        (fn ({name, theorem} : exclusion) =>
          name ^ ": " ^ Parse.term_to_string (Thm.concl theorem))
        (List.filter
          (fn ({name, theorem} : exclusion) =>
            not (theorem_is_goal goal theorem orelse
                 restates (map #name excl) name)) excl)
    val (retained, compare) = remaining_claset_comparison goal excl
    val remaining =
      List.mapPartial
        (fn ({name, ...}, statement) =>
          if retained name andalso compare statement then SOME name else NONE)
        (ambient_claset_statements claset)
    fun rewrite_names theorem =
      case DB.revlookup theorem of
          [] => ["<unnamed>"]
        | locations => map location_name locations
    val remaining_rewrites =
      List.concat
        (map rewrite_names
          (List.filter
            (fn theorem =>
              case DB.revlookup theorem of
                  [] => false
                | locations =>
                    List.exists
                      (fn location =>
                        not
                          (List.exists (equal (location_name location))
                            (map #name excl)))
                      locations)
            (simpset_analogues goal)))
  in
    "non-analogues = [" ^ String.concatWith ", " bad_supplied ^
    "], goal = " ^ Parse.term_to_string goal ^
    ", remaining rules = [" ^
    String.concatWith ", " remaining ^
    "], remaining rewrites = [" ^
    String.concatWith ", " remaining_rewrites ^
    "], remaining iff declarations = [" ^
    String.concatWith ", " (remaining_iff_analogues goal excl) ^ "]"
  end

(* Runs [work] under [budget], NONE if the budget expired.

   [Timeout.apply] runs its payload under the caller's thread
   attributes, which here admit asynchronous interrupts: a runaway
   computation really is cut off, as the selftest checks directly.  A
   tactic can still overrun its budget by a wide margin, but not for
   want of an interrupt -- see the note on swallowed interrupts in
   README.md. *)
fun within_budget budget work =
  SOME (Timeout.apply budget work ())
  handle Timeout.TIMEOUT _ => NONE

(* A source result's variables are fixed in the proof state the method
   runs on: Isabelle's premises are that subgoal's, and the lemma's
   variables are its parameters.  A corpus goal states the result
   closed, so the same premises arrive as the antecedents of a
   conclusion under a binder -- where the implication congruence offers
   a premise only the premises before it, and no premise reaches the
   assumptions the method reads.  Fixing the parameters first is what
   the generated corpus files write out by hand, stating a source
   result with free variables; this is the same goal for the entries
   that state it closed. *)
(* The goal [term] with its class premises removed, the premises, and
   the justification taking a proof of the first, under the premises,
   to a proof of [term].  A binder whose variable a class premise
   mentions is removed too, its variable renamed apart from [avoid]. *)
fun without_class_premises avoid term =
  case Lib.total boolSyntax.dest_forall term of
      SOME (variable, body) =>
        let
          val fixed = Term.variant avoid variable
          val (premises, rest, justify) =
            without_class_premises (fixed :: avoid)
              (Term.subst [variable |-> fixed] body)
        in
          if List.exists (Term.free_in fixed) premises then
            (premises, rest, Thm.GEN fixed o justify)
          else
            (premises, boolSyntax.mk_forall (fixed, rest),
             fn theorem => Thm.GEN fixed (justify (Thm.SPEC fixed theorem)))
        end
    | NONE =>
        case Lib.total boolSyntax.dest_imp_only term of
            SOME (premise, conclusion) =>
              let
                val (premises, rest, justify) =
                  without_class_premises avoid conclusion
              in
                if is_class_premise premise then
                  (premise :: premises, rest, Thm.DISCH premise o justify)
                else
                  (premises, boolSyntax.mk_imp (premise, rest),
                   fn theorem =>
                     Thm.DISCH premise (justify (Drule.UNDISCH theorem)))
              end
          | NONE => ([], term, Lib.I)

fun fix_class_premises (assumptions, conclusion) =
  let
    val (premises, rest, justify) =
      without_class_premises (free_varsl (conclusion :: assumptions))
        conclusion
    val fixed = Lib.op_mk_set aconv (rev premises)
  in
    if null premises then Tactical.ALL_TAC (assumptions, conclusion)
    else
      fn _ =>
        ([(fixed @ assumptions, rest)],
         fn [theorem] => justify theorem
          | _ => raise ERR "fix_class_premises" "one subgoal expected")
  end

val fix_parameters =
  Tactical.THEN (Tactical.REPEAT Tactic.GEN_TAC, fix_class_premises)

(* Isabelle's [split_tupled_all] is a rule about the proof state's
   parameters: [(!!x. PROP P x) == (!!a b. PROP P (a, b))], which a
   method's simp applies to the [!!p] a lemma quantifies its goal over
   and to nothing else.  A variable the statement fixes is not a
   parameter, and an object-level rule such as [split_option_all] is
   not about parameters at all.  The translation keeps the parameters
   as the goal's outermost [!]; a [ParameterRewrite] citation is
   applied to that prefix, and again to the parameters it makes, before
   [fix_parameters] fixes them. *)
fun parameter_rewrites recipe =
  let
    fun rules (Invoke (_, arguments)) =
          List.mapPartial
            (fn ParameterRewrite {theorem, ...} => SOME theorem | _ => NONE)
            arguments
      | rules (Then (left, right)) = rules left @ rules right
      | rules (AllGoals (left, right)) = rules left @ rules right
      | rules (Repeat inner) = rules inner
  in
    rules recipe
  end

fun split_parameters [] = Tactical.ALL_TAC
  | split_parameters rules =
      let
        val rewrite = Conv.FIRST_CONV (map Conv.HO_REWR_CONV rules)
        fun prefix term =
          if boolSyntax.is_forall term then
            Conv.ORELSEC
              (Conv.THENC (rewrite, prefix), Conv.QUANT_CONV prefix) term
          else Conv.ALL_CONV term
      in
        Tactic.CONV_TAC prefix
      end

(* The class premises the goal's proof state assumes once
   [fix_parameters] has run: the relations a class fact is declared
   at. *)
fun fixed_class_premises goal =
  case fix_parameters ([], goal) (Context.snapshot ()) of
      ([(assumptions, _)], _) => List.filter is_class_premise assumptions
    | _ => []

fun is_class_fact ({theorem, ...} : named_thm) =
  List.exists (fn fact => Portable.pointer_eq (fact, theorem)) (!class_facts)

fun class_instance (entry as {name, theorem} : named_thm) premise =
  case List.find
         (fn (fact, made_at, _, _) =>
            Portable.pointer_eq (fact, theorem) andalso
            aconv made_at premise)
         (Symtab.lookup_list (!class_instances_made) name) of
      SOME (_, _, instance, _) => instance
    | NONE =>
        let
          val instance =
            Conv.BETA_RULE
              (Drule.UNDISCH (Drule.ISPEC (Term.rand premise) theorem))
          val made = {name = name, theorem = instance}
        in
          class_instances_made :=
            Symtab.cons_list
              (name,
               (theorem, premise, made,
                memoized_citation (Thm.concl instance)))
              (!class_instances_made);
          made
        end

fun class_instances goal (entry as {theorem, ...} : named_thm) =
  if is_class_fact entry then
    List.mapPartial
      (fn premise =>
        if Term.same_const (class_of theorem)
             (#1 (boolSyntax.strip_comb premise))
        then SOME (class_instance entry premise)
        else NONE)
      (fixed_class_premises goal)
  else [entry]

fun at_class_premises goal arguments =
  let
    fun instances make entry = map make (class_instances goal entry)
    fun at argument =
      case argument of
          RewriteAdd entry => instances RewriteAdd entry
        | RewriteAddBottomUp entry => instances RewriteAddBottomUp entry
        | IffAdd entry => instances IffAdd entry
        | IntroAdd (strength, entry) =>
            instances (fn e => IntroAdd (strength, e)) entry
        | ElimAdd (strength, entry) =>
            instances (fn e => ElimAdd (strength, e)) entry
        | DestAdd (strength, entry) =>
            instances (fn e => DestAdd (strength, e)) entry
        | _ => [argument]
  in
    List.concat (map at arguments)
  end

(* What is timed, and what the budget is spent on, is the tactic.
   Preparing the goal's simpset is neither: it asks the circularity
   guard about every ambient rewrite. It depends on the goal and the
   ambient declarations and is done before the clock starts. *)
fun run_goal_with_timing {now, prepare} budget recipe
      (entry : corpus_goal) =
  let
    val ctxt = Context.snapshot ()
    val invocations = ref []
    val preparing = now ()
    fun build () =
      let
        val base = clean_simpset ctxt entry
        val facts = linarithData.arith_facts_of ctxt
        fun simpset_for rewrites = scope_simpset (base, facts, rewrites)
      in
        invocations := prepared_invocations simpset_for entry recipe;
        simpset_for []
      end
    val simpset = prepare build
    (* A recipe that reads no simpset does not build one ([run_goal]);
       its invocations are taken apart here, still before the clock. *)
    val prepared =
      case !invocations of
          [] => prepared_invocations (fn _ => simpset) entry recipe
        | made => made
    val started = now ()
    val residual = ref "tactic returned residual goals or failed"
    fun goal_text (assumptions, conclusion) =
      (if null assumptions then ""
       else String.concatWith ", " (map Parse.term_to_string assumptions) ^
            " |- ") ^
      Parse.term_to_string conclusion
    fun run () =
      case Tactical.VALID
             (Tactical.EVERY
                [split_parameters (parameter_rewrites recipe),
                 fix_parameters,
                 preserve_target (compile_recipe prepared entry recipe)])
             ([], #goal entry) ctxt of
          ([], _) => true
        | (goals, _) =>
            (residual :=
               "residual goals: [" ^
               String.concatWith "; " (map goal_text goals) ^ "]";
             false)
    val timed_out = ref false
    val solved =
      (case within_budget budget run of
           SOME outcome => outcome
         | NONE => (timed_out := true; false))
      handle Portable.Interrupt => raise Portable.Interrupt
           | exn =>
               raise ERR "run_goal"
                 (recipe_name recipe ^ " on " ^ #id entry ^ ": " ^
                  Feedback.exn_to_string exn)
    val elapsed = Time.- (now (), started)
  in
    {outcome =
       if !timed_out orelse not (Time.< (elapsed, budget)) then TIMEOUT
       else if solved then SOLVED elapsed
       else FAILED (!residual),
     preparation = Time.- (started, preparing)}
  end
  handle Portable.Interrupt => raise Portable.Interrupt
       | exn =>
           {outcome = FAILED (Feedback.exn_to_string exn),
            preparation = Time.zeroTime}

fun uses_simpset Safe = false
  | uses_simpset Blast = false
  | uses_simpset Clarify = false
  | uses_simpset Metis = false
  | uses_simpset Linarith = false
  | uses_simpset Arith = false
  | uses_simpset Presburger = false
  | uses_simpset _ = true

fun run_goal_measured budget recipe =
  let
    val prepare =
      if recipe_uses uses_simpset recipe then fn build => build ()
      else fn _ => simpLib.empty_ss
  in
    run_goal_with_timing {now = Time.now, prepare = prepare} budget recipe
  end

fun run_goal budget recipe goal =
  #outcome (run_goal_measured budget recipe goal)

fun id_set ids = HOLset.fromList String.compare ids

fun duplicate_goal_pairs (goals : corpus_goal list) =
  let
    (* Index goals to the right, keeping both sides of each pair in the
       same order as in the corpus for diagnostics. *)
    fun add ({id,goal,...} : corpus_goal, (index,pairs)) =
      let
        val later = Option.getOpt (Redblackmap.peek (index,goal), [])
        val pairs = List.foldr (fn (other,rest) => (id,other) :: rest)
                      pairs later
      in
        (Redblackmap.insert (index,goal,id :: later),pairs)
      end
  in
    #2 (List.foldr add (Redblackmap.mkDict Term.compare,[]) goals)
  end

fun is_translation ({cause = TranslationGap, ...} : shortfall) = true
  | is_translation _ = false

fun validate_corpus {family, goals, shortfalls} =
  let
    val goal_ids = map #id goals
    val shortfall_ids = map #id shortfalls
    val goal_set = id_set goal_ids
    val duplicate_pairs = duplicate_goal_pairs goals
    val circular =
      List.filter
        (not o null o direct_recipe_arguments) goals
    fun is_goal id = HOLset.member (goal_set,id)
    val unknown =
      List.filter
        (fn (item as {id, ...} : shortfall) =>
          not (is_goal id) andalso not (is_translation item)) shortfalls
    val misplaced_translation =
      List.filter
        (fn ({id, ...} : shortfall) => is_goal id)
        (List.filter is_translation shortfalls)
    val valid_entries =
      List.all
        (fn ({id, date, note, ...} : shortfall) =>
          id <> "" andalso date <> "" andalso note <> "") shortfalls
  in
    if HOLset.numItems goal_set <> length goal_ids then
      raise ERR "validate_corpus" (family ^ ": duplicate corpus goal id")
    else if not (null duplicate_pairs) then
      raise ERR "validate_corpus"
        (family ^ ": aconv corpus goals: " ^
         String.concatWith ", "
           (map (fn (left, right) => left ^ "=" ^ right)
             duplicate_pairs))
    else if not (null circular) then
      raise ERR "validate_corpus"
        (family ^ ": recipes supply their measured theorem: " ^
         String.concatWith ", " (map #id circular))
    else if HOLset.numItems (id_set shortfall_ids) <> length shortfall_ids then
      raise ERR "validate_corpus" (family ^ ": duplicate shortfall id")
    else if not valid_entries then
      raise ERR "validate_corpus"
        (family ^ ": shortfalls need non-empty id, date, and note")
    else if not (null unknown) then
      raise ERR "validate_corpus"
        (family ^ ": unknown shortfalls: " ^
         String.concatWith ", " (map #id unknown))
    else if not (null misplaced_translation) then
      raise ERR "validate_corpus"
        (family ^ ": translation gaps unexpectedly have HOL goals: " ^
         String.concatWith ", " (map #id misplaced_translation))
    else
      ()
  end

fun assert_validated_accounting {family, goals, shortfalls, gated} =
  let
    val goal_ids = map #id goals
    val gated_ids = map #1 gated
    val goal_set = id_set goal_ids
    val gated_set = id_set gated_ids
    val missing_runs =
      List.filter
        (fn id => not (HOLset.member (gated_set,id))) goal_ids
    val extra_runs =
      List.filter
        (fn id => not (HOLset.member (goal_set,id))) gated_ids
    val solved =
      map #1 (List.filter (outcome_solved o #2) gated)
    val shortfall_set =
      id_set (map #id (List.filter (not o is_translation) shortfalls))
    val expected =
      List.filter
        (fn id => not (HOLset.member (shortfall_set,id))) goal_ids
    val expected_set = id_set expected
  in
    if not (null missing_runs) orelse not (null extra_runs) then
      raise ERR "assert_accounting" (family ^ ": gated result id drift")
    else if length solved <> length expected orelse
            not (List.all (fn id => HOLset.member (expected_set,id)) solved)
    then
      raise ERR "assert_accounting"
        (family ^ ": solved/shortfall drift; solved = [" ^
         String.concatWith ", " solved ^ "], expected = [" ^
         String.concatWith ", " expected ^ "], outcomes = [" ^
         String.concatWith ", "
           (map (fn (id, result) => id ^ "=" ^ outcome_text result)
             gated) ^ "]")
    else
      ()
  end

fun assert_accounting (args as {family, goals, shortfalls, ...}) =
  (validate_corpus {family = family, goals = goals, shortfalls = shortfalls};
   assert_validated_accounting args)

fun selected level ({representative, ...} : corpus_goal) =
  level >= 2 orelse representative

(* Which goals of a corpus family a debugging run wants to see.  Only
   [run_corpus_family] applies it, so it never reaches the hand-built
   families the selftest measures the harness itself with, whose
   exact-set checks it would break.  [restrict] takes the restriction
   rather than reading the environment, so it is checkable without
   one. *)
type restriction = {
  shortfalls_only : bool,
  goals_wanted : (string * string list) option
}

fun restrict ({shortfalls_only, goals_wanted} : restriction)
      {family, goals : corpus_goal list, shortfalls : shortfall list} =
  let
    val wanted =
      case goals_wanted of
          SOME (selected_family, ids) =>
            if selected_family = family then SOME (id_set ids) else NONE
        | NONE => NONE
    val execution_shortfalls =
      if shortfalls_only then
        SOME
          (id_set
            (List.mapPartial
              (fn {id, cause, ...} =>
                if cause = TranslationGap then NONE else SOME id)
              shortfalls))
      else NONE
    fun includes NONE _ = true
      | includes (SOME ids) id = HOLset.member (ids, id)
  in
    case (execution_shortfalls, wanted) of
        (NONE, NONE) => goals
      | _ =>
          List.filter
            (fn {id, ...} =>
              includes execution_shortfalls id andalso includes wanted id)
            goals
  end

fun environment_restriction () =
  {shortfalls_only =
     OS.Process.getEnv "HOLBENCHSHORTFALLSONLY" = SOME "1",
   goals_wanted =
     case (OS.Process.getEnv "HOLBENCHFAMILY",
           OS.Process.getEnv "HOLBENCHGOAL") of
         (SOME family, SOME ids) =>
           SOME (family, String.tokens (equal #",") ids)
       | _ => NONE}

fun run_family {family, goals, shortfalls, budget, battery, level} =
  let
    val selected_goals = List.filter (selected level) goals
    val selected_ids = id_set (map #id selected_goals)
    val selected_shortfalls =
      List.filter
        (fn ({id, cause, ...} : shortfall) =>
          HOLset.member (selected_ids,id) orelse
          (level >= 2 andalso cause = TranslationGap)) shortfalls
    val _ = validate_corpus
      {family = family, goals = selected_goals,
       shortfalls = selected_shortfalls}
    val _ =
      if diagnostics_enabled () then
        diagnostic_output ("## " ^ family ^ "\n\n")
      else
        ()
    val _ =
      List.app
        (fn goal =>
          if exclusions_effective (clasetLib.the_claset ()) goal
          then ()
          else
            raise ERR "run_family"
              (family ^ ": ineffective self-analogue exclusion for " ^
               #id goal ^ "; " ^
               exclusion_diagnostic (clasetLib.the_claset ()) goal))
        selected_goals
    fun run_gated goal =
      let
        val _ =
          if OS.Process.getEnv "HOLBENCHPROGRESS" = SOME "1" then
            (TextIO.print (family ^ ": " ^ #id goal ^ " ... ");
             TextIO.flushOut TextIO.stdOut)
          else
            ()
        val diagnostic_timer =
          if diagnostics_enabled () then SOME (Timer.startRealTimer ())
          else NONE
        val ({outcome = result, preparation}, work) =
          searchWork.measure
            (fn () => run_goal_measured budget (#recipe goal) goal)
        val _ =
          case diagnostic_timer of
              NONE => ()
            | SOME timer =>
              let
                val elapsed = Timer.checkRealTimer timer
                val exclusion_names = map #name (#excl goal)
                fun is_excluded name =
                  List.exists (equal name) exclusion_names
                val excluded_claset =
                  map (#1 o #2)
                    (List.filter
                      (fn (_, (name, thm)) =>
                        is_excluded name andalso
                        theorem_is_goal (#goal goal) thm)
                      (clasetLib.rules_of (clasetLib.the_claset ()))) @
                  List.mapPartial
                    (fn ({name, theorem}, _) =>
                      if is_excluded name andalso
                         theorem_is_goal (#goal goal) theorem
                      then SOME name
                      else NONE)
                    (ambient_iff_statements ())
                val excluded_simpset =
                  map #name
                    (List.filter (is_excluded o #name)
                      (List.concat
                        (map named_rewrite (simpset_analogues (#goal goal)))))
                val classification =
                  case List.find
                         (fn ({id, ...} : shortfall) => id = #id goal)
                         selected_shortfalls of
                      NONE => "None"
                    | SOME {note, ...} =>
                        (case String.tokens (equal #":") note of
                             [] => "Unclassified"
                           | first :: _ => first)
                val search_statistics = searchWork.render work
              in
                diagnostic_output
                  (String.concat
                    ["### ", #id goal, "\n\n",
                     "- Source method: `", #source_method goal, "`\n",
                     "- Assigned recipe: `", recipe_name (#recipe goal),
                     "`\n",
                     "- Excluded ambient simp analogues: ",
                     "[", String.concatWith ", " excluded_simpset, "]\n",
                     "- Excluded ambient claset analogues: ",
                     "[", String.concatWith ", " excluded_claset, "]\n",
                     "- Outcome: `", outcome_text result, "`\n",
                     "- Elapsed: `", Time.toString elapsed, "`\n",
                     "- Search statistics: ", search_statistics, "\n",
                     "- Working classification: `", classification,
                     "`\n\n"])
              end
        val _ =
          if OS.Process.getEnv "HOLBENCHPROGRESS" = SOME "1" then
            TextIO.print (outcome_text result ^ "\n")
          else
            ()
      in
        (#id goal, result, work, SOME preparation)
      end
    (* A restatement measures no automation, so it is not run: its
       record, which says why, stands in for the outcome. *)
    val restated =
      id_set
        (List.mapPartial
          (fn ({id, cause, ...} : shortfall) =>
            if cause = Restatement then SOME id else NONE)
          selected_shortfalls)
    fun is_restated goal = HOLset.member (restated, #id goal)
    fun measure goal =
      if is_restated goal then
        (#id goal, FAILED "a restatement, not run", searchWork.zero, NONE)
      else run_gated goal
    val measured = map measure selected_goals
    val gated = map (fn (id, result, _, _) => (id, result)) measured
    val work_done = map (fn (id, _, work, _) => (id, work)) measured
    val preparation =
      List.mapPartial
        (fn (id, _, _, prepared) =>
          Option.map (fn time => (id, time)) prepared)
        measured
    val _ =
      assert_validated_accounting
        {family = family, goals = selected_goals,
         shortfalls = selected_shortfalls, gated = gated}
    fun run_battery goal tactic_id =
      let
        val progress =
          OS.Process.getEnv "HOLBENCHPROGRESS" = SOME "1"
        val _ =
          if progress then
            (TextIO.print
               (family ^ " battery: " ^ #id goal ^ " " ^
                tactic_name tactic_id ^ " ... ");
             TextIO.flushOut TextIO.stdOut)
          else
            ()
        val detailed_result =
          run_goal budget (Invoke (tactic_id, [])) goal
        val result =
          case detailed_result of
              FAILED _ => FAILED "additional observation failed"
            | outcome => outcome
        val _ =
          if progress then
            TextIO.print (outcome_text result ^ "\n")
          else
            ()
      in
        (#id goal, tactic_id, result)
      end
    val battery_results =
      if level < 2 orelse
         OS.Process.getEnv "HOLBENCHNOBATTERY" = SOME "1"
      then []
      else
        List.concat
          (map
            (fn goal =>
              map
                (run_battery goal)
                (List.filter
                   (fn tactic_id =>
                     not (recipe_has_tactic tactic_id (#recipe goal)))
                   battery))
            (List.filter (not o is_restated) selected_goals))
  in
    {gated = gated, work = work_done, preparation = preparation,
     battery = battery_results}
  end

(* A corpus family is measured under whatever restriction the run asked
   for; a family built by hand is measured as it is given. *)
fun run_corpus_family {family, goals, shortfalls, budget, battery, level} =
  run_family
    {family = family,
     goals =
       restrict (environment_restriction ())
         {family = family, goals = goals, shortfalls = shortfalls},
     shortfalls = shortfalls, budget = budget, battery = battery,
     level = level}

end
