structure linarithLib :> linarithLib =
struct

structure ThreadLocal = memoUtil.Local

open Abbrev HolKernel Drule

val ERR = mk_HOL_ERR "linarithLib"

(* The budget rides beside the meter for the nested budgeted entries,
   and the linarith.trace level the search reports at beside both.  The
   tactics take the level from the context they are applied in. *)
type work =
  {meter : searchBudget.charger, budget : searchBudget.budget option,
   level : traceUtil.level, limited : bool ref}

fun free_work level : work =
  {meter = searchBudget.free_charger, budget = NONE, level = level,
   limited = ref false}

fun budget_work budget level : work =
  {meter = searchBudget.charger budget, budget = SOME budget,
   level = level, limited = ref false}

fun candidate (work : work) = #candidate (#meter work) ()
fun application (work : work) = #application (#meter work) ()
fun normalization (work : work) = #normalization (#meter work) ()

fun insert_facts_with (work : work) facts =
  case #budget work of
      NONE => clasetLib.INSERT_FACTS_TAC facts
    | SOME budget => clasetLib.INSERT_FACTS_TAC_BUDGETED budget facts

fun prove (term, tactic) =
  case tactic ([], term) (Context.snapshot()) of
      ([], validation) => validation []
    | _ => raise ERR "prove" "proof left goals"

val same_type = linarithData.same_type

fun is_abbrev_application tm =
  Term.is_comb tm andalso
  Term.same_const (Term.rator tm) markerSyntax.abbrev_tm

fun strip_abbrev tm =
  if is_abbrev_application tm then strip_abbrev (Term.rand tm) else tm

fun strip_literal_abbrev tm =
  let val body = strip_abbrev tm
  in
    case Lib.total boolSyntax.dest_neg body of
        SOME inner =>
          if is_abbrev_application inner then
            boolSyntax.mk_neg (strip_abbrev inner)
          else body
      | NONE => body
  end

fun relation_carrier tm =
  let
    fun strip dest t =
      let val body = strip_abbrev t
      in
        case Lib.total dest body of
            SOME (_, rest) => strip dest rest
          | NONE => body
      end
    val body1 = strip boolSyntax.dest_imp_only
                  (strip boolSyntax.dest_forall tm)
    val body =
      case Lib.total boolSyntax.dest_neg body1 of
          SOME inner => strip_abbrev inner
        | NONE => body1
  in
    case Lib.total boolSyntax.dest_eq body of
        SOME (left, right) =>
          if same_type (Term.type_of left) (Term.type_of right) andalso
             not (same_type (Term.type_of left) Type.bool)
          then SOME (Term.type_of left)
          else NONE
      | NONE =>
          (case Lib.total strip_comb body of
               SOME (_, [left, right]) =>
                 if same_type (Term.type_of left) (Term.type_of right) andalso
                    not (same_type (Term.type_of left) Type.bool) andalso
                    same_type (Term.type_of body) Type.bool
                 then SOME (Term.type_of left)
                 else NONE
             | _ => NONE)
  end

fun no_instance_for ty =
  case linarithData.instance_for ty of
      SOME _ => NONE
    | NONE => SOME ty

(* The relation is the order or the strict order of a registered
   carrier, whose every literal the procedure decides. *)
fun decides_relation relation =
  case Lib.total (Type.dom_rng o Term.type_of) relation of
      NONE => false
    | SOME (carrier, _) =>
        case linarithData.instance_for carrier of
            NONE => false
          | SOME ({dest = {dest_less, dest_leq, ...}, ...}
                    : linarithData.linarith_instance) =>
              let val x = Term.mk_var ("x", carrier)
              in
                case Lib.total Term.list_mk_comb (relation, [x, x]) of
                    NONE => false
                  | SOME atom => Lib.can dest_less atom orelse
                                 Lib.can dest_leq atom
              end

fun registered_carriers () =
  String.concatWith ", "
    (map (Parse.type_to_string o #ty) (linarithData.all_instances ()))

(* The carrier is a guess about where the arithmetic is, never a
   precondition on the goal -- a contradictory context refutes a
   conclusion of any type -- so it explains a failure rather than
   preventing an attempt.  The roster comes from the registry, so a
   carrier registered later cannot leave it stale. *)
fun unregistered_hint conclusion =
  case Option.mapPartial no_instance_for (relation_carrier conclusion) of
      NONE => ""
    | SOME ty =>
        " (no linarith instance for " ^ Parse.type_to_string ty ^
        "; registered: " ^ registered_carriers () ^ ")"

val search_failed = "linear arithmetic found no proof"
exception Declined of string

(* The hint travels with the search rather than being recomputed at the
   failure site: CCONTR_TAC has replaced the conclusion by F long before
   the search gives up. *)
fun failure function hint = ERR function (search_failed ^ hint)
fun no_proof function hint = raise failure function hint

fun decline hint = raise Declined hint

fun reject function name =
  raise ERR function (name ^ " marker is not accepted by " ^ function)

fun plain_argument function theorem =
  let
    val {simp_rules, iff_rules, simp_controls, rest} =
      clasetLib.classify_simp_args [theorem]
  in
    if not (null simp_rules) then reject function "Simp"
    else if not (null iff_rules) then reject function "Iff"
    else if not (null simp_controls) then
      reject function "simplifier-control"
    else
      case rest of
          [plain] =>
            (case clasetLib.marker_of plain of
                 SOME {name,...} => reject function name
               | NONE => plain)
        | _ =>
            raise ERR function "internal argument-classification error"
  end

(* A Split argument is held to the same P-form wherever it is offered:
   the entries below differ only in what they do with an accepted one,
   so an entry that rejects splits still rejects a malformed split as
   malformed rather than as a split. *)
fun classify_split_argument function theorem =
  case markerLib.dest_directive theorem of
      SOME (markerLib.DSplit split) =>
        (linarithData.check_asm_split function
           "Split theorem (expected P-form)" split;
         SOME split)
    | _ => NONE

fun simple_argument function theorem =
  case classify_split_argument function theorem of
      SOME _ => reject function "Split"
    | NONE => plain_argument function theorem

(* Both lists come out in argument order.  The fold is still the
   left-to-right one, and reverses at the end rather than being a
   foldr, because classification is where a malformed argument is
   rejected: this way the first bad argument is the one reported, as it
   is under the map SIMPLE_LINARITH_TAC classifies with. *)
fun full_arguments function arguments =
  let
    fun add (theorem, (facts, splits)) =
      case classify_split_argument function theorem of
          SOME split => (facts, split :: splits)
        | NONE => (plain_argument function theorem :: facts, splits)
    val (facts, splits) = List.foldl add ([], []) arguments
  in
    (List.rev facts, List.rev splits)
  end

(* A goal the arithmetic cannot refute is not yet a failure: the search
   splits it and asks again.  So refute answers NONE rather than
   failing, and only a caller that has run out of splits pays for the
   diagnostics below. *)
fun refutation_with final (work : work) config (assumptions, conclusion) =
  (if final then linarithReplay.refutation_noting
   else linarithReplay.supporting_refutation)
    (fn () => #limited work := true) (#level work) (#budget work)
    config assumptions conclusion

(* Only the search's own exhaustion may be answered by another attempt.
   A replay or extension error can carry the same public diagnostic. *)
datatype stop = NoMore | OperatorLimit
exception Exhausted of stop * exn

(* The diagnostics report the goal as preprocessing left it, so they stay
   on this side of the interface; the failure is reported under the
   caller's name because the public entries report their own.  This is
   split from core because the search below reaches the same dead end
   already knowing the answer is NONE, and re-entering core there would
   spend a second full refutation to be told so again. *)
fun exhausted (work : work) function hint (assumptions, conclusion) =
  (linarithData.trace_terms (#level work) 2 "preprocessed assumptions"
     assumptions;
   linarithData.trace_terms (#level work) 2 "preprocessed conclusion"
     [conclusion];
   failure function hint)

fun core_with work function hint config goal ctxt =
  case linarithSolve.finish (refutation_with true work config goal) of
      SOME tactic => tactic goal ctxt
    | NONE => raise exhausted work function hint goal

(* Everything the session owns -- the [arith] table here, and the
   registry and the [arith_split] table at the entry below -- is read
   where the tactic is applied, not where its value is built.  A script
   that binds a tactic at its head and proves an [arith] lemma further
   down would otherwise get a tactic that cannot see the lemma, while
   the same expression written out at the call site could.  What the
   caller owns, its own arguments, is still classified where the value
   is built: a malformed argument is the caller's mistake and is better
   reported at the tactic than at some later goal.  The per-application
   reads are cheap because the derived data is memoized (linarithData's
   memo and memo_with_splits): a key compare, not a rebuild. *)
fun simple_linarith_tac_with make_work function arguments =
  let
    val argument_facts = map (simple_argument function) arguments
  in
    fn goal => fn ctxt =>
      let val work = make_work (traceUtil.level_of linarithData.tracer ctxt)
      in
        normalization work;
        Tactical.THEN
         (insert_facts_with work
            (linarithData.arith_facts_of ctxt @ argument_facts),
          fn inner as (_, conclusion) =>
            core_with work function (unregistered_hint conclusion)
              linarithData.default_config inner) goal ctxt
      end
  end

fun SIMPLE_LINARITH_TAC arguments =
  simple_linarith_tac_with free_work
    "SIMPLE_LINARITH_TAC" arguments

fun SIMPLE_LINARITH_TAC_BUDGETED budget arguments =
  simple_linarith_tac_with (budget_work budget)
    "SIMPLE_LINARITH_TAC_BUDGETED" arguments

fun has_registered_subterm tm =
  Lib.can
    (find_term
       (fn sub =>
          Option.isSome (linarithData.instance_for (Term.type_of sub))))
    tm

(* The propositional skeleton of a term, classified once for the three
   traversals below. NEG/IMP flip polarity; FORALL/EXISTS bind. *)
datatype shape =
    NEG of term
  | EQUIV of term * term
  | CONJ of term * term
  | DISJ of term * term
  | IMP of term * term
  | FORALL of term * term
  | EXISTS of term * term
  | ATOM

fun shape_of formula =
  let val tm = strip_abbrev formula
  in
    case Lib.total boolSyntax.dest_neg tm of
        SOME body => NEG body
      | NONE =>
    case Lib.total boolSyntax.dest_conj tm of
        SOME sides => CONJ sides
      | NONE =>
    case Lib.total boolSyntax.dest_disj tm of
        SOME sides => DISJ sides
      | NONE =>
    case Lib.total boolSyntax.dest_imp_only tm of
        SOME sides => IMP sides
      | NONE =>
    case Lib.total boolSyntax.dest_forall tm of
        SOME parts => FORALL parts
      | NONE =>
    case Lib.total boolSyntax.dest_exists tm of
        SOME parts => EXISTS parts
      | NONE =>
    case Lib.total boolSyntax.dest_eq tm of
        SOME sides => EQUIV sides
      | NONE => ATOM
  end

fun shell_relevant tm =
  linarithDecomp.is_relevant tm orelse
  (case shape_of tm of
       NEG body => shell_relevant body
     | EQUIV (left, right) =>
         same_type (Term.type_of left) Type.bool orelse
         shell_relevant left orelse shell_relevant right
     | CONJ (left, right) =>
         shell_relevant left orelse shell_relevant right
     | DISJ (left, right) =>
         shell_relevant left orelse shell_relevant right
     | IMP (left, right) =>
         shell_relevant left orelse shell_relevant right
     | FORALL (_, body) => shell_relevant body
     | EXISTS (_, body) => shell_relevant body
     | ATOM => has_registered_subterm tm)

(* The assumptions the arithmetic could build a row from.  What this
   drops it drops for good, so an immediate propositional contradiction
   -- F itself, or a literal alongside its negation -- has to be taken
   before this runs rather than after: none of those has arithmetic
   content, so this filter removes exactly the assumptions that would
   have closed the goal.  That is what the opposite_tac step at the
   entry point below is for; the one inside nnf_flatten sees only what
   survived here. *)
fun filter_relevant (assumptions, conclusion) _ =
  let
    val filtered = List.filter shell_relevant assumptions
    fun validate [theorem] = theorem
      | validate _ =
          raise ERR "filter_relevant" "invalid validation theorem list"
  in
    ([(filtered, conclusion)], validate)
  end

(* The propositional half of the normalization is normalForms.NNF_CONV.
   What remains here is carrier-specific (truncated subtraction, say) and
   arrives from the registry rather than being named.

   The rule is built over Rewrite.bool_rewrites rather than over
   Rewrite.implicit_rewrites, which Rewrite.REWRITE_RULE would read.
   Beyond the registry's rules the pass wants only the fixed
   propositional tidy-up their output asks for.  The implicit set
   changes as theories load, so reading it would make the outcome
   depend on load order, and the memo below would freeze whichever
   state the first call saw.

   With that, the rule is a pure function of the instance registry, so
   its rewrite net is built once per registry state rather than once
   per tactic call. *)
fun carrier_nnf_rewrites () =
  List.concat (map #nnf_rules (linarithData.all_instances ()))

val carrier_nnf_rule =
  memoUtil.per_thread_function (fn () =>
    linarithData.memo
      (fn () =>
        Rewrite.GEN_REWRITE_RULE Conv.TOP_DEPTH_CONV Rewrite.bool_rewrites
          (carrier_nnf_rewrites ())))

fun opposite_tac (assumptions, conclusion) ctxt =
  let
    fun proof (negative, positive) = MP (ASSUME negative) (ASSUME positive)
    fun indexed_proof remaining =
      let
        fun pair negative =
          Option.map (fn positive => (negative, positive))
            (Lib.total boolSyntax.dest_neg negative)
        val pairs = List.mapPartial pair remaining
      in
        if null pairs then NONE
        else
          let
            val bodies =
              List.foldl (fn ((_, body), set) => Termtab.insert_set body set)
                Termtab.empty pairs
            (* A complement can itself be a negative assumption. *)
            fun collect (tm, matches) =
              if Termtab.defined bodies tm then Termtab.insert_set tm matches
              else matches
            val matches = List.foldl collect Termtab.empty assumptions
          in
            Option.map proof
              (List.find (fn (_, body) => Termtab.defined matches body) pairs)
          end
      end
    (* A short run of direct scans avoids setup for immediate hits and
       for contexts with only a few negative assumptions. *)
    fun contradiction _ [] = NONE
      | contradiction scans_left (assumption :: rest) =
          (case Lib.total boolSyntax.dest_neg assumption of
               SOME positive =>
                 if boolSyntax.tmem positive assumptions then
                   SOME (proof (assumption, positive))
                 else if scans_left = 1 then indexed_proof rest
                 else contradiction (scans_left - 1) rest
             | NONE => contradiction scans_left rest)
  in
    if boolSyntax.tmem boolSyntax.F assumptions then
      Tactic.ACCEPT_TAC (ASSUME boolSyntax.F) (assumptions, conclusion) ctxt
    else
      case contradiction 16 assumptions of
          SOME theorem =>
            Tactic.CONTR_TAC theorem (assumptions, conclusion) ctxt
        | NONE => raise ERR "opposite_tac" "no immediate contradiction"
  end

(* Tactic.STRIP_ASSUME_TAC without the disjunction case.  Conjunctions
   and existentials decompose an assumption without branching, so they
   are eliminated as soon as they appear.  Disjunctions branch, and are
   left standing for split_on_demand_with to eliminate one at a time: a
   goal the arithmetic closes never pays for the case splits it did not
   need. *)
fun strip_literals shared original =
  let
    (* POP_ASSUM_LIST has hidden the assumptions still to come from
       CHOOSE_THEN. A witness must be fresh for those too: the proof
       under it can use any of them before CHOOSE discharges it. *)
    val names = Portable.HOLSusp.delay (fn () =>
      HOLset.foldl (fn (v, set) => HOLset.add (set, #1 (Term.dest_var v)))
        (HOLset.empty String.compare) (Term.FVL original Term.empty_varset))
    fun choose continuation th =
      let
        val (hyps, conclusion) = Thm.dest_thm th
        val (v, body) = boolSyntax.dest_exists conclusion
      in
        fn goal as (asl, w) => fn ctxt =>
          let
            val avoid = Term.free_varsl (conclusion :: w :: hyps @ asl)
            fun taken s = HOLset.member (Portable.HOLSusp.force names, s)
                          orelse Parse.get_is_constname ctxt s
            val fresh = Term.gen_variant taken "strip_literals" avoid v
          in
            if not shared then
              Thm_cont.X_CHOOSE_THEN fresh continuation th goal ctxt
            else
              (* CHOOSE would import the arm even when its witness premise
                 went unused. Keep a common proof available to expand. *)
              let
                val premise = Term.subst [{redex = v, residue = fresh}] body
                (* As in X_CHOOSE_THEN, retain the enclosing hypotheses
                   for freshness checks when opening nested witnesses. *)
                val witness = Thm.MP
                  (Thm.DISCH conclusion (Thm.ASSUME premise)) th
                val (goals, validate) = continuation witness goal ctxt
                fun justify proof =
                  if HOLset.member (Thm.hypset proof, premise)
                  then Thm.CHOOSE (fresh, th) proof
                  else proof
              in
                (goals, justify o validate)
              end
          end
      end
    (* PROVE_HYP adds the hypotheses of a theorem no use was made of.
       A proof that does without the theorem is left as it is, so that
       its hypotheses still tell the search what it rests on. *)
    fun assume theorem goal ctxt =
      let
        val (goals, validation) =
          Tactic.CHECK_ASSUME_TAC theorem goal ctxt
        fun justify [proof] =
              if HOLset.member (Thm.hypset proof, Thm.concl theorem)
              then validation [proof]
              else proof
          | justify proofs = validation proofs
      in
        (goals, justify)
      end
  in
    Thm_cont.REPEAT_TCL
      (Thm_cont.FIRST_TCL [Thm_cont.CONJUNCTS_THEN, choose])
      assume
  end

(* NNF_CONV does not see the carrier rules and it does not see their
   output, so the order is fixed: NNF first, then the carrier pass,
   because SUB_EQ_0 and its kin produce relations already in NNF.  The
   carrier rule is a parameter because building it reads the registry
   and builds a rewrite net; the search runs this at every node of a
   tree over one fixed registry. *)
fun nnf_flatten carrier_rule shared (goal as (asl, _)) ctxt =
  let
    val nnf_rule = carrier_rule o Conv.CONV_RULE normalForms.NNF_CONV
    val strip = strip_literals shared asl
  in
    Tactical.THEN
      (Tactical.POP_ASSUM_LIST
         (fn theorems =>
           Tactical.MAP_EVERY (strip o nnf_rule) theorems),
       Tactical.TRY opposite_tac) goal ctxt
  end

fun limit_exceeded reason (work : work) function limit =
  let
    val message =
      "linarith_split_limit exceeded (current value is " ^
      Int.toString limit ^ ")"
    val _ = traceUtil.trace (#level work) 1 (fn () => message)
    val _ = #limited work := true
  in
    raise Exhausted (reason, ERR function message)
  end

(* One theorem per conclusion, compared by Term.compare (that is, up
   to aconv), in order of first occurrence -- an order
   compute_splitter below depends on. *)
fun distinct_thms_with work theorems =
  listUtil.distinct_by
    (fn pair => (candidate work; Term.compare pair))
    Thm.concl theorems

(* Deduplicating reports nothing, so no level is asked for. *)
fun distinct_thms theorems =
  distinct_thms_with (free_work traceUtil.silent) theorems

fun compute_splitter extra splits =
  let
    val seeds =
      List.concat (map #pre_split (linarithData.all_instances ()))
    val source = distinct_thms (splits @ extra @ seeds)
    val rules = List.concat (map splitLib.split_forms source)
    (* split_forms has already validated the P-form here. *)
    fun redex theorem =
      let
        val (_, body) = boolSyntax.strip_forall (Thm.concl theorem)
        val (left, _) = boolSyntax.dest_eq body
        val pattern = Term.rand left
      in
        (#1 (strip_comb pattern), pattern)
      end
    val patterns = map redex source
    val keys = listUtil.distinct_by Term.compare I (map #1 patterns)
    fun has_direct work atom =
      if null patterns then false
      else
        let val (head, _) = strip_comb atom
        in
          candidate work;
          Term.is_const head andalso
          List.exists
            (fn (key, pattern) =>
              (candidate work;
               Term.same_const key head andalso
               Lib.can (Term.match_term pattern) atom)) patterns
        end
    (* The outermost, then leftmost, splittable application of tm: the
       one splitLib takes first.  Those below an abstraction are left to
       splitLib, which checks that they do not depend on its variable. *)
    fun redex_of work tm =
      let
        fun level [] = NONE
          | level terms =
              case List.find (has_direct work) terms of
                  NONE => level (List.concat (map (#2 o strip_comb) terms))
                | found => found
      in
        if null patterns then NONE else level [tm]
      end
    fun mentions_split work tm =
      if null keys then false
      else
        (candidate work;
         if Term.is_const tm then
           List.exists (fn key => Term.same_const key tm) keys
         else if Term.is_comb tm then
           mentions_split work (Term.rator tm) orelse
           mentions_split work (Term.rand tm)
         else if Term.is_abs tm then
           mentions_split work (Term.body tm)
         else false)
  in
    {tac = splitLib.SPLIT_RULE_TAC rules, redex_of = redex_of,
     bounds = source,
     has_direct = has_direct, mentions_split = mentions_split}
  end

(* Split the operator split_tac would split, in every assumption it
   occurs in, as split_once_items of Isabelle's Tools/lin_arith.ML does.
   Were only the first of them rewritten, the operator would stand in
   the others and be split there again in every case, although the case
   has already decided it. Return the assumptions containing the redex
   when known.

   Several assumptions A1, ..., An are split as the one assumption
   (\x. A1 x /\ ... /\ An x) redex.  Outside the abstraction it has no
   applications but the redex and those inside it, so split_tac takes
   this redex. *)
fun split_everywhere_with work (split_tac : tactic) redex_of possible
                          (goal as (assumptions, conclusion)) ctxt =
  let
    fun occurrences redex =
      let
        val hole = Term.genvar (Term.type_of redex)
        fun abstract tm =
          (candidate work; (tm, Term.subst [redex |-> hole] tm))
        val (affected, others) =
          List.partition (not o Lib.uncurry Term.aconv)
            (map abstract assumptions)
      in
        (Term.mk_abs (hole, boolSyntax.list_mk_conj (map #2 affected)),
         map #1 affected, map #1 others)
      end
  in
    case Option.map (fn redex => (redex, occurrences redex))
           (Lib.get_first (redex_of work) possible) of
        SOME (redex, (abstraction, affected as _ :: _ :: _, others)) =>
          let
            val gathered = Term.mk_comb (abstraction, redex)
            val (goals, validation) =
              split_tac (gathered :: others, conclusion) ctxt
            fun justify theorems =
              PROVE_HYP
                (EQ_MP (SYM (Thm.BETA_CONV gathered))
                   (LIST_CONJ (map Thm.ASSUME affected)))
                (validation theorems)
          in
            (affected, (goals, justify))
          end
      | SOME (_, (_, affected, _)) => (affected, split_tac goal ctxt)
      | NONE => ([], split_tac goal ctxt)
  end

(* Without caller-supplied rules the rules are a pure function of the
   instance registry and the [arith_split] table, and so is the tactic
   splitLib derives from them -- which analyses every rule and inserts
   it into a net by a quadratic key walk, so it is the more expensive
   half.  This is the case every entry point takes unless the caller
   passed split arguments, so the tactic is built once per state of the
   two rather than once per call.

   The caller's rules cannot be appended to a cached list: source
   deduplicates in arith_split-then-extra-then-seeds order, so an extra
   that repeats a seed takes the seed's place rather than following it,
   and appending would both reorder the net splitLib builds and keep
   the wrong one of the two theorems.  So a caller that passed splits
   gets a memo of its own instead of the shared one: the rules are a
   pure function of the same two sources once that caller's own
   arguments are fixed, which they are as soon as the tactic value is
   built, and it is the tactic value the memo cell belongs to.  Without
   it a tactic applied to twenty subgoals derives and analyses the
   whole rule set twenty times, since the derivation has to happen
   where the tactic is applied rather than where it is built. *)
val cached_splitter =
  memoUtil.per_thread_function (fn () =>
    linarithData.memo_with_splits (compute_splitter []))

fun splitter [] = cached_splitter
  | splitter extra = linarithData.memo_with_splits (compute_splitter extra)

fun decomp_atoms tm =
  case linarithDecomp.decomp tm of
      NONE => []
    | SOME (linarithSolve.Decomp {lhs, rhs, ...}) =>
        map #1 (lhs @ rhs)

(* splitLib deliberately chooses the first applicable assumption.  Put
   assumptions connected to the current arithmetic context first: an
   operator whose ordinary atoms already occur elsewhere is more likely
   to expose a contradiction before independent operators are split.  Ties
   retain the incoming order, and only the assumption order changes. *)
fun connected_split_entries assumptions =
  let
    fun atoms assumption =
      listUtil.distinct_by Term.compare I (decomp_atoms assumption)
    val entries = map (fn assumption => (assumption, atoms assumption))
      assumptions
    fun occurrence_count counts atom =
      Option.getOpt (Termtab.lookup counts atom, 0)
    fun count_atom (atom, counts) =
      Termtab.map_default (atom, 0) (fn n => n + 1) counts
    val counts =
      List.foldl (fn ((_, atoms), counts) => List.foldl count_atom counts atoms)
        Termtab.empty entries
    fun score (_, entry_atoms) =
      List.foldl
        (fn (atom, total) =>
           occurrence_count counts atom - 1 + total)
        0 entry_atoms
    val scored =
      map (fn (i, entry) => (score entry, i, entry))
        (Lib.enumerate 0 entries)
    fun compare ((s1, i1, _), (s2, i2, _)) =
      case Int.compare (s2, s1) of EQUAL => Int.compare (i1, i2) | ord => ord
    val ordered = Listsort.sort compare scored
  in
    map #3 ordered
  end

(* A conditional is opaque to the decomposition: until the condition is
   decided neither branch is the term's value, so the atom carries no
   arithmetic and a bound both branches satisfy is out of reach.  The
   condition can be split -- the operator-splitting rules below take a
   COND rule like any other -- but a split duplicates the whole formula
   and turns the rule's two implications into disjunctions to split
   again, so a term with eight of them is a search rather than a
   calculation.  Where both branches are literals the atom lies between
   them whatever the condition is, which is the linear fact the search
   wanted and costs no split at all.  A branch that is not a literal
   raises out of the instance's dest_lit and the atom is declined, as
   an atom_facts declines the terms it does not recognize.  The
   operator constant is read off the kit as replay reads it, the record
   carrying destructors only.

   Isabelle does not have this: Tools/lin_arith.ML splits the operators
   its is_split_thm lists, and a conditional is not among them. *)
fun leq_operator (instance : linarithData.linarith_instance) =
  let
    fun operator_of theorem =
      Lib.total
        (fn () =>
          #1 (linarithDecomp.binary_parts
                (find_term (Lib.can (#dest_leq (#dest instance)))
                   (Thm.concl theorem))))
        ()
  in
    Lib.get_first operator_of (#add_mono (#kit instance))
  end

fun literal_bounds_with work (instance : linarithData.linarith_instance)
    operator tm (left, right) =
  let
    fun leq (l, r) = Term.list_mk_comb (operator, [l, r])
    val dest = #dest instance
    val (lower, upper) =
      if Arbrat.<= (#dest_lit dest left, #dest_lit dest right) then
        (left, right)
      else
        (right, left)
    fun ground relation (goal as (_, target)) ctxt =
      (* ACCEPT_TAC requires this match. Check it before normalization,
         while keeping the original attempts for alpha-equivalent terms. *)
      if Term.aconv relation target then
        Tactic.ACCEPT_TAC
          (EQT_ELIM (Conv.QCONV (#norm_conv instance) relation)) goal ctxt
      else raise ERR "literal_bounds" "different case goal"
    val branches =
      [leq (lower, left), leq (lower, right),
       leq (left, upper), leq (right, upper)]
    fun bound relation =
      (normalization work;
       prove
        (relation,
         Tactical.THEN
           (Tactic.COND_CASES_TAC, Tactical.FIRST (map ground branches))))
  in
    List.mapPartial (Lib.total bound) [leq (lower, tm), leq (tm, upper)]
  end

fun conditional_bounds_with work tm =
  case Lib.total boolSyntax.dest_cond tm of
      NONE => []
    | SOME (_, left, right) =>
        (case linarithData.instance_for (Term.type_of tm) of
             NONE => []
           | SOME instance =>
               case leq_operator instance of
                   NONE => []
                 | SOME operator =>
                     (literal_bounds_with work instance operator tm
                        (left, right)
                      handle HOL_ERR _ => []))

(* Every instance sees every atom: an instance's atom_facts declines the
   atoms outside its own carrier, and the ones it accepts need not live
   in that carrier either (int accepts Num i : num).  The conditional
   bounds are the instance registry's rather than any one instance's:
   the carrier is the conditional's own type, so every registered
   carrier has them without declaring anything. *)
fun facts_for_with work tm =
  conditional_bounds_with work tm @
  List.concat
    (map
      (fn i =>
        (normalization work; #atom_facts i tm))
      (linarithData.all_instances ()))

(* One round of augmentation: the atom facts of those atoms of terms
   that processed has not already been asked about, less the ones known
   already records.  Both tests are needed -- the atom set stops an
   atom being asked twice, and the conclusion set stops two different
   atoms contributing the same fact. *)
fun augmentation_round_with work processed known terms =
  let
    val candidates =
      List.concat
        (map (fn tm => (normalization work; decomp_atoms tm)) terms)
    fun inspect (atom, entry as (seen, facts)) =
      if (candidate work; Termtab.defined seen atom) then entry
      else
        (Termtab.insert_set atom seen,
         facts_for_with work atom @ facts)
    val (seen, facts) = foldl inspect (processed, []) candidates
    val (known', fresh) =
      case #budget (work : work) of
          SOME _ =>
            let
              val unique = distinct_thms_with work facts
              fun stale theorem =
                (candidate work; Termtab.defined known (Thm.concl theorem))
            in
              (known, List.filter (not o stale) unique)
            end
        | NONE =>
            let
              (* The branch and the round use the same conclusion key.
                 Keep the first fresh theorem and carry its key forward. *)
              fun keep (theorem, entry as (seen, kept)) =
                let val conclusion = Thm.concl theorem
                in
                  if Termtab.defined seen conclusion then entry
                  else (Termtab.insert_set conclusion seen, theorem :: kept)
                end
              val (known', kept) = List.foldl keep (known, []) facts
            in
              (known', List.rev kept)
            end
  in
    (seen, known', fresh)
  end

(* Augmentation runs to a fixpoint, because a contributed fact's own
   atoms are candidates in their turn, and it is bounded by limit
   rounds.  It answers the facts to assume together with the atom set
   to carry on with, rather than assuming them itself, because that set
   travels down the branch of the search: see split_on_demand_with.
   What is already on the branch travels across the rounds as a set
   too, each round only adding to it. *)
fun augmentation_with work function limit processed assumptions =
  let
    fun remember terms known =
      List.foldl
        (fn (tm, seen) =>
          (candidate work; Termtab.insert_set tm seen)) known terms
    fun loop known processed added rounds terms =
      let
        val (processed', known', facts) =
          augmentation_round_with work processed known terms
      in
        if null facts then (processed', List.rev added)
        else if rounds >= limit then limit_exceeded NoMore work function limit
        else
          let
            val conclusions = List.map Thm.concl facts
            val known'' =
              case #budget (work : work) of
                  NONE => known'
                | SOME _ => remember conclusions known'
          in
            loop known'' processed'
              (List.revAppend (facts, added)) (rounds + 1) conclusions
          end
      end
  in
    loop (remember assumptions Termtab.empty) processed [] 0 assumptions
  end

datatype arm = ClosedArm | LiveArm | DeferredRow of linarithSolve.decomp

fun exclusion (linarithSolve.Decomp {rel, ...}) =
  rel = linarithSolve.REL_NEQ

(* Whether a disjunct can be added to the literals already assumed
   without the arithmetic refuting the result.  A disjunct that cannot
   is a case the split would close immediately, so counting them
   measures how much of a disjunction is still live.  The literals are
   taken already decomposed, since every disjunct of every disjunction
   is scored against the same ones. *)
fun consistent_with (work : work) config decomposed disjunct =
  let
    val _ = normalization work
    val row = linarithDecomp.decomp disjunct
    val facts = (disjunct, row) :: decomposed
  in
    (* Scoring needs only immediate contradictions. Do not force a
       deferred split for every disjunct before choosing an operator. *)
    case linarithSolve.prove_decomposed_omitting (#level work) (#budget work)
           config linarithDecomp.vacuous linarithDecomp.decomp
           linarithDecomp.is_nonnegative facts boolSyntax.F of
        linarithSolve.Immediate (_, SOME _) => ClosedArm
      | linarithSolve.Deferred _ =>
          (case row of
               SOME d => if exclusion d then LiveArm else DeferredRow d
             | NONE => LiveArm)
      | _ => LiveArm
  end

(* A final proof can use either of two sufficient sets of assumptions.
   Not so a proof that may answer another question from the cache or
   settle both arms of a split: changing its support can lose that use.
   Standalone also allows a predicate transfer on exhaustion.
   Shared records the premises common to both arms while trying the
   first arm of a final disjunction. Deciding gives the other polarity
   priority over extra attempts after reaching the operator limit. *)
datatype purpose = Standalone | Final | Deciding of unit -> bool
                 | Supporting | Shared of term list

datatype transfer = Disabled | Available | Finishing of goal

fun final_call Standalone = true
  | final_call Final = true
  | final_call (Deciding _) = true
  | final_call _ = false

(* From [x <> y] and [x <= y] the interval from x to y is strict.
   A disjunct [a <= b] across it, with [y <= a] and [b <= x], gives
   a small refutation. Take bounds as stated, allowing identical ends.
   No elimination or path search is needed to choose the premises. *)
fun interval_bounds work facts =
  let
    open linarithSolve
    fun directions (tm, Decomp {rel, negated, ...}) =
      let
        val body = if negated then boolSyntax.dest_neg tm else tm
        val (_, a, b) = linarithDecomp.binary_parts body
      in
        if rel = REL_EQ then [(a, b), (b, a)]
        else if negated then [(b, a)] else [(a, b)]
      end
    fun collect ((tm, row), (bounds, excluded)) =
      let
        fun add ((a, b), table) =
          Termtab.map_default (a, Termtab.empty)
            (Termtab.update (b, [tm])) table
      in
        candidate work;
        case row of
            NONE => (bounds, excluded)
          | SOME d =>
              if not (exclusion d) then
                (List.foldl add bounds (directions (tm, d)), excluded)
              else if linarithDecomp.vacuous d then (bounds, excluded)
              else (bounds, tm :: excluded)
      end
    val (bounds, excluded) = List.foldl collect (Termtab.empty, []) facts
    fun bound a b =
      if Term.aconv a b then SOME []
      else Option.mapPartial (fn table => Termtab.lookup table b)
             (Termtab.lookup bounds a)
  in (bound, excluded, directions) end

fun across_interval work facts =
  let val (bound, excluded, directions) = interval_bounds work facts
  in
    case excluded of
        [neq] =>
          let
            val (x, y) = boolSyntax.dest_eq (boolSyntax.dest_neg neq)
            fun across low high (a, b) =
              case (bound low high, bound high a, bound b low) of
                  (SOME middle, SOME left, SOME right) =>
                    SOME (neq :: middle @ left @ right)
                | _ => NONE
            fun support ends =
              (candidate work;
               case across x y ends of
                   NONE => across y x ends
                 | result => result)
          in
            fn arm as (tm, _) =>
              Option.map (fn facts => tm :: facts)
                (Lib.get_first support (directions arm))
          end
      | _ => K NONE
  end

fun order_row work tm =
  (normalization work;
   case linarithDecomp.decomp tm of
       SOME (linarithSolve.Decomp {negated = false, rel, ...}) =>
         if rel = linarithSolve.REL_LE orelse rel = linarithSolve.REL_LT then
           SOME (rel, linarithDecomp.binary_parts tm)
         else NONE
     | _ => NONE)

local
    (* The contradiction uses only the order of the endpoints. Keep
       literals as constants to avoid new columns. Replay the rest on
       variables so normalization need not distribute products or expand
       any other opaque expression. *)
    fun prove_order signed work config ctxt premises =
      let
        val variables = ref Termtab.empty
        fun is_literal tm =
          case linarithData.instance_for (Term.type_of tm) of
              SOME instance => Lib.can (#dest_lit (#dest instance)) tm
            | NONE => false
        fun name tm =
          if is_literal tm then tm
          else
            case Termtab.lookup (!variables) tm of
                SOME v => v
              | NONE =>
                  let val v = Term.genvar (Term.type_of tm)
                  in variables := Termtab.update (tm, v) (!variables); v end
        (* For a sign split also keep a single arithmetic negation.
           Its argument must share a name with the guard's endpoint. *)
        fun endpoint tm =
          if not signed orelse not (Term.is_comb tm) orelse
             not (Term.is_const (Term.rator tm)) then name tm
          else
            case Option.mapPartial (#dest_neg o #dest)
                   (linarithData.instance_for (Term.type_of tm)) of
                SOME dest =>
                  if Lib.can dest tm then
                    Term.mk_comb (Term.rator tm, name (Term.rand tm))
                  else name tm
              | NONE => name tm
        fun literal tm =
          let
            val _ = normalization work
            val neg = boolSyntax.is_neg tm
            val body = if neg then boolSyntax.dest_neg tm else tm
            val (rel, a, b) = linarithDecomp.binary_parts body
            val atom = Term.list_mk_comb (rel, [endpoint a, endpoint b])
          in if neg then boolSyntax.mk_neg atom else atom end
        val _ = application work
        val goal = (map literal premises, boolSyntax.F)
        fun restore tac =
          let
            val (_, validation) = tac goal ctxt
            val th = validation []
            val subst = Termtab.fold (fn (tm, v) => fn acc =>
              (v |-> tm) :: acc) (!variables) []
          in normalization work; Thm.INST subst th end
      in
        Option.map restore
          (linarithSolve.finish (refutation_with false work config goal))
      end

    fun join_guards work read left right contradiction =
      let
        fun exclude (imp, guard, th) =
          let val _ = normalization work
              val fact = MP (read imp) (Thm.ASSUME guard)
          in Thm.NOT_INTRO (Thm.DISCH guard (PROVE_HYP fact th)) end
      in PROVE_HYP (exclude left) (PROVE_HYP (exclude right) contradiction)
      end
in
(* A conditional split can select P x under ~(x < y) even though we
   were given x <= y and ~P y. The arithmetic alone is consistent;
   the two predicate literals exclude exactly the remaining tie.
   Use just the two opposing bounds and that exclusion. *)
fun predicate_tie work config ctxt assumptions =
  let
    fun denied (tm, table) =
      (candidate work;
       if not (boolSyntax.is_neg tm) then table
       else let val body = boolSyntax.dest_neg tm
            in
              if Term.is_comb body andalso
                 not (Term.is_comb (Term.rator body)) then
                Termtab.map_default (Term.rand body, [])
                  (fn ps => (Term.rator body,tm)::ps) table
              else table
            end)
    val negative = List.foldl denied Termtab.empty assumptions
    fun apply f x = (normalization work; f x)
    fun exclude (p,neg) x y =
      let
        val pos = Term.mk_comb (p,x)
        val eq = boolSyntax.mk_eq (x,y)
        val step = apply (Thm.AP_TERM p) (apply Thm.ASSUME eq)
        val th = apply (Thm.EQ_MP step) (apply Thm.ASSUME pos)
        val contra = apply (Thm.MP (apply Thm.ASSUME neg)) th
      in apply Thm.NOT_INTRO (apply (Thm.DISCH eq) contra) end
    fun refute known neq bounds =
      case prove_order false work config ctxt (Thm.concl neq :: bounds) of
          NONE => NONE
        | SOME proof =>
            let
              val th =
                if HOLset.member (Thm.hypset proof, Thm.concl neq)
                then apply (PROVE_HYP neq) proof else proof
              fun local_hyp tm = (candidate work; Termtab.defined known tm)
            in if List.all local_hyp (Thm.hyp th) then SOME th else NONE end
    fun find () =
      let
        fun add (tm, set) = (candidate work; Termtab.insert_set tm set)
        val known = List.foldl add Termtab.empty assumptions
        fun row tm =
          (candidate work; normalization work; (tm,linarithDecomp.decomp tm))
        val facts = map row assumptions
        val (bound,_,directions) = interval_bounds work facts
        fun attempt (x,y) =
          let
            fun matches (p,_) =
              (candidate work; Termtab.defined known (Term.mk_comb (p,x)))
          in
            candidate work;
            case Termtab.lookup negative y of
                NONE => NONE
              | SOME ps =>
                  (case (bound x y,bound y x) of
                       (SOME [a],SOME [b]) =>
                         if Term.type_of x <> Term.type_of y then NONE
                         else (case List.find matches ps of
                                   NONE => NONE
                                 | SOME pair =>
                                     refute known (exclude pair x y) [a,b])
                     | _ => NONE)
          end
        fun test (tm,d) =
          (candidate work;
           case d of
               NONE => NONE
             | SOME r => if exclusion r then NONE
                         else Lib.get_first attempt (directions (tm,r)))
      in Lib.get_first test facts end
  in if Termtab.is_empty negative then NONE else find () end

(* Prefer a tied pair of comparisons if both already force an
   excluded equality. Require both proofs before changing course. *)
fun prove_tie work config ctxt facts pairs =
  let
    val prove = prove_order false work config ctxt
    fun attempt support [] = NONE
      | attempt support ((choice, a, b) :: tail) =
          case (support b, support a) of
              (SOME ys, SOME xs) =>
                (case (prove ys, prove xs) of
                     (SOME y, SOME x) =>
                       (normalization work;
                        SOME (Thm.DISJ_CASES (Thm.ASSUME choice) x y))
                   | _ => attempt support tail)
            | _ => attempt support tail
  in
    attempt (across_interval work facts) pairs
  end

(* After an operator split, two guarded comparisons may each close a
   triangle in the common context. For example, a <= b and b < c
   contradict ~(a < c). Require both paths and complementary guards
   before replaying anything. No elimination over the context, and no
   choice of another operator on failure. *)
fun prove_guarded work config ctxt common source (cases, validate) =
  let
    open linarithSolve
    val order = order_row work
    fun guarded tm =
      case (candidate work; Lib.total boolSyntax.dest_imp_only tm) of
          SOME (guard, row) =>
            (case (order guard, order row) of
                 (SOME (rel, (_, x, y)), SOME (_, (_, a, b))) =>
                   SOME ((rel, x, y), (tm, guard, row, a, b))
               | _ => NONE)
        | NONE => NONE
    fun triangles live (left, g, p, a, b) (right, h, q, d, e) =
      let
        fun add (tm, seen) = (candidate work; Termtab.insert_set tm seen)
        val known = List.foldl add Termtab.empty common
        fun support neg =
          case (candidate work; Lib.total boolSyntax.dest_neg neg) of
              NONE => NONE
            | SOME atom =>
                if boolSyntax.is_eq atom then NONE
                else case order atom of
                    NONE => NONE
                  | SOME (_, (rel, x, y)) =>
                      let
                        fun bridge u v =
                          let val tm = Term.list_mk_comb (rel, [u, v])
                          in candidate work;
                             if Termtab.defined known tm then SOME tm
                             else NONE end
                        fun path (s, t) =
                          if Term.aconv x s then bridge t y
                          else if Term.aconv y t then bridge x s
                          else NONE
                      in
                        case (path (a, b), path (d, e)) of
                            (SOME l, SOME r) => SOME (neg, l, r)
                          | _ => NONE
                      end
        (* A split may have removed a premise, or used a local one.
           Check the support on both sides of its validation. *)
        fun restore th =
          if not (List.all (fn h => boolSyntax.tmem h live) (Thm.hyp th))
          then NONE
          else
            let val _ = normalization work
                val proof = validate [th]
            in
              if List.all (Termtab.defined known) (Thm.hyp proof)
              then SOME proof else NONE
            end
        val prove = prove_order false work config ctxt
      in
        case Lib.get_first support common of
            NONE => NONE
          | SOME (neg, l, r) =>
              (case (prove [p, l, neg], prove [q, r, neg],
                     prove [boolSyntax.mk_neg g, boolSyntax.mk_neg h]) of
                   (SOME x, SOME y, SOME contradiction) =>
                     restore (join_guards work Thm.ASSUME (left, g, x)
                                (right, h, y) contradiction)
                 | _ => NONE)
      end
  in
    case cases of
        [(live as l :: r :: _, conclusion)] =>
          (* The redex scan predicts which premise will be rewritten.
             A split rule may apply only to conclusions, in which case
             the tactic can actually split a different, local premise. *)
          if List.exists (fn tm => (candidate work; Term.aconv source tm)) live
          then NONE
          else
            (case (guarded l, guarded r) of
                 (SOME ((s, x, y), p), SOME ((t, u, v), q)) =>
                   if s <> t andalso Term.aconv x v andalso Term.aconv y u
                      andalso Term.aconv conclusion boolSyntax.F
                   then triangles live p q else NONE
               | _ => NONE)
      | _ => NONE
  end

(* Use just the two guarded instances of the predicate. A
   general assumption split could already have branched on
   other conjuncts; even a general split conversion would beta
   normalize arbitrary redexes introduced by the rule. *)
fun split_bound work bounds source miss =
  let
    val _ = application work
    val (rel, argument, y) = linarithDecomp.binary_parts source
    val hole = Term.variant (Term.free_vars source)
                 (Term.genvar (Term.type_of argument))
    val body = Term.list_mk_comb (rel, [hole, y])
    val predicate = Term.mk_abs (hole, body)
    val applied = Term.mk_comb (predicate, argument)
    fun instance rule =
      (candidate work; normalization work;
       Lib.total (Drule.PART_MATCH boolSyntax.lhs rule) applied)
    val equation =
      case Lib.get_first instance bounds of
          SOME eq => eq
        | NONE => raise miss
    val (l, r) =
      case Lib.total boolSyntax.dest_conj
             (boolSyntax.rhs (Thm.concl equation)) of
          SOME pair => pair
        | NONE => raise miss
    fun guard t =
      (candidate work;
       boolSyntax.is_imp_only t andalso Term.is_comb (Term.rand t)
       andalso Term.aconv predicate (Term.rator (Term.rand t)))
    val _ = if guard l andalso guard r then () else raise miss
    val _ = normalization work
    val consequences = EQ_MP equation
      (EQ_MP (SYM (Thm.BETA_CONV applied)) (Thm.ASSUME source))
    val step = Conv.CONV_RULE (Conv.RAND_CONV Thm.BETA_CONV)
    val left = step (Thm.CONJUNCT1 consequences)
    val right = step (Thm.CONJUNCT2 consequences)
  in (left, right) end

(* Two guarded bounds together contradict a single negated comparison.
   Replay only their signed order, not the arithmetic expressions that
   the original search had no need to expand. *)
fun prove_bound work config ctxt bounds miss neg source =
  let
    val (left, right) = split_bound work bounds source miss
    val (g, p) = boolSyntax.dest_imp_only (Thm.concl left)
    val (h, q) = boolSyntax.dest_imp_only (Thm.concl right)
    fun prove rows =
      case prove_order true work config ctxt rows of
          SOME th => th
        | NONE => raise miss
  in
    case (order_row work g, order_row work h) of
        (SOME (s, (_, x, y)), SOME (t, (_, u, v))) =>
          if s <> t andalso Term.aconv x v andalso Term.aconv y u then
            join_guards work Lib.I (left, g, prove [g, p, neg])
              (right, h, prove [h, q, neg])
              (prove [boolSyntax.mk_neg g, boolSyntax.mk_neg h])
          else raise miss
      | _ => raise miss
  end
end

(* Eliminate the disjunction with the fewest arithmetically consistent
   cases.  Connectedness cannot distinguish whole disjunctions because
   they have no decomposed atoms; scoring their cases is arithmetic unit
   propagation and avoids enumerating unrelated total-order choices. *)
fun disj_elim_tac_with caller pending transfer work config ctxt
                       (assumptions, conclusion) =
  let
    val (disjunctions, literals) =
      List.partition
        (fn tm => (candidate work; boolSyntax.is_disj tm))
        assumptions
    (* Keep all score probes in budgeted runs and in the solver trace. *)
    val full_scan =
      Option.isSome (#budget work) orelse traceUtil.enabled (#level work) 2
    fun select first rest =
      let
        val decomposed =
          List.map
            (fn tm => (normalization work; (tm, linarithDecomp.decomp tm)))
            literals
        val consistent = consistent_with work config decomposed
        (* An arm can introduce more exclusions, making a deferred
           comparison too expensive to settle later. Save the rows
           already scored, without looking inside a propositional case
           that the proof may never need. *)
        fun score stop disjunction =
          let
            val _ = candidate work
            val arms = boolSyntax.strip_disj disjunction
            (* A deferred split with a disjunction still pending has
               more than one live exclusion. It cannot give the single
               strict interval needed for a tie. *)
            val collect = final_call caller andalso not pending andalso
                          (case arms of [_, _] => true | _ => false)
            fun count [] live rows = (live, rows)
              | count (tm :: rest) live rows =
                  if stop live then (live, [])
                  else case consistent tm of
                      ClosedArm => count rest live rows
                    | LiveArm => count rest (live + 1) rows
                    | DeferredRow d =>
                        count rest (live + 1)
                          (if collect then (tm, d) :: rows else rows)
          in
            count arms 0 []
          end
        fun cheaper (disjunction, result as ((fewest, rows), best, pairs)) =
          if not full_scan andalso fewest = 0 then result
          else
            let
              val scored as (live, deferred) =
                score (fn n => not full_scan andalso n >= fewest) disjunction
            in
              if live < fewest then (scored, disjunction, [])
              else
                (* Break a tie between one deferred comparison and two.
                   A winning pair already has its turn. *)
                case (fewest, rows, deferred) of
                    (2, [_], [b, a]) =>
                      ((fewest, rows), best, (disjunction, a, b) :: pairs)
                  | _ => result
            end
        val ((_, rows), best, pairs) =
          List.foldl cheaper (score (K false) first, first, []) rest
        (* An explicitly excluded equality closes by opposite_tac
           without any arithmetic. Keep that cheaper opportunity. *)
        fun opposite (tm, _) =
          boolSyntax.is_eq tm andalso
          List.exists (fn literal =>
            (candidate work; boolSyntax.is_neg literal andalso
             Term.aconv tm (boolSyntax.dest_neg literal))) literals
        fun tie miss =
          case prove_tie work config ctxt decomposed (rev pairs) of
              SOME proof => ([], K proof)
            | NONE => miss ()
        fun prefer run =
          if null pairs orelse not (Term.aconv conclusion boolSyntax.F)
          then run ()
          else if List.exists opposite rows then
            (* The other arm can add exclusions that put the arithmetic
               over its split limit. On genuine exhaustion try the tied
               comparisons in the original context. *)
            (Portable.with_flag (transfer, Disabled) run ()
             handle error as Exhausted _ => tie (fn () => raise error))
          else tie run
      in
        (best, prefer)
      end
    val (chosen, prefer) =
      case disjunctions of
          [] => raise ERR "disj_elim_tac" "no disjunctive assumption"
        | first :: rest =>
            if null rest andalso not full_scan then (first, fn run => run ())
            else select first rest
    val (left, right) = boolSyntax.dest_disj chosen
    val common = List.filter (not o Term.aconv chosen) assumptions
    val goals =
      [(common @ [left], conclusion), (common @ [right], conclusion)]
    fun justify [left_case, right_case] =
          Thm.DISJ_CASES (Thm.ASSUME chosen) left_case right_case
      | justify _ = raise ERR "disj_elim_tac" "invalid justification"
  in
    (* Certify and replay outside the optional scoring probe: a failure
       of replay is not a request for a different operator. *)
    (if final_call caller andalso boolSyntax.is_conj left then Shared common
     else Supporting,
     fn expand => prefer (fn () => expand (goals, justify)))
  end

(* Look for two alternative operator bounds on the same endpoint,
   together with a negated comparison at that endpoint. The pair may
   suffice without any of the operators in competing disjunctions. *)
fun operator_bounds work direct assumptions =
  let
    val (choices, rows) = List.partition
      (fn t => (candidate work; boolSyntax.is_disj t)) assumptions
    val order = order_row work
    fun add (tm, table) =
      case (candidate work; Lib.total boolSyntax.dest_neg tm) of
          NONE => table
        | SOME body =>
            case order body of
                SOME (_, (p, _, y)) =>
                  Termtab.map_default (p, Termtab.empty)
                    (Termtab.update (y, tm)) table
              | NONE => table
    fun select targets choice =
      let
        val (left, right) = boolSyntax.dest_disj choice
        fun target p y =
          (candidate work;
           Option.mapPartial (fn table => Termtab.lookup table y)
             (Termtab.lookup targets p))
      in
        case (order left, order right) of
            (SOME (_, (p, a, y)), SOME (_, (q, b, z))) =>
              if Term.aconv p q andalso Term.aconv y z andalso
                 direct a andalso direct b then
                Option.map (fn neg => (choice, left, right, neg))
                  (target p y)
              else NONE
          | _ => NONE
      end
  in
    case choices of
        _ :: _ :: _ =>
          let val targets = List.foldr add Termtab.empty rows
          in
            if Termtab.is_empty targets then NONE
            else Lib.get_first (select targets) choices
          end
      | _ => NONE
  end

(* Splitting an operator common to x <= y, x <> y and the denial of
   x < y would duplicate all three comparisons. The two branches of
   the exclusion already contradict the denied goal and the bound.
   Match the registered rules rather than expanding either endpoint. *)
fun strict_bound work target affected =
  let
    val denial = boolSyntax.mk_neg target
    fun given tm = List.exists (fn row =>
      (candidate work; Term.aconv tm row)) affected
    fun excluded (x, y) = boolSyntax.mk_neg (boolSyntax.mk_eq (x, y))
    fun replay assumption bound turn split =
      let
        val _ = application work
        val _ = normalization work
        val left = Thm.NOT_ELIM (Thm.ASSUME denial)
        val _ = application work
        val _ = normalization work
        val right = EQ_MP (SYM turn) (Thm.ASSUME bound)
      in
        MP (MP (MP split (assumption ())) left) (Thm.NOT_ELIM right)
      end
    fun match part th tm =
      SOME (Drule.PART_MATCH part th tm) handle HOL_ERR _ => NONE
    fun prove rel x y (instance : linarithData.linarith_instance) =
      let
        val {not_less, neqE, ...} = #kit instance
        val neq = excluded (x, y)
        val reverse = excluded (y, x)
        val other = Term.list_mk_comb (rel, [y, x])
        fun branch tm = boolSyntax.mk_imp (tm, boolSyntax.F)
        fun cases assumption turn =
          let val bound = boolSyntax.rhs (Thm.concl turn)
          in
            if not (given bound) then NONE
            else
              let
                val _ = normalization work
                val rule = boolSyntax.list_mk_imp
                  ([neq, branch target, branch other], boolSyntax.F)
              in
                Option.map (replay assumption bound turn)
                  (match Lib.I neqE rule)
              end
          end
        fun refute assumption =
          (normalization work;
           Option.mapPartial (cases assumption)
             (match boolSyntax.lhs not_less (boolSyntax.mk_neg other)))
      in
        if not (null (Thm.hyp neqE) andalso null (Thm.hyp not_less))
        then NONE
        else if given neq then refute (fn () => Thm.ASSUME neq)
        else if given reverse then
          refute (fn () => Drule.NOT_EQ_SYM (Thm.ASSUME reverse))
        else NONE
      end
  in
    case Lib.total linarithDecomp.binary_parts target of
        NONE => NONE
      | SOME (rel, x, y) =>
          if Term.type_of x = Term.type_of y andalso given denial then
            Option.mapPartial (prove rel x y)
              (linarithData.instance_for (Term.type_of x))
          else NONE
  end

(* A P-form operator split commonly leaves a complementary pair of
   implications.  Flattening them independently turns one binary sign
   choice into as many as four propositional cases.  When arithmetic can
   prove that the negation of one guard implies the other, branch on the
   first guard directly and carry the corresponding consequence into each
   child.  The validation below reconstructs both consequences from the
   original implications, so this is only a search compression.

   A recurrence reaches the same guard pair under many partial sign
   contexts.  The conjunction of the two guards is its canonical term key;
   both proofs and failures are memoized for the lifetime of one search. *)
fun complementary_implications_tac_with work config cache ctxt
                                      (assumptions, conclusion) =
  let
    fun implication assumption =
      (candidate work;
       case Lib.total boolSyntax.dest_imp_only assumption of
          SOME (guard, consequence) =>
            SOME (assumption, guard, consequence)
        | NONE => NONE)
    val implications = List.mapPartial implication assumptions

    fun complement left_guard right_guard =
      let
        val key = boolSyntax.mk_conj (left_guard, right_guard)
        val negated = boolSyntax.mk_neg left_guard
        fun prove () =
          case #budget (work : work) of
              NONE =>
                (SOME
                  (linarithReplay.fwd_prove_in ctxt config
                    [Thm.ASSUME negated] right_guard)
                 handle Feedback.HOL_ERR _ => NONE)
            | SOME budget =>
                (case linarithReplay.fwd_prove_budgeted_in
                        ctxt budget config
                        [Thm.ASSUME negated] right_guard of
                     linarithReplay.ReplayProved theorem => SOME theorem
                   | linarithReplay.ReplayExhausted => NONE
                   | linarithReplay.ReplayLimitReached {kind, usage} =>
                       raise searchBudget.LimitReached (kind, usage))
        val answer =
          case (candidate work; Termtab.lookup (!cache) key) of
              SOME cached => cached
            | NONE =>
                let
                  val computed = prove ()
                  val _ = cache := Termtab.update (key, computed) (!cache)
                in
                  computed
                end
      in
        Option.map (fn theorem => (negated, theorem)) answer
      end

    fun pair_with _ [] = NONE
      | pair_with (left as (_, left_guard, _)) (right :: rest) =
          let
            val _ = candidate work
            val (_, right_guard, _) = right
          in
            case complement left_guard right_guard of
                SOME proof => SOME (left, right, proof)
              | NONE => pair_with left rest
          end
    fun find_pair [] = NONE
      | find_pair (left :: rest) =
          (candidate work;
           case pair_with left rest of
               SOME pair => SOME pair
             | NONE => find_pair rest)

    val ((left_assumption, left_guard, left_consequence),
         (right_assumption, _, right_consequence),
         (negated_guard, right_guard_theorem)) =
      case find_pair implications of
          SOME pair => pair
        | NONE =>
            raise ERR "complementary_implications_tac"
              "no complementary implication pair"
    fun chosen assumption =
      Term.aconv assumption left_assumption orelse
      Term.aconv assumption right_assumption
    val common = List.filter (not o chosen) assumptions
    val goals =
      [(common @ [left_guard, left_consequence], conclusion),
       (common @ [negated_guard, right_consequence], conclusion)]
    val excluded_middle =
      SPEC left_guard boolTheory.EXCLUDED_MIDDLE
    val left_consequence_theorem =
      MP (Thm.ASSUME left_assumption) (Thm.ASSUME left_guard)
    val right_consequence_theorem =
      MP (Thm.ASSUME right_assumption) right_guard_theorem
    fun justify [left_case, right_case] =
          Thm.DISJ_CASES excluded_middle
            (PROVE_HYP left_consequence_theorem left_case)
            (PROVE_HYP right_consequence_theorem right_case)
      | justify _ =
          raise ERR "complementary_implications_tac"
            "invalid justification"
  in
    (goals, justify)
  end

(* Refute the goal in hand; only if that fails, take one step and try
   again.  The steps are ordered by how much they cost and how much
   they can be avoided:

   Disjunction elimination comes first.  An operator split does not
   branch by itself -- it replaces a MIN, MAX or truncated subtraction
   by a conditional statement of its cases, which normalization turns
   into a disjunction -- so disjunction elimination is what consumes
   what operator splitting produces.  Leaving those disjunctions
   standing lets the operators reappear in every one of them, and the
   splitting never finishes.

   Fact augmentation comes last, because it is the one step that adds
   assumptions without discharging anything: doing it before the case
   splits would offer the splitter its own output to split, and the
   splitting would not finish.  It is tried after the case splits have
   run out and before the goal is declared unrefutable, and it runs to
   a fixpoint there, so a second try at the same goal has nothing left
   to add.  Coming last is also what keeps it from missing atoms:
   nothing reaches it with a disjunction still standing, so the atoms
   it collects from an assumption are the atoms of a literal.

   Disjunction elimination is what has no budget of its own, and what
   keeps the search finite is that nothing refills its supply
   indefinitely.  Both of the other two steps do put disjunctions back:
   an operator split states its cases as one, and an atom fact in
   equivalence form becomes two once normalization has expanded it.  So
   both are bounded along the branch, by split_limit apiece, and
   augmentation additionally carries the atoms it has already
   contributed for down the branch.  That last is the substantive one:
   a fact contributed above a case split is still on the branch below
   it, in whatever form the split left it, so deriving it again there
   derives an assumption -- and, for a fact whose normal form is a
   disjunction, one the split has just consumed, which is an
   alternation that on its own never finishes.  The bounds are the
   backstop for an instance whose atom facts have no finite closure.

   The failure hint is an argument of the closure split_on_demand_with
   returns, so a caller can read it off the goal without rebuilding
   the rewriting the search sets up once. *)
type search_branch =
  {splits : int, augmentations : int, processed : Termtab.set}

fun split_on_demand_with caller work function config
                         {tac = split_tac, bounds, redex_of, has_direct,
                          mentions_split} target =
  let
    val limit = #split_limit config
    val _ = normalization work
    (* Keep earlier fallbacks first. If congruence rescues a leaf,
       its siblings must close without further search: opening another
       disjunction here could turn a single miss into a full tree. *)
    val transfer =
      ref (case caller of Standalone => Available | _ => Disabled)
    val carrier_rule = carrier_nnf_rule ()
    val flatten = nnf_flatten carrier_rule false
    (* Shortening support deeper in the tree can skip a sibling whose
       proof would also serve an enclosing split. *)
    fun prepare (Shared _) = nnf_flatten carrier_rule true
      | prepare _ = flatten
    val complement_cache =
      ref (Termtab.empty : thm option Termtab.table)
    val start : search_branch =
      {splits = 0, augmentations = 0, processed = Termtab.empty}

    (* Whether an operator split leaves another splittable operator in
       one of its goals.  If so, the goals go through open_node, which
       first tries to branch directly on a complementary implication
       pair; flattening the pair would otherwise add a third live case
       before the next operator.  With one operator left there are no
       later sign choices to multiply, and the ordinary node suffices --
       unless the split rewrote several assumptions, whose instances
       flattening would leave conjoined inside a disjunction. *)
    fun has_successor_split ctxt (goals, _) =
      List.exists
        (fn goal =>
          (candidate work;
           Lib.can (fn () => split_tac goal ctxt) ())) goals

    (* Lib.total would absorb a work refusal inside a scoring probe. *)
    fun optional f x = SOME (f x) handle HOL_ERR _ => NONE

    fun enter scope hint spent goal ctxt =
      (application work;
       normalization work;
       Tactical.THEN (prepare scope, decide scope hint spent) goal ctxt)
    and node hint spent = enter Supporting hint spent
    and open_node hint spent goal ctxt =
      (application work;
       candidate work;
       case optional
              (complementary_implications_tac_with work config
                complement_cache ctxt) goal of
           SOME split => expand (K node) hint spent goal split ctxt
         | NONE =>
             (normalization work;
              Tactical.THEN (flatten, decide Supporting hint spent) goal ctxt))
    and decide scope hint spent goal ctxt =
      (* Only retry a final proof on schematic atoms. A new conditional
         rewrite in the simplifier can change the goal but leave the
         original atom in the premises that bound it. *)
      case refutation_with (final_call caller) work config goal of
          linarithSolve.Immediate (SOME tactic) => tactic goal ctxt
        | linarithSolve.Immediate NONE =>
            branch false (case scope of Shared _ => Supporting | _ => scope)
              hint spent goal ctxt
        | linarithSolve.Deferred split =>
            (* The original system was over the disequality limit. Give
               its operator rules the same chance to settle the goal
               before taking on the newly available case analysis. *)
            (Portable.with_flag (transfer, Disabled)
               (branch true scope hint spent goal) ctxt
             handle error as Exhausted _ =>
               case split () of
                   SOME tactic => tactic goal ctxt
                 | NONE => raise error)
    and branch pending scope hint
               (spent as {splits, augmentations, processed})
               (goal as (assumptions, conclusion)) ctxt =
      let
        val ordered = connected_split_entries assumptions
        val ordered_goal = (map #1 ordered, conclusion)
      in
        case optional
               (disj_elim_tac_with scope pending transfer work config ctxt)
               ordered_goal of
            SOME (first, split) =>
              let
                (* A conjunctive sibling can introduce new exclusions and
                   operators. Before it runs, a proof from the shared rows
                   alone can settle both arms. *)
                fun next [] = node
                  | next _ = enter first
              in
                split (fn step => expand next hint spent goal step ctxt)
                handle err as Exhausted (OperatorLimit, _) =>
                  if final_call scope andalso not pending andalso
                     splits < limit andalso Term.aconv conclusion boolSyntax.F
                  then isolate err assumptions ctxt
                  else raise err
              end
          | NONE =>
              let
                (* Move only the first direct split ahead of earlier buried
                   candidates, preserving the remaining assumption order. *)
                fun direct (_, atoms) = List.exists (has_direct work) atoms
                fun take_direct _ [] = NONE
                  | take_direct before_entry (entry :: rest) =
                      if direct entry then
                        SOME (entry, List.revAppend (before_entry, rest))
                      else take_direct (entry :: before_entry) rest
                (* The prefix has no split constants. Skip that prefix
                   in the redex search, not in the tactic or its proof. *)
                fun prioritize _ [] = (ordered_goal, [])
                  | prioritize prefix (suffix as entry :: rest) =
                      if direct entry then (ordered_goal, map #1 suffix)
                      else if mentions_split work (#1 entry) then
                        (case take_direct [] rest of
                             SOME (first, tail) =>
                               let
                                 val possible = map #1 (first :: entry :: tail)
                                 val all = List.revAppend (prefix, possible)
                               in ((all, conclusion), possible) end
                           | NONE => (ordered_goal, map #1 suffix))
                      else prioritize (#1 entry :: prefix) rest
                val (priority_goal, possible) = prioritize [] ordered
              in
                case (candidate work;
                      optional
                        (fn split_goal =>
                          split_everywhere_with work split_tac redex_of
                            possible split_goal ctxt))
                       priority_goal of
                    SOME (affected, split) =>
                      if splits >= limit then
                        limit_exceeded OperatorLimit work function limit
                      else
                        let
                          fun strict () =
                            if pending andalso final_call scope andalso
                               Term.aconv conclusion boolSyntax.F
                            then strict_bound work target affected
                            else NONE
                          fun shared () =
                            case (scope, affected) of
                                (Shared common, [source]) =>
                                  if List.exists (fn tm =>
                                       (candidate work; Term.aconv source tm))
                                       common then
                                    prove_guarded work config ctxt common
                                      source split
                                  else NONE
                              | _ => NONE
                          fun descend continue =
                            expand (K continue) hint
                              {splits = splits + 1,
                               augmentations = augmentations,
                               processed = processed} goal split ctxt
                        in
                          case affected of
                              _ :: _ :: _ :: _ =>
                                (case strict () of
                                     SOME proof => ([], K proof)
                                   | NONE => descend open_node)
                            | [_, _] => descend open_node
                            | _ =>
                                if has_successor_split ctxt split then
                                  descend open_node
                                else
                                  case shared () of
                                      SOME proof => ([], K proof)
                                    | NONE => descend node
                        end
                  | NONE => augment hint spent goal ctxt
              end
      end
    (* Only after the original operator path has reached its limit,
       try to certify a choice from its two bounds alone. Each arm gets
       a single operator split and one pair of complementary guards.
       Neither the guards nor their leaves re-enter the operator search. *)
    and isolate err assumptions ctxt =
      let
        (* Give the ordinary negative conversion its turn before any
           extra work on the positive question, including decomposition. *)
        val _ = case caller of
                    Deciding other => if other () then raise err else ()
                  | _ => ()
      in
        case operator_bounds work (has_direct work) assumptions of
            NONE => raise err
          | SOME (choice, l, r, neg) =>
              let
                val arm = prove_bound work config ctxt bounds err neg
                val right = arm r
                val left = arm l
                val _ = normalization work
                val proof = Thm.DISJ_CASES (Thm.ASSUME choice) left right
              in ([], K proof) end
      end
    and augment hint {splits, augmentations, processed}
                (goal as (assumptions, _)) ctxt =
      let
        val (processed', facts) =
          augmentation_with work function limit processed assumptions
      in
        (* decide has already run the refutation on this goal and been
           told NONE, and augmentation has nothing to add, so the leaf
           is exhausted: report it rather than searching it again. *)
        if null facts then
          let val proof =
                if (case !transfer of Available => true | _ => false) andalso
                   #neq_limit config > 0 andalso
                   Term.aconv (snd goal) boolSyntax.F then
                  predicate_tie work config ctxt assumptions
                else NONE
          in case proof of
                 SOME th => (transfer := Finishing goal; ([], K th))
               | NONE => raise Exhausted
                           (NoMore, exhausted work function hint goal)
          end
        else if augmentations >= limit then
          limit_exceeded NoMore work function limit
        else
          Tactical.THEN
            (Tactical.MAP_EVERY Tactic.ASSUME_TAC facts,
             Tactical.THEN
               (flatten,
                decide Supporting hint
                  {splits = splits,
                   augmentations = augmentations + 1,
                   processed = processed'})) goal ctxt
      end
    (* A step answers with a refutation or raises.  The refutation of a
       case that rests on assumptions of the goal alone refutes the goal,
       and the cases after it are not searched: a question that needs one
       of k operators is then answered in k steps rather than 2^k.
         The cases are searched last to first, as ALLGOALS does, so
       [refute] collects their refutations in the order of the cases. *)
    and expand continue hint spent (assumptions, _) (cases, validation) ctxt =
      let
        fun refute refutations [] = validation refutations
          | refute refutations (case_goal :: rest) =
              let
                val (_, justify) =
                  case !transfer of
                      Finishing failed =>
                        (application work; normalization work;
                         case flatten case_goal ctxt of
                             result as ([],_) => result
                           | _ => raise Exhausted
                               (NoMore, exhausted work function hint failed))
                    | _ => continue rest hint spent case_goal ctxt
                val refutation = justify []
              in
                if List.all (fn tm => boolSyntax.tmem tm assumptions)
                     (Thm.hyp refutation)
                then refutation
                else refute (refutation :: refutations) rest
              end
        val refutation = refute [] (List.rev cases)
      in
        ([], fn _ => refutation)
      end
  in
    fn hint => fn goal => fn ctxt => enter caller hint start goal ctxt
  end

type linarith_config = linarithData.linarith_config
val default_config = linarithData.default_config

val unabbrev_rule = Rewrite.PURE_REWRITE_RULE [markerTheory.Abbrev_def]

fun unabbrev_assumptions work (goal as (assumptions, _)) ctxt =
  if List.exists
       (Lib.can (find_term (Term.same_const markerSyntax.abbrev_tm)))
       assumptions
  then
    (normalization work;
     Tactical.THEN (Tactic.RULE_L_ASSUM_TAC (fn th => [unabbrev_rule th]),
                    Tactical.TRY opposite_tac) goal ctxt)
  else Tactical.ALL_TAC goal ctxt

fun full_search work search conclusion =
  Tactical.EVERY
    [Tactic.CCONTR_TAC, Tactical.TRY opposite_tac, unabbrev_assumptions work,
     filter_relevant, search conclusion (unregistered_hint conclusion)]

fun cfg_linarith_tac_with make_work function config arguments =
  let
    val (argument_facts, argument_splits) =
      full_arguments function arguments
    val split = splitter argument_splits
  in
    fn goal => fn ctxt =>
      let val work = make_work (traceUtil.level_of linarithData.tracer ctxt)
      in
        normalization work;
        Tactical.THEN
         (insert_facts_with work
            (linarithData.arith_facts_of ctxt @ argument_facts),
          let
            val search =
              split_on_demand_with Standalone work function config
                (split ctxt)
          in
            fn inner as (_, conclusion) =>
              full_search work search conclusion inner
          end) goal ctxt
        handle Exhausted (_, error) => raise error
      end
  end

fun CFG_LINARITH_TAC config arguments =
  cfg_linarith_tac_with free_work "CFG_LINARITH_TAC"
    config arguments

fun CFG_LINARITH_TAC_BUDGETED budget config arguments =
  cfg_linarith_tac_with (budget_work budget)
    "CFG_LINARITH_TAC_BUDGETED" config arguments

val LINARITH_TAC = CFG_LINARITH_TAC default_config

fun LINARITH_TAC_BUDGETED budget arguments =
  CFG_LINARITH_TAC_BUDGETED budget default_config arguments

fun atomized_assumptions premises =
  List.concat (map (CONJUNCTS o Thm.ASSUME) premises)

(* The same search the tactic runs, on the terms as given.  Every
   consumer but LINARITH_TAC -- the side-condition solver, the
   LINARITH_ss reducer, LINARITH_CONV and LINARITH_PROVE -- arrives
   here, so the terms are not generalized: abstracting atoms such as
   [x - y], [MIN x y] and [x DIV 3] to variables would hide them from
   the operator splits and the DIV/MOD augmentation, and these entries
   would decide less than the tactic. *)
val forward_search_name = "forward_search"

fun forward_search_with caller work ctxt conclusion =
  let
    val _ = normalization work
    val search =
      split_on_demand_with caller work forward_search_name
        linarithData.default_config (cached_splitter ctxt)
  in
    full_search work search conclusion
  end

(* PROVE_HYP would import the hypotheses of an unused premise too.
   Keep the support exact through both atomisation and fact lookup. *)
fun discharge_used premise proof =
  if HOLset.member (Thm.hypset proof, Thm.concl premise)
  then PROVE_HYP premise proof
  else proof

(* The search on the atomized premises, discharged against them; NONE
   when the search is exhausted. *)
fun forward_prove_with caller work function ctxt premises conclusion =
  let
    val premise_theorems = atomized_assumptions premises
    val premise_terms = map Thm.concl premise_theorems
    val search = forward_search_with caller work ctxt conclusion
    val outcome =
      SOME (search (premise_terms, conclusion) ctxt)
      handle Exhausted _ => NONE
    fun discharge premise theorem =
      (normalization work; discharge_used premise theorem)
  in
    case outcome of
        NONE => NONE
      | SOME (goals, validation) =>
          if null goals then
            (normalization work;
             SOME
               (Lib.rev_itlist discharge premise_theorems
                  (validation [])))
          else raise ERR function "replay left a subgoal open"
  end

fun forward_prove caller premises conclusion =
  let
    val ctxt = Context.snapshot ()
    val work = free_work (traceUtil.level_of linarithData.tracer ctxt)
  in
    case forward_prove_with caller work "forward_prove" ctxt premises
           conclusion of
        SOME theorem => theorem
      | NONE => decline ""
  end

fun linarith_prove caller tm =
  let
    val (variables, body) = boolSyntax.strip_forall tm
    val (premises, conclusion) = boolSyntax.strip_imp_only body
    (* forward_prove declines a search that found nothing; the public
       entry points report that under their own names with the carrier
       hint.  Any other failure, such as a malformed instance, propagates:
       reporting it as a refusal would make a provable goal look
       unprovable. *)
    val theorem = forward_prove caller premises conclusion
    val implication = Lib.itlist Thm.DISCH premises theorem
  in
    GENL variables implication
  end

fun LINARITH_PROVE tm =
  linarith_prove Final tm
  handle Declined _ =>
    let
      val (_,body) = boolSyntax.strip_forall tm
      val (_,conclusion) = boolSyntax.strip_imp_only body
    in
      no_proof "LINARITH_PROVE" (unregistered_hint conclusion)
    end

datatype budget_outcome =
    LinarithProved of thm
  | LinarithExhausted
  | LinarithLimitReached of
      {kind : searchBudget.kind, usage : searchBudget.usage}

fun LINARITH_PROVE_BUDGETED_IN ctxt budget tm =
  let
    val work = budget_work budget (traceUtil.level_of linarithData.tracer ctxt)
    val (variables, body) = boolSyntax.strip_forall tm
    val (premises, conclusion) = boolSyntax.strip_imp_only body
  in
    case forward_prove_with Final work "LINARITH_PROVE_BUDGETED_IN"
           ctxt premises conclusion of
        NONE => LinarithExhausted
      | SOME supported =>
          let
            fun imply premise theorem =
              (normalization work; Thm.DISCH premise theorem)
            val implication = Lib.itlist imply premises supported
            val _ = normalization work
          in
            LinarithProved (GENL variables implication)
          end
  end
  handle searchBudget.LimitReached (kind, usage) =>
    LinarithLimitReached {kind = kind, usage = usage}

(* NONE is "asked and refused", which is the only failure a rung of the
   ladders below is entitled to treat as an answer: a rung that fails
   because an instance is malformed has not answered the question, and
   letting that stand for "no" would send the caller up the next rung
   and report the whole term undecided under this structure's name. *)
fun attempt prove tm =
  SOME (prove tm)
  handle Declined _ => NONE

(* The ladder a conversion has to climb: a decision procedure must
   answer T or F, so a term it cannot prove is offered negated before
   [failure] reports the failure. *)
fun ladder failure tm positive negative =
  case positive of
      SOME theorem => EQT_INTRO theorem
    | NONE =>
        case negative () of
            SOME theorem => EQF_INTRO theorem
          | NONE => failure tm

(* A conversion's failure names its term's carrier where no instance
   covers it. *)
fun hinted_failure function tm = no_proof function (unregistered_hint tm)

(* The simplifier discards a reducer's failure unread, and the hint costs
   a printing of types for every equation it declines, so a reducer
   fails without one. *)
fun reducer_failure (_ : term) : thm = no_proof "LINARITH_DP" ""

fun LINARITH_CONV tm =
  let
    val other = Portable.HOLSusp.delay (fn () =>
      attempt (linarith_prove Final) (boolSyntax.mk_neg tm))
    fun negative () = Portable.HOLSusp.force other
    val caller = Deciding (isSome o negative)
  in
    ladder (hinted_failure "LINARITH_CONV") tm
      (attempt (linarith_prove caller) tm) negative
  end

(* Callers apply this guard before building the cache context. A doubly
   negated relation is the second query when deciding a negated one:
   ~~(x <= y) decomposes nowhere itself, while the question it asks -- is
   x <= y provable? -- is one the procedure answers. *)
fun cache_check tm =
  same_type (Term.type_of tm) Type.bool andalso
  (linarithDecomp.is_relevant tm orelse
   Term.aconv tm boolSyntax.F orelse
   (case Lib.total boolSyntax.dest_neg tm of
        SOME body => linarithDecomp.is_relevant body
      | NONE => false))

(* The cached procedure answers one question, "is tm provable from the
   context?", rather than climbing the T/F ladder itself.  The ladder is
   climbed a rung at a time by CACHED_LINARITH below, each rung its own
   cache question, and that is what lets the solver ask the first rung
   alone: a side-condition solver has no use for a disproof, and asking
   for one here would spend a whole second refutation whose only
   possible products are a failure and a |- tm = F that EQT_ELIM could
   only turn into an error.

   Splitting the rungs is also what keeps the cache sound under that
   asymmetry.  RCACHE records failures as well as successes, so a rung
   the solver ran and lost is recorded against that rung's own term; the
   ladder's second rung is a different term and so a different key, and
   is never answered out of the first rung's recorded failure.

   Each query has passed its caller's screen, or is F when RCACHE tries
   a contradiction. Callers report declines under their own names. *)
fun context_prove work ctxt limited context tm =
  let
    val theorem =
      case forward_prove_with Supporting work "context_prove" ctxt
             (map Thm.concl context) tm of
          SOME theorem => theorem
        | NONE =>
            (if !(#limited work) then limited context else (); decline "")
    fun discharge premise result =
      (normalization work; discharge_used premise result)
  in
    (theorem, EQT_INTRO (Lib.rev_itlist discharge context theorem))
  end

(* RCACHE calls its procedure through Lib.total, because its ordinary
   clients use every exception as a negative cache answer.  Linarith's
   distinction is narrower: only declined errors are negative answers;
   every other exception diagnoses a malformed registered extension.
   A dynamically scoped slot carries such an exception through
   RCACHE's total call.  Dynamic scoping keeps a custom instance that
   recursively invokes the cached entry point from overwriting its
   caller's diagnostic. *)
val cached_error_slots =
  memoUtil.per_thread (fn () => ref ([] : exn option ref list))

(* An interrupt is not a diagnosis.  It never enters a slot, and it is
   never what a slot replays: the slot exists to carry a malformed
   extension's error past RCACHE, and a caller asking the search to
   stop is not that.  A slot keeps its first occupant. *)
fun remember_cached_error error =
  case !(cached_error_slots ()) of
      [] => ()
    | slot :: _ =>
        (case !slot of
             NONE => slot := SOME error
           | SOME _ => ())

fun cache_visible_procedure limited theorems tm =
  let
    val ctxt = Context.snapshot ()
    val work = free_work (traceUtil.level_of linarithData.tracer ctxt)
  in context_prove work ctxt limited theorems tm end
  handle Portable.Interrupt => raise Portable.Interrupt
       | error as Declined _ => raise error
       | error => (remember_cached_error error; raise error)

(* The atoms in order of first occurrence, the bound variables aside.
   Both the set already collected and the binders in scope are keyed
   sets, for the reason distinct_thms is one: this walks a whole term
   once per cache lookup. *)
fun add_atom bound atom (collected as (seen, atoms)) =
  if Termtab.defined bound atom orelse Termtab.defined seen atom then
    collected
  else (Termtab.insert_set atom seen, atom :: atoms)

fun linarith_vars tm =
  let
    fun add_side bound (items, collected) =
      List.foldl
        (fn ((atom, _), result) => add_atom bound atom result)
        collected items
    fun recurse bound collected formula =
      let val tm = strip_abbrev formula
      in
        case linarithDecomp.decomp tm of
            SOME (linarithSolve.Decomp {lhs, rhs, ...}) =>
              add_side bound (rhs, add_side bound (lhs, collected))
          | NONE =>
              (case shape_of tm of
                   NEG body => recurse bound collected body
                 | CONJ (left, right) =>
                     recurse bound (recurse bound collected left) right
                 | DISJ (left, right) =>
                     recurse bound (recurse bound collected left) right
                 | IMP (left, right) =>
                     recurse bound (recurse bound collected left) right
                 | FORALL (variable, body) =>
                     recurse (Termtab.insert_set variable bound) collected
                       body
                 | EXISTS (variable, body) =>
                     recurse (Termtab.insert_set variable bound) collected
                       body
                 | EQUIV _ => collected
                 | ATOM => collected)
      end
  in
    List.rev (#2 (recurse Termtab.empty (Termtab.empty, []) tm))
  end

(* RCACHE can answer a smaller component with a miss on a larger one.
   After a split limit, withdrawing even one of the premises might make
   a proof possible. Keep using that table only where the component is
   still present: adding premises can join components but not split one.
   Keep the smaller retry separate so it cannot hide earlier successes. *)
type component_proofs = thm list Termtab.table ref
val cache_size = {capacity = 2000, per_key_cap = 50}
val recent_contexts = 8

fun component_caches procedure =
  let
    (* Save the proof before discharging even the local context. Its
       hypotheses now say exactly which statements must be available,
       including facts supplied as closed theorems. Keep alternatives
       per question: many components can contribute in a single call.
       In particular, a proof of F can settle a different question. *)
    val proved : component_proofs = ref Termtab.empty
    fun remember tm th =
      let
        val table = !proved
        val old = Termtab.lookup table tm
        val kept =
          if isSome old orelse Termtab.size table < #capacity cache_size
          then table else Termtab.empty
        fun keep [] _ = []
          | keep _ 0 = []
          | keep (p :: ps) n =
              if HOLset.equal (Thm.hypset p, Thm.hypset th) then ps
              else p :: keep ps (n - 1)
        val others =
          keep (Option.getOpt (old, [])) (#per_key_cap cache_size - 1)
      in proved := Termtab.update (tm, th :: others) kept end
    (* Opening the same existential twice can introduce two different
       witnesses. Count occurrences, not just distinct statements. *)
    fun counts context =
      List.foldl (fn (th, seen) =>
        Termtab.map_default (Thm.concl th, 0) (fn n => n + 1) seen)
        Termtab.empty context
    fun make (required, _) =
      let
        fun include_count (tm, n) =
          Termtab.map_default (tm, n) (fn m => Int.max (m, n))
        fun limited context =
          required := Termtab.fold include_count (counts context) (!required)
        fun ask context tm =
          let val (proof, equation) = procedure limited context tm
          in remember tm proof; equation end
      in
        #1 (Cache.RCACHE cache_size
              (linarith_vars, K true, ask))
      end
    fun accepts (required, _) (_, offered) =
      Termtab.fold (fn (tm, n) => fn ok => ok andalso
        Option.getOpt (Termtab.lookup (Portable.HOLSusp.force offered) tm, 0)
          >= n) (!required) true
    fun tables () = memoUtil.bounded_memo recent_contexts accepts make
    val full = ref (tables ()) and reduced = ref (tables ())
    fun clear () = (full := tables (); reduced := tables ())
    fun query narrow context =
      let
        val recent = if narrow then !reduced else !full
        val offered = Portable.HOLSusp.delay (fn () => counts context)
      in recent (ref Termtab.empty, offered) context end
  in (query, clear, proved, remember) end

val unguarded_caches =
  memoUtil.per_thread (fn () => component_caches cache_visible_procedure)
fun unguarded_cached_linarith narrow context =
  #1 (unguarded_caches ()) narrow context
fun clear_components () = #2 (unguarded_caches ()) ()
fun global_proofs () = #3 (unguarded_caches ())
fun remember_global tm th = #4 (unguarded_caches ()) tm th

(* The answers given under the last few contexts, each answer by its
   question.  The simplifier asks a decision procedure about every
   relation a rewrite's side condition or a subterm puts before it, and
   asks again each time it meets the relation, under the same
   assumptions -- again in each simplification of a search, which
   assumes them afresh.  The result cache answers a repeat only after
   re-reading the context: it splits the context into components by atom
   for every question, and a failure, which is what most of these
   questions meet, takes that split each time.

   A context is found by its theorems' statements, since what can be
   proved from it depends on nothing else. A failure is specific to the
   facts installed at the time. A proof can survive a change of facts:
   keep it before discharging the facts, so the hypotheses it used have
   to be available in the new context too. *)
datatype answer = Proof of unit ref * thm | Miss of unit ref
type answers = thm list -> answer Termtab.table ref

fun new_answers () : answers =
  memoUtil.answer_tables recent_contexts memoUtil.same_statements

(* A recorded answer was proved for an alpha-equivalent question, and is
   restated for this one. *)
fun remembered (answers : answers) source facts extend discharge context tm
               prove =
  let
    val table = answers context
    fun answer_afresh previous =
      let
        fun choose () =
          let
            val raw = prove ()
            val result = discharge raw
          in
            case previous of
                SOME (_, current) =>
                  if memoUtil.within_hypotheses (current :: context) result
                  then SOME (raw, result) else previous
              | NONE => SOME (raw, result)
          end handle Declined _ => previous
        val chosen = choose ()
        val answer = case chosen of SOME (raw, _) => Proof (source, raw)
                                  | NONE => Miss source
      in
        table := Termtab.update (tm, answer) (!table);
        case chosen of SOME answer => answer | NONE => decline ""
      end
  in
    case Termtab.lookup (!table) tm of
        SOME (Proof (old, theorem)) =>
          if memoUtil.within_hypotheses (extend context) theorem then
            let
              val raw = EQ_MP (ALPHA (concl theorem) tm) theorem
              val current = discharge raw
            in
              (* A new fact may supply an independent proof. Do not spend
                 work looking for one among further conditional facts or
                 exchange the caller's support for a new assumption. *)
              if source = old orelse memoUtil.within_hypotheses context current
                 orelse null context andalso
                   not (List.exists (HOLset.isEmpty o Thm.hypset) facts)
              then (raw, current) else answer_afresh (SOME (raw, current))
            end
          else answer_afresh NONE
      | SOME (Miss old) =>
          if source = old then decline "" else answer_afresh NONE
      | NONE => answer_afresh NONE
  end

(* A context less the definitions a question does not reach.

   An equation [v = t] whose variable [v] is free neither in [t] nor
   anywhere else bears on nothing: whatever else holds, holds with [t]
   for [v].  What is left without it can make another equation such a
   one.  Simplifying the assumptions x3 = abs x2 - x1, x4 = abs x3 - x2,
   ... asks about x2 under all of them, and the search would split the
   operators of each.

   [others] are the variables of the facts a procedure adds to every
   context. *)
type definitions =
  {definitions : (int * term * term list) list,
   without : int list -> thm list}

(* The definitions in an order in which each one's variable is free in
   earlier ones only. *)
fun definitions_of context : definitions =
  let
    fun defined theorem =
      case Lib.total boolSyntax.dest_eq (Thm.concl theorem) of
          NONE => []
        | SOME (left, right) =>
            map #1
              (List.filter
                 (fn (variable, value) =>
                    Term.is_var variable andalso
                    not (Term.free_in variable value))
                 [(left, right), (right, left)])
    val numbered = Lib.enumerate 0 context
    val equations =
      List.mapPartial
        (fn (number, theorem) =>
           case defined theorem of
               [] => NONE
             | variables =>
                 SOME (number, variables, Term.free_vars (Thm.concl theorem)))
        numbered
    fun occurrences () =
      let
        val table = ref Termtab.empty
        fun count change variable =
          table :=
            Termtab.map_default (variable, 0) (fn n => n + change) (!table)
      in
        List.app
          (List.app (count 1) o Term.free_vars o Thm.concl) context;
        {once = fn variable => Termtab.lookup (!table) variable = SOME 1,
         forget = List.app (count ~1)}
      end
    fun ordered _ taken [] = List.rev taken
      | ordered (state as {once, forget}) taken equations =
          let
            fun take ((number, variables, free), (taken, left)) =
              case List.find once variables of
                  SOME variable =>
                    (forget free; ((number, variable, free) :: taken, left))
                | NONE => (taken, (number, variables, free) :: left)
            val (taken', left) = List.foldl take (taken, []) equations
          in
            if length left = length equations then List.rev taken
            else ordered state taken' (List.rev left)
          end
    (* The procedures behind recognise a context by its identity. *)
    val without =
      memoUtil.bounded_memo 8 (Lib.curry (op =))
        (fn dropped =>
           List.mapPartial
             (fn (number, theorem) =>
                if Lib.mem number dropped then NONE else SOME theorem)
             numbered)
  in
    {definitions =
       if null equations then [] else ordered (occurrences ()) [] equations,
     without = without}
  end

val definitions_memo : thm list -> definitions =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq) definitions_of)

fun reached_by others context tm =
  case definitions_memo context of
      {definitions = [], ...} => context
    | {definitions, without} =>
        let
          fun reach ((number, variable, free), (seen, dropped)) =
            if HOLset.member (seen, variable) then
              (HOLset.addList (seen, free), dropped)
            else (seen, number :: dropped)
        in
          case #2 (List.foldl reach (Term.FVL [tm] others, []) definitions) of
              [] => context
            | dropped => without dropped
        end

(* Each thread's answers, for the envelope they were given under. *)
type envelope =
  {source : unit ref, source_facts : thm list, variables : term HOLset.set,
   extend : thm list -> thm list, smaller : (thm list -> thm list) option}

val global_answers =
  memoUtil.per_thread (fn () => ref (NONE : (envelope * answers) option))

(* The budgeted procedures' own result cache and answers, per thread as
   these are (see memo_budgeted_with_arith).  A miss runs the asking
   invocation's budgeted search, which [budgeted_conversion] names for
   the duration of its question, in the thread that asks it. *)
type component_prover =
  (thm list -> unit) -> thm list -> term -> thm * thm
val budgeted_conversion : component_prover option ThreadLocal.t =
  ThreadLocal.new ()

fun decline_component _ _ _ = decline ""

fun asked_conversion () =
  case ThreadLocal.get budgeted_conversion of
      SOME (SOME conversion) => conversion
    | _ => decline_component

val budgeted_caches =
  memoUtil.per_thread (fn () =>
    component_caches (fn limited => fn context => fn tm =>
      asked_conversion () limited context tm))
fun budgeted_cached narrow context = #1 (budgeted_caches ()) narrow context
fun clear_budgeted_components () = #2 (budgeted_caches ()) ()
fun budgeted_proofs () = #3 (budgeted_caches ())
fun remember_budgeted tm th = #4 (budgeted_caches ()) tm th

val budgeted_answers =
  memoUtil.per_thread (fn () => ref (NONE : (envelope * answers) option))

(* These tables hold proofs on the ordered premise statements, not
   proofs depending on how they were established. Local and supplied
   premises have different priority, hence separate keys. *)
fun direct_answers () =
  let
    fun same (gen : int,rows,sources) (other,more,fixed) =
      gen = other andalso memoUtil.same_statements rows more andalso
      memoUtil.same_statements sources fixed
  in
    memoUtil.answer_tables recent_contexts same :
      int * thm list * thm list -> (bool * thm) option Termtab.table ref
  end
val direct_global = memoUtil.per_thread (fn () => ref (direct_answers ()))
val direct_budgeted = memoUtil.per_thread (fn () => ref (direct_answers ()))

fun operand_answers () =
  linarithData.memo_with_splits (fn _ =>
    memoUtil.answer_tables recent_contexts memoUtil.same_statements :
      thm list -> thm option Termtab.table ref)
val operand_global = memoUtil.per_thread (fn () => ref (operand_answers ()))
val operand_budgeted = memoUtil.per_thread (fn () => ref (operand_answers ()))

(* A long-lived solver must also forget its local theorem on a reset. *)
val budgeted_epoch = memoUtil.per_thread (fn () => ref (ref ()))

fun clear_budgeted_caches () =
  (budgeted_epoch () := ref ();
   direct_budgeted () := direct_answers ();
   operand_budgeted () := operand_answers ();
   budgeted_answers () := NONE; budgeted_proofs () := Termtab.empty;
   clear_budgeted_components ())

fun clear_linarith_caches () =
  (direct_global () := direct_answers ();
   operand_global () := operand_answers ();
   global_answers () := NONE; global_proofs () := Termtab.empty;
   clear_components (); clear_budgeted_caches ())

(* The result cache is derived from the instance and injection
   registries and the ambient [arith_split] table exactly as the split
   tactic above is, and it is the one derivation that records failures:
   a goal no proof was found for under one state of them can be provable
   under the next, and RCACHE answers a repeat of it from the recorded
   failure without consulting the procedure again.  So it is dropped
   when they move, by the same key compare the split tactic pays.

   Changes to the supplied facts, including the [arith] table, are
   handled when selecting the envelope in [answers_for]. *)
val discard_stale_results =
  memoUtil.per_thread_function (fn () =>
    linarithData.memo_with_splits (fn _ => clear_linarith_caches ()))

fun cached_prove narrow context tm =
  let
    val slot = ref (NONE : exn option)
    val slots = cached_error_slots ()
    fun raise_recorded _ =
      (case !slot of
           SOME error =>
             (clear_linarith_caches (); raise error)
         | NONE => decline "")
    val _ = discard_stale_results (Context.snapshot ())
    val result =
      Portable.with_flag (slots, slot :: !slots)
        (fn () => unguarded_cached_linarith narrow context tm) ()
      handle Portable.Interrupt => raise Portable.Interrupt
           | error => raise_recorded error
  in
    case !slot of
        SOME error => (clear_linarith_caches (); raise error)
      | NONE => result
  end

fun contains_forall sense tm =
  case shape_of tm of
      NEG body => contains_forall (not sense) body
    | CONJ (left, right) =>
        contains_forall sense left orelse contains_forall sense right
    | DISJ (left, right) =>
        contains_forall sense left orelse contains_forall sense right
    | IMP (left, right) =>
        contains_forall (not sense) left orelse
        contains_forall sense right
    | FORALL (_, body) => sense orelse contains_forall sense body
    | EXISTS (_, body) => not sense orelse contains_forall sense body
    | EQUIV (left, right) =>
        (* each side occurs under both senses *)
        List.exists
          (fn side =>
             contains_forall sense side orelse
             contains_forall (not sense) side)
          [left, right]
    | ATOM => false

(* A context theorem the search can use as a fact.  One with a
   universal quantifier to instantiate (a positive !, a negative ?) is
   a rule.  So, in general, is a statement over free variables with no
   hypothesis: Isabelle states a rule over schematic variables and a
   fact about the goal over its fixed ones, where HOL4 states both over
   free variables.  Such a statement is a fact as it stands when the
   procedure reads it directly, as an arithmetic literal: a row over
   atoms, true whatever its free variables are, like the instance
   |- 0 < FACT n given to discharge 1 <= FACT n.  The library's lemmas
   stated over free variables in other shapes -- an equivalence, a
   negated predicate -- are left to the rewriter. *)
fun context_fact theorem =
  let
    val conclusion = Thm.concl theorem
  in
    not (contains_forall true conclusion) andalso
    (not (null (Thm.hyp theorem)) orelse
     null (Term.free_vars conclusion) orelse
     linarithDecomp.is_relevant (strip_literal_abbrev conclusion))
  end

(* The reducer's context is narrower: the context facts the procedure
   decomposes, and of those with free variables only the ones with
   hypotheses -- the premises, Isabelle's reading.  The reducer is
   offered every boolean subterm of a simplification, so a lemma the
   simplifier was given over free variables, |- x <= x * x, would
   decide the terms that spell its statement, which is the rewriter's
   work.  The solver also searches such an instance: it only answers
   side conditions. *)
fun admissible theorem =
  let
    val conclusion = Thm.concl theorem
  in
    (not (null (Thm.hyp theorem)) orelse
     null (Term.free_vars conclusion)) andalso
    context_fact theorem andalso
    linarithDecomp.is_relevant (strip_literal_abbrev conclusion)
  end

(* Split the facts and assume each literal once, not once for every
   boolean subterm the reducer sees. A fact with hypotheses may itself
   give a contradiction, even if its arithmetic has no atoms left.
   An unconditional theorem cannot. Keep atoms even when they cancel
   between the two sides: they connect components of the context and
   the literal itself may prove the goal directly. *)
fun envelope_of_facts facts =
  let
    fun relevant th =
      not (HOLset.isEmpty (Thm.hypset th)) orelse
      not (null (linarith_vars (Thm.concl th)))
    val literals = List.filter relevant (List.concat (map CONJUNCTS facts))
    fun bridge th =
      HOLset.isEmpty (Thm.hypset th) andalso
      (case linarithDecomp.decomp (Thm.concl th) of
           SOME (row as linarithSolve.Decomp {lhs = _ :: _ :: _, ...}) =>
             linarithDecomp.constant_difference row
         | _ => false)
    val essential = List.filter (not o bridge) literals
    (* RCACHE remembers recent hypothesis summaries by context identity.
       Reuse the combined list across questions under the same context. *)
    fun extend [] = I
      | extend facts =
          let val assumed = map (Thm.ASSUME o Thm.concl) facts
          in memoUtil.keyed_memo (Lib.curry Portable.pointer_eq)
               (fn context => context @ assumed) end
  in
    {source = ref (), source_facts = literals,
     variables = Term.FVL (map Thm.concl literals) Term.empty_varset,
     extend = extend literals,
     smaller = if length essential = length literals then NONE
               else SOME (extend essential)}
  end

(* Both the solver's context filter and [linarith_vars] read the
   registry. A declaration can turn a fact we left out into an arithmetic
   literal even if every theorem in the list is still the same object. *)
fun memo_facts compute =
  let
    fun same (generation : int, facts) (other, facts') =
      generation = other andalso
      Lib.list_eq (Lib.curry Portable.pointer_eq) facts facts'
    val get =
      memoUtil.per_thread_function (fn () =>
        memoUtil.keyed_memo same (compute o #2))
  in fn facts => get (linarithData.generation (), facts) end

(* One entry serves the global set or a budgeted installation's context
   set. Assuming the selected facts also makes changes visible to RCACHE,
   which checks the hypotheses in the resulting context. *)
val arith_envelope = memo_facts envelope_of_facts

(* An envelope source is read when a procedure needs its facts, not
   before.  The global one reads the table at each use, so a fact
   declared after a constructor ran is used. *)
fun global_envelope () = arith_envelope (linarithData.arith_facts ())

(* Only the registry can change which of a fixed list's facts we use. *)
fun fixed_envelope facts =
  linarithData.memo (fn () => envelope_of_facts facts)

(* Ask under the assumed facts, then discharge the assumptions the
   proof uses with the current facts, including on a cache hit. *)
fun with_envelope clear (proofs : component_proofs)
      ({source, source_facts, extend, smaller, ...} : envelope)
      (answers : answers) context tm prepare =
  let
    val discharge = Lib.rev_itlist discharge_used source_facts
    val previous = ref NONE
    fun restate raw = EQ_MP (ALPHA (Thm.concl raw) tm) raw
    fun proofs_from premises =
      let
        val statements = Portable.HOLSusp.delay (fn () =>
          HOLset.addList (Term.empty_tmset, map Thm.concl premises))
        fun usable accept proof =
          if HOLset.isSubset (Thm.hypset proof,
                              Portable.HOLSusp.force statements)
          then accept proof else NONE
      in
        fn target => fn accept => Lib.get_first (usable accept)
          (Option.getOpt (Termtab.lookup (!proofs) target, []))
      end
    fun query narrow extend =
      let
        val combined = extend context
        val prove = prepare narrow combined
        val find = proofs_from combined
        fun known direct proof =
          let val raw = Lib.rev_itlist discharge_used context proof
          in
            if memoUtil.within_hypotheses context (discharge raw)
            then SOME raw
            else
              (* Take a conditional answer only if both searches fail.
                 Do not import a contradiction's extra premises. *)
              (if direct andalso not (isSome (!previous)) then
                 previous := SOME raw else ();
               NONE)
          end
      in
        case find tm (known true) of
            SOME th => restate th
          | NONE =>
              (case find boolSyntax.F (known false) of
                   SOME th => Drule.CONTR tm th
                 | NONE => prove ())
      end
    (* RCACHE tries a cached contradiction before a direct proof. A
       ground fact can contribute only through a contradiction. Keep
       the particular answer but do not let that shortcut add a fact's
       hypotheses to later proofs that do not need them. *)
    fun fresh () =
      let
        (* A constant difference can also join two unrelated components,
           putting a necessary split out of reach. A cached miss on that
           larger component says nothing about the smaller one. *)
        fun search () = query false extend handle error as Declined _ =>
          (case smaller of
               NONE => raise error
             | SOME reduced => query true reduced)
        val th = search () handle error as Declined _ =>
          (case !previous of SOME th => restate th | NONE => raise error)
        fun ground_support fact =
          HOLset.member (Thm.hypset th, Thm.concl fact) andalso
          null (linarith_vars (Thm.concl fact))
      in
        if List.exists ground_support source_facts then clear ()
        else ();
        th
      end
    val (raw, result) =
      remembered answers source source_facts extend discharge context tm fresh
    (* A supplied fact can duplicate a local premise but depend on an
       outside hypothesis. Keep the original result when it is supported,
       including when several facts together discharge a premise. Otherwise
       try the current local proofs first. Changing how an answer is used
       must not change which proofs the component and answer caches learn. *)
    fun local_answer () =
      let
        val support = List.foldl (fn (th, set) =>
          HOLset.union (Thm.hypset th, set)) Term.empty_tmset context
        fun outside th = HOLset.difference (Thm.hypset th, support)
        fun needed fact th =
          if HOLset.member (support, Thm.concl fact) then th
          else discharge_used fact th
        val apply_local = Lib.rev_itlist discharge_used context
        fun rebuild th = apply_local
          (Lib.rev_itlist needed source_facts (apply_local th))
        val current = rebuild raw
        val extra = outside current
        (* A former hypothesis need not be a current statement. Look
           up the original arithmetic proof before local discharge. *)
        fun available proof =
          let val th = rebuild proof
          in if HOLset.isEmpty (outside th) then SOME (restate th)
             else NONE end
      in
        if HOLset.isEmpty extra then current
        else
          case proofs_from (extend context) tm available of
              SOME th => th
            | NONE =>
                let val previous = outside result
                in
                  if HOLset.numItems extra < HOLset.numItems previous andalso
                     HOLset.isSubset (extra, previous)
                  then current else result
                end
      end
  in
    if null source_facts orelse null context orelse
       memoUtil.within_hypotheses context result
    then result else local_answer ()
  end

(* Even a redundant link can be the new exact, unconditional proof of
   a question. Keep only the separately checked answers across changes
   of facts, not an earlier component's dependent proof. *)
fun answers_for clear latest (envelope : envelope) =
  let
    fun use_answers answers = (latest := SOME (envelope, answers); answers)
  in
    case !latest of
        NONE => use_answers (new_answers ())
      | SOME (old, answers) =>
          if Portable.pointer_eq (old, envelope) then answers
          else
            (if memoUtil.same_statements (#source_facts old)
                  (#source_facts envelope) then ()
             else clear ();
             use_answers answers)
  end

val operand_limits =
  {candidates=SOME 65536, applications=SOME 2048, normalization=SOME 4096}

(* A component sees an arithmetic atom as one variable. For example,
   i < j is in neither component of min i j < max i j. Splitting the
   operators exposes both variables. Try the local rows on just those
   operands before asking RCACHE its original question. Do not join
   components in the cache: even one extra split can cost a proof. *)
local
  fun prepare_comparisons () =
    let
      fun prepare th =
        let
          val (relation,left,right) = linarithDecomp.binary_parts
            (boolSyntax.lhs (snd (boolSyntax.strip_forall (concl th))))
          val on_left = is_comb left
          val operator = rator (if on_left then left else right)
        in (relation,operator,on_left,Conv.REWR_CONV th) end
    in
      List.concat (map (map prepare o linarithData.instance_comparisons)
                     (linarithData.all_instances ()))
    end
  val comparisons = memoUtil.per_thread_function
    (fn () => linarithData.memo prepare_comparisons)

  (* A reading changes only the question being proved, never the
     premises, an answer left open by simp, or the native search. *)
  fun reading work rules (relation,left,right) =
    let
      fun fits (rel,opn,on_left,convert) =
        let val side = if on_left then left else right
        in
          candidate work;
          same_const relation rel andalso is_comb side andalso
          same_const opn (rator side)
        end
    in
      case List.filter fits rules of [one] => SOME one | _ => NONE
    end

  exception Skip
  fun require true = ()
    | require false = raise Skip

  fun local_rows work direct translated context question =
    let
      val exposed = ref Termtab.empty
      val visible = ref Termtab.empty
      val remaining = ref (#split_limit default_config)
      fun visit hidden atom =
        (candidate work;
         if is_var atom then
           if hidden then exposed := Termtab.insert_set atom (!exposed)
           else visible := Termtab.insert_set atom (!visible)
         else
           let
             val _ = require (!remaining > 0)
             val _ = remaining := !remaining - 1
             fun inspect operand =
               (normalization work;
                List.app (visit true)
                  (linarithDecomp.expression_atoms operand))
           in
             if direct atom then List.app inspect (#2 (strip_comb atom))
             else require (case translated of
                       NONE => false
                     | SOME opn => is_comb atom andalso
                                   same_const opn (rator atom))
           end)
      val _ = normalization work
      val _ = List.app (visit false) (decomp_atoms question)
      val reached = ref false
      fun contains vars atom = Termtab.defined (!vars) atom
      fun relevant atom =
        (candidate work; contains visible atom orelse contains exposed atom)
      fun hidden atom =
        (candidate work; not (contains visible atom))
      fun select (th,rows) =
        let
          val _ = candidate work
          val _ = normalization work
          val tm = concl th
          (* Keep exclusions between variables. A derived exclusion
             introduces a branch of its own even if the two simpler
             rows already suffice. The native search keeps them all. *)
          fun simple tm =
            case Lib.total boolSyntax.dest_neg tm of
                SOME body =>
                  (case Lib.total boolSyntax.dest_eq body of
                       SOME (a,b) => is_var a andalso is_var b
                     | NONE => true)
              | NONE => true
          val atoms = if simple tm then decomp_atoms tm else []
        in
          if null atoms orelse not (List.all relevant atoms) then rows
          else
            (if List.all hidden atoms then reached := true else ();
             th :: rows)
        end
      val rows = List.foldl select [] context
      val _ = require (!reached orelse isSome translated andalso null rows)
    in rows end

  (* Conversely, a bound on x can follow from an equation about an
     atom containing x. For example, the division algorithm connects
     x DIV k to x. Ask about one such row in isolation; do not merge
     components or admit every equation mentioning x. *)
  fun equation_row work context question x =
    let
      val _ = require (is_var x)
      val _ = normalization work
      val _ = require (case decomp_atoms question of
                           [v] => aconv v x
                         | _ => false)
      fun linked th =
        let
          val _ = candidate work
          fun uses t =
            is_comb t andalso is_comb (rator t) andalso
            (aconv (rand (rator t)) x orelse aconv (rand t) x)
        in
          boolSyntax.is_eq (concl th) andalso
          (normalization work;
           case decomp_atoms (concl th) of
                [t] => uses t andalso not (null (facts_for_with work t))
              | _ => false)
        end
    in
      case List.find linked context of SOME th => [th] | NONE => raise Skip
    end

  fun split_rows work ctxt context tm parts =
    let
      val bridge = reading work (comparisons ()) parts
      val (_,left,right) = parts
      (* Leave a comparison already in the context, even a stricter
         one, to the native search in its original carrier. *)
      fun same_sides th =
        let val row = concl th
        in
          candidate work;
          is_comb row andalso is_comb (rator row) andalso
          aconv (rand row) right andalso aconv (rand (rator row)) left
        end
      val _ = require (isSome bridge orelse not (null context))
      val (opn,change,question) =
        case bridge of
            NONE => (NONE,NONE,tm)
          | SOME (_,opn,on_left,convert) =>
              let
                val _ = require (is_comb (rand (if on_left then left
                                                else right)))
                val _ = normalization work
                val th = convert tm handle HOL_ERR _ => raise Skip
              in (SOME opn,SOME th,boolSyntax.rhs (concl th)) end
      val direct = #has_direct (cached_splitter ctxt) work
      val _ = require (direct (rand question) orelse
                       direct (rand (rator question)))
      val _ = require (not (List.exists same_sides context))
      val rows = local_rows work direct opn context question
    in (rows,change,question) end

  fun prove_rows work ctxt (rows,change,question) =
    let
      val proof =
        case forward_prove_with Supporting work "projected" ctxt
               (map Thm.concl rows) question of
            SOME th => th
          | NONE => raise Skip
      (* Keep the statement proof too. A later context can give the
         very same rows with different external hypotheses. *)
      val raw = case change of
          NONE => proof
        | SOME th => (normalization work; EQ_MP (SYM th) proof)
    in raw end

  fun discharge_rows work rows raw =
    let fun discharge th result =
          (normalization work; discharge_used th result)
    in Lib.rev_itlist discharge rows raw end

  (* A fixed ceiling on the extra search, not an allowance on top of
     the caller's. A local cutoff leaves the native search to answer.
     A caller cutoff must escape: no miss may stand for that question. *)
  fun trial ctxt parent make =
    let
      val budget = case parent of
          NONE => searchBudget.create operand_limits
        | SOME b => searchBudget.child b operand_limits
      val work = budget_work budget
                   (traceUtil.level_of linarithData.tracer ctxt)
      fun attempt check =
        let
          val result = SOME (make work) handle Skip => NONE
        in
          case check () of NONE => result | SOME e => raise e
        end
      fun try () = searchBudget.with_cutoffs budget attempt
    in searchBudget.on_refusal budget (K NONE) try end
in
  fun with_operands remember ctxt parent context tm run =
    if boolSyntax.is_disj tm orelse
       not (is_comb tm andalso is_comb (rator tm)) then run ()
    else
      let val parts as (_,left,right) = linarithDecomp.binary_parts tm
      in
        if not (is_comb left orelse is_comb right) orelse aconv left right
        then run ()
        else
          let
            fun make work =
              let
                val input as (rows,_,_) = split_rows work ctxt context tm parts
                val raw = prove_rows work ctxt input
              in (raw,discharge_rows work rows raw) end
          in
            case trial ctxt parent make of
                SOME (raw,th) => (remember tm raw; th)
              | NONE => run ()
          end
      end

  (* Only after the native decision, including the opposite polarity
     or the solver's direct order test. Use a separate table: learning
     a proof from a quotient must not displace a component proof from
     the dividend, usable later without the quotient. An instance can
     have asked a nested question in another context, so check the
     registry and splits here too. This trial uses only local rows. *)
  fun recover context_of parent context goal =
    let
      val negative = boolSyntax.is_neg goal
      val tm = if negative then rand goal else goal
      val _ = if null context orelse boolSyntax.is_disj tm orelse
                 not (is_comb tm andalso is_comb (rator tm)) then decline ""
              else ()
      val parts as (_,left,right) = linarithDecomp.binary_parts tm
      (* Leave comparisons of variables, even with a unary shift, to
         the native search. It can already have certified a model for
         the whole forest without spending a normalization. *)
      fun simple t = is_var t orelse
        (is_comb t andalso is_const (rator t) andalso is_var (rand t))
      val _ = if not (is_comb left orelse is_comb right) orelse
                 simple left andalso simple right orelse
                 not (negative orelse is_var left orelse is_var right) then
                decline ""
              else ()
      val tables = if isSome parent then operand_budgeted else operand_global
      val ctxt = context_of ()
      val context = reached_by Term.empty_tmset context goal
      val _ = if null context then decline "" else ()
      val table = (!(tables ())) ctxt context
      val previous = Termtab.lookup (!table) goal
      val _ = case previous of SOME NONE => decline "" | _ => ()
      fun make work =
        let
          fun lift th =
            (normalization work; AP_TERM boolSyntax.negation th)
          val input as (rows,_,_) =
            if negative then
              let val (rows,eq,q) = split_rows work ctxt context tm parts
              in (rows,Option.map lift eq,boolSyntax.mk_neg q) end
            else
              let val x = if is_var left then left else right
              in (equation_row work context tm x,NONE,tm) end
          val raw = prove_rows work ctxt input
          fun stated h = List.exists
            (fn th => (candidate work; aconv h (concl th))) rows
          val _ = HOLset.app (fn h => (candidate work; require (stated h)))
                    (Thm.hypset raw)
        in raw end
      fun decide work =
        let
          val raw = case previous of
              SOME th => th
            | NONE => SOME (make work) handle Skip => NONE
          fun replay th =
            let
              val _ = normalization work
              val exact = EQ_MP (ALPHA (concl th) goal) th
              fun used row = (candidate work;
                HOLset.member (Thm.hypset exact,concl row))
            in discharge_rows work (List.filter used context) exact end
        in (raw,Option.map replay raw,!(#limited work)) end
    in
      case trial ctxt parent decide of
          NONE => decline ""
        | SOME (raw,result,limited) =>
            let
              val _ = if limited orelse isSome previous then () else
                let val kept = if Termtab.size (!table) < #capacity cache_size
                               then !table else Termtab.empty
                in table := Termtab.update (goal,raw) kept end
            in case result of SOME th => th | NONE => decline "" end
    end
end

(* The conversion and solver screen queries before calling this. *)
fun cached_with_source source context tm =
  let
    val ctxt = Context.snapshot ()
    val _ = discard_stale_results ctxt
    val envelope = source ()
    val answers = answers_for clear_components (global_answers ()) envelope
    val reached = reached_by (#variables envelope) context tm
  in
    with_envelope clear_components (global_proofs ()) envelope answers reached
      tm
      (fn narrow => fn combined => fn () =>
         let fun run () = EQT_ELIM (cached_prove narrow combined tm)
         in
           if narrow then run ()
           else with_operands remember_global ctxt NONE reached tm run
         end)
  end

(* [cache_check] admits [~tm] exactly when [tm] decomposes: [~tm] is
   not F, and any relation it states is stated by [tm] too. F and a
   double negation can pass the screen without decomposing themselves.
   Neither needs a second question. In particular a term the screen
   rejects needs no negation built for it at all. *)
fun cached_ladder failure fallback prove tm =
  if cache_check tm then
    let
      fun decide ask fail =
        ladder fail tm (attempt ask tm) (fn () =>
          if linarithDecomp.is_relevant tm then
            attempt ask (boolSyntax.mk_neg tm)
          else NONE)
    in decide prove (fn _ => decide fallback failure) end
  else failure tm

fun cached_decide_with failure source context =
  cached_ladder failure (recover Context.snapshot NONE context)
    (cached_with_source source context)

fun CACHED_LINARITH context tm =
  cached_decide_with (hinted_failure "CACHED_LINARITH") global_envelope
    context tm

(* An invocation's simplifier cannot use the unbudgeted result cache as
   its work meter: a cache miss would run an unbudgeted proof.  This
   procedure reconstructs against exactly the component RCACHE passes it
   and charges the supplied budget for search and replay.  Dynamic
   [arith] facts enter the cache's context before component selection.
   Every term has passed the reducer's or solver's screen. *)
fun budgeted_context_prove ctxt budget limited context tm =
  let
    val work = budget_work budget (traceUtil.level_of linarithData.tracer ctxt)
  in context_prove work ctxt limited context tm end

(* A failed arithmetic question may be offered many times as the context
   grows, and again by every invocation that meets it: the reducer and
   the solver of one invocation, and each later invocation on the same
   goal.  RCACHE partitions that context by arithmetic variables and
   remembers which components cannot prove the question.  Its table is
   per thread, as the static procedure's is, and so are the answers
   under each envelope: a theorem or a declined search answers its
   question under that context whichever invocation asked it.  Only a
   miss does work, under the asking invocation's budget.  Applicability
   gates input-context charges, and a limit or interrupt is rethrown
   even when RCACHE's ordinary failed-conversion path catches the
   exception; the table is cleared then, since RCACHE has recorded the
   interrupted question as a failure.  An interrupt can also arrive in
   RCACHE's own work, where no exception is deferred; it is no declined
   question either. *)
(* The table answers under the registries and the [arith_split] table
   its entries were proved under, as the static procedure's does. *)
(* Even another carrier can supply facts about natural-number
   variables. Require every extension to have explicitly ruled this
   out, and recheck that condition with the cache key. *)
val refresh_budgeted =
  memoUtil.per_thread_function (fn () =>
    linarithData.memo_with_splits
      (fn splits =>
         (clear_budgeted_caches ();
          null splits andalso
          linarithData.order_neutral_extensions linarithNum.instance)))

(* Only for bounded, pure checks. Nothing from a missed check escapes,
   including a refusal that would mask the native search's answer. *)
fun pure_probe budget attempt =
  let
    exception Short
    val restore = searchBudget.checkpoint budget
    fun pay kind n =
      if searchBudget.reserve budget kind n = n then () else raise Short
  in
    case (attempt pay handle Short => NONE) of
        NONE => (restore (); NONE)
      | result => result
  end

(* Admit both trees, including repeated images and every leaf type.
   Ground types rule out expanding type substitutions. For each distinct
   pattern variable reserve the weight of all variable occurrences for
   each of match_term's lookup, INST's map build and its lookups. *)
fun admitted_match probe pay pat tm =
  let
    exception Skip
    fun used () = #candidates (searchBudget.usage probe)
    val variables = ref []
    val weight = ref 0
    fun ground ty =
      let
        val _ = pay 1
        val _ = if Type.is_vartype ty then raise Skip else ()
        val {Thy,Tyop,Args} = Type.dest_thy_type ty
      in pay (size Thy); pay (size Tyop); List.app ground Args end
    fun admit pattern t =
      (pay 1;
       if is_comb t then (admit pattern (rator t); admit pattern (rand t))
       else if is_const t then
         let val {Name,Thy,Ty} = dest_thy_const t
         in pay (size Name); pay (size Thy); ground Ty end
       else if is_var t then
         let
           val start = used ()
           val (name,ty) = dest_var t
           val _ = pay (size name)
           val _ = ground ty
           val cost = used () - start
           fun same v = (pay cost; aconv v t)
         in
           if not pattern then ()
           else (weight := !weight + cost;
                 if List.exists same (!variables) then ()
                 else variables := t :: !variables)
         end
       else raise Skip)
    fun reserve _ = (pay (!weight); pay (!weight); pay (!weight))
    fun match () =
      (case Term.match_term pat tm of
           (sub, []) => SOME sub
         | _ => NONE)
      handle HOL_ERR _ => NONE
  in
    (admit true pat;
     if null (!variables) then NONE
     else (admit false tm; List.app reserve (!variables); match ()))
    handle Skip => NONE
  end

(* Simplification can expose consecutive instances of the same law.
   Keep one raw unconditional theorem before discharge. A native search
   buys one probe costing at most that search's candidates. A hit never
   buys another probe, and no proof or cache write precedes commitment. *)
fun component_search ctxt budget =
  let
    val last = ref NONE
    val run = budgeted_context_prove ctxt budget
    fun candidates () = #candidates (searchBudget.usage budget)
    fun search limited tm =
      let
        val epoch = !(budgeted_epoch ())
        val start = candidates ()
        val result as (th, _) = run limited [] tm
        val spent = candidates () - start
      in
        if spent > 0 andalso HOLset.isEmpty (Thm.hypset th) andalso
           (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
        then last := SOME (epoch, spent, th) else ();
        result
      end
    fun reuse (epoch, spent, th) tm =
      if epoch <> !(budgeted_epoch ()) orelse
         not (searchBudget.available budget searchBudget.Application andalso
              searchBudget.available budget searchBudget.Normalization)
      then NONE
      else
        let
          val probe = searchBudget.child budget
            {candidates = SOME spent, applications = NONE,
             normalization = NONE}
          fun attempt pay =
            case admitted_match probe (pay searchBudget.Candidate)
                   (concl th) tm of
                NONE => NONE
              | result =>
                  (pay searchBudget.Application 1;
                   pay searchBudget.Normalization 1;
                   result)
        in
          case pure_probe probe attempt of
              NONE => NONE
            | SOME sub =>
                let val proof = Thm.INST sub th
                in SOME (proof, EQT_INTRO proof) end
        end
  in
    fn enabled => fn limited => fn context => fn tm =>
      if not enabled orelse not (null context) then run limited context tm
      else
        case !last of
            NONE => search limited tm
          | SOME entry =>
              (last := NONE;
               case reuse entry tm of
                   NONE => search limited tm
                 | SOME result => result)
  end

fun memo_budgeted_with_arith ctxt budget =
  let
    val deferred = ref (NONE : exn option)
    (* ctxt is fixed for the installation, so its [arith] table is too. *)
    val facts = linarithData.arith_facts_of ctxt
    val search = component_search ctxt budget
    fun charge () = searchBudget.charge budget searchBudget.Candidate
    (* RCACHE partitions the admitted rows and conses each component
       backwards. Check in admission order, once per component. The
       question (or F) by itself has already passed the forest test. *)
    fun component_model NONE _ _ = false
      | component_model (SOME forest) context tm =
      let
        fun check pay =
          let
            fun charge () = pay searchBudget.Candidate 1
            fun add (th, acc) = (charge (); th :: acc)
            val rows = List.foldl add [] context
          in
            if forest charge rows tm then SOME ()
            else NONE
          end
      in null context orelse isSome (pure_probe budget check) end
    fun conversion enabled separate limited context tm =
      (case !deferred of
           SOME error => raise error
         | NONE =>
             if component_model separate context tm then decline ""
             else search enabled limited context tm)
      handle Declined _ => decline ""
           | error => (deferred := SOME error; raise error)
    fun cached conversion narrow combined tm =
      let val outer = Option.join (ThreadLocal.get budgeted_conversion)
      in
        Portable.finally
          (fn () => ThreadLocal.set (budgeted_conversion, outer))
          (fn () =>
             (ThreadLocal.set (budgeted_conversion, SOME conversion);
              budgeted_cached narrow combined tm)) ()
      end
    (* Both the solver and the reducer screen the query before asking. *)
    fun ask context tm =
      let
        val numeric = refresh_budgeted ctxt
        val envelope = arith_envelope facts
        val answers =
          answers_for clear_budgeted_components (budgeted_answers ()) envelope
        val reached = reached_by (#variables envelope) context tm
        fun prove solve narrow combined () =
          let
            val _ = deferred := NONE
            val equation =
              cached solve narrow combined tm
              handle Portable.Interrupt =>
                       (clear_budgeted_components ();
                        raise Portable.Interrupt)
                   | error =>
                       (case !deferred of
                            SOME original =>
                              (clear_budgeted_components ();
                               raise original)
                          | NONE => decline "")
          in
            case !deferred of
                SOME original =>
                  (clear_budgeted_components (); raise original)
              | NONE => EQT_ELIM equation
          end
        (* The admitted context is already being scanned. If it has a
           model falsifying the question, every component can decline,
           including those checked just for contradiction. Keep RCACHE's
           ordinary lookup and recording of these negative answers. *)
        fun prepare narrow combined =
          let
            (* With supplied facts the question's component may be a
               forest even if the whole context isn't. Still search
               other components for a contradiction, including any
               contributed by the supplied facts themselves. *)
            fun admit () = List.app (fn _ => charge ()) combined
            val (model, separate) =
              if not numeric then (charge (); admit (); (false, NONE))
              else if null (#source_facts envelope) then
                (* An unrelated proposition can spoil the whole-context
                   test. For F, try each component on its own, but leave
                   reflexive rows to native search: it can discard them
                   for less than the cost of checking each copy again. *)
                if linarithNum.shifted_forest {growing=false}
                     charge combined tm then (true, NONE)
                else if aconv tm boolSyntax.F then
                  (false, SOME (linarithNum.shifted_forest {growing=true}))
                else (false, NONE)
              else if (admit (); linarithNum.order_forest charge [] tm) then
                (false, SOME linarithNum.order_forest)
              else (false, NONE)
            val solve = conversion numeric separate
          in
            if model then prove decline_component narrow combined
            else if narrow then prove solve narrow combined
            else fn () =>
              with_operands remember_budgeted ctxt (SOME budget) reached tm
                (prove solve narrow combined)
          end
      in
        (* A remembered answer does no work, so it charges none. *)
        with_envelope clear_budgeted_components (budgeted_proofs ()) envelope
          answers reached tm prepare
      end
  in
    ask
  end

(* Keep the facts of a fixed arithmetic procedure with its initial
   context. Its name alone cannot identify the procedure or its facts.
   The context can be carried over to a different reducer, so require
   both operations to be those that go with this initial context. *)
exception FixedFacts of thm list * Traverse.plain_reducer * exn

fun reducer_facts (Traverse.REDUCER
      {initial=FixedFacts (facts, original, _),addcontext,apply,...}) =
      if Portable.pointer_eq (apply,#apply original) andalso
         Portable.pointer_eq (addcontext,#addcontext original) then SOME facts
      else NONE
  | reducer_facts _ = NONE

(* A reducer deciding each term by conv applied to the admissible
   context. *)
fun linarith_reducer facts conv =
  let
    exception CTXT of thm list
    fun get_context (FixedFacts (_,_,context)) = get_context context
      | get_context e = (raise e) handle CTXT value => value
    fun addcontext (context, newtheorems) =
      let
        val admitted =
          List.filter admissible
            (List.concat (map CONJUNCTS newtheorems))
        val next = CTXT (admitted @ get_context context)
      in
        case context of
            FixedFacts (given,original,_) => FixedFacts (given,original,next)
          | _ => next
      end
    val original : Traverse.plain_reducer =
      {name = SOME "LINARITH_DP",
       addcontext = addcontext,
       apply = fn args => conv (get_context (#context args)),
       initial = CTXT []}
  in
    case facts of
        NONE => Traverse.REDUCER original
      | SOME given => Traverse.REDUCER
          {name = #name original, apply = #apply original,
           addcontext = #addcontext original,
           initial = FixedFacts (given,original,#initial original)}
  end

val linarith_fragment_name = "LINARITH"
val linarith_solver_name = "lin_arith"

fun LINARITH_ss_by reducer =
  simpLib.named_merge_ss linarith_fragment_name
    [simpLib.SSFRAG
       {name = SOME "LINARITH_DP",
        convs = [], rewrs = [], congs = [], filter = NONE,
        ac = [], dprocs = [reducer]}]

fun LINARITH_REDUCER_BUDGETED ctxt budget =
  let val prove = memo_budgeted_with_arith ctxt budget
  in
    linarith_reducer NONE (fn context =>
      cached_ladder reducer_failure (recover (K ctxt) (SOME budget) context)
        (prove context))
  end

fun LINARITH_ss_budgeted ctxt budget =
  LINARITH_ss_by (LINARITH_REDUCER_BUDGETED ctxt budget)

val LINARITH_REDUCER =
  linarith_reducer (SOME [])
    (cached_decide_with reducer_failure global_envelope)

val LINARITH_ss = LINARITH_ss_by LINARITH_REDUCER

fun LINARITH_ss_with facts =
  LINARITH_ss_by
    (linarith_reducer (SOME facts)
       (cached_decide_with reducer_failure (fixed_envelope facts)))

(* The context the solver searches, and whether it could refute F at
   all.

   The context is the simplifier's context theorems split into
   conjuncts, keeping the facts among them (context_fact).  Traverse
   gives the solver the theorems the invocation was given as well as
   the assumptions in force.  A rule is no fact the search can use:
   searching every one made each side condition's search grow with
   rewrites that never fire, and a rule that is no arithmetic would
   make the context look refutable and send every other condition
   through a contradiction search.  A given instance such as
   |- 0 < FACT n is kept, so the solver reads more than Isabelle's,
   which reads the premises alone (fast_lin_arith.ML:727,
   Simplifier.prems_of).

   Every row the procedure builds comes from a premise it can
   decompose, and the nonnegativity rows come from the atoms of those
   premises, so a context with no arithmetic in it yields no rows and
   refutes nothing.  The test is shell_relevant, the one the search
   itself filters assumptions by; it over-approximates what the
   procedure can use -- any boolean equation, any term with a subterm
   at a registered type -- so what it declines is declined for cause.

   Both are remembered because a no is the expensive answer (every
   context theorem walked, every subterm's type looked up), and
   Traverse offers the solver every side condition of every conditional
   rewrite against the same region context.  The key is the context,
   compared element-wise by pointer -- it is no equality type, so this
   is keyed_memo -- so the list final_solver_tac freshly conses out of
   reducer_context @ solver_context still hits.  A single entry
   suffices, since the context does not move between the side
   conditions of one region.  The registry generation is in the key
   too, because shell_relevant reads the registry.  The fact list is
   returned as stored, so a hit hands the search the same list and its
   caches keyed on that list hit too. *)
fun compound tm =
  let
    val body = if boolSyntax.is_neg tm then rand tm else tm
    fun binary t = is_comb t andalso is_comb (rator t)
  in
    binary body andalso not (boolSyntax.is_eq body) andalso
    (binary (rand body) orelse binary (rand (rator body)))
  end

val solver_facts =
  memo_facts
    (fn theorems =>
      let
        val facts =
          List.filter context_fact
            (List.concat (map CONJUNCTS theorems))
      in
        (facts, List.exists (shell_relevant o Thm.concl) facts,
         List.exists (compound o Thm.concl) facts)
      end)

(* Negating two alternative bounds supplies two rows in one system.
   Do this only for the solver's question, not every disjunction the
   reducer visits. Do not join arbitrarily many independent components. *)
fun arithmetic_alternatives tm =
  boolSyntax.is_disj tm andalso
  linarithDecomp.is_relevant (rand (rator tm)) andalso
  linarithDecomp.is_relevant (rand tm)

(* A bottom-up order test has normal operands. Ask for a certificate
   without simplifying them again or splitting on the operators. A
   different use of the same search is a last try for an ordinary
   order or contradiction: an atom fact, e.g. the division algorithm,
   may connect two rows the component cache sees as independent. *)
local
  val law = Drule.SPEC_ALL linarithSeedTheory.FlatOrder_def
  val marker = rator (boolSyntax.lhs (concl law))
  val unfold_order = Conv.REWR_CONV law
  fun is_order_test tm = is_comb tm andalso same_const (rator tm) marker

  fun order tm =
    case linarithDecomp.decomp tm of
        SOME (row as linarithSolve.Decomp {rel,...}) =>
          if rel = linarithSolve.REL_LE orelse rel = linarithSolve.REL_LT
          then SOME row else NONE
      | NONE => NONE

  fun checked work tm =
    (candidate work; normalization work; order tm)
  fun atoms work (linarithSolve.Decomp {lhs,rhs,...}) =
    let fun atom (t,_) = (candidate work; t)
    in map atom lhs @ map atom rhs end

  (* Index rows by their atoms. In particular do not put unrelated
     bounds in every coefficient matrix for a nested min/max. For a
     contradiction try each augmented component once. *)
  fun connected work rows =
    let
      fun enter ((th,vars),index) =
        let val entry = (ref false,th,vars)
            fun add (v,tab) =
              (candidate work;
               Termtab.map_default (v,[]) (fn es => entry::es) tab)
        in List.foldl add index vars end
      val index = List.foldl enter Termtab.empty rows
      val seen = ref Termtab.empty
      fun visit (v,found) =
        if (candidate work; Termtab.defined (!seen) v) then found
        else
          (seen := Termtab.insert_set v (!seen);
           List.foldl collect found
             (getOpt (Termtab.lookup index v,[])))
      and collect ((used,th,vars),found) =
        if (candidate work; !used) then found
        else (used := true; List.foldl visit (th::found) vars)
    in List.foldl visit [] end

  fun search work context_of marked facts question =
    let
      val refute = not marked andalso aconv question boolSyntax.F
      val goal_row = if refute then NONE else checked work question
      val roots = case goal_row of
          SOME row => atoms work row
        | NONE => if refute then [] else decline ""
      fun possible () =
        let
          fun nonnegative t =
            (candidate work; normalization work;
             linarithDecomp.is_nonnegative t)
        in
          linarithDecomp.constant_difference (valOf goal_row) orelse
          List.exists nonnegative roots
        end
      fun usable th =
        if (candidate work; boolSyntax.is_eq (concl th)) then NONE
        else Option.map (fn row => (th,atoms work row))
               (checked work (concl th))
      val orders = List.mapPartial usable facts
      val extra =
        if marked then []
        else
          let
            val (_,_,added) = augmentation_round_with work
              Termtab.empty Termtab.empty (question::map (concl o #1) orders)
            fun link th =
              (normalization work;
               case linarithDecomp.decomp (concl th) of
                   SOME row => SOME (th,atoms work row)
                 | NONE => NONE)
          in if null added then decline "" else List.mapPartial link added end
      val select = connected work (orders @ extra)
      fun prove vars =
        let
          val rows = select vars
          val _ = if null rows andalso (refute orelse not (possible ()))
                  then decline "" else ()
          val goal = (map concl rows,question)
          val _ = application work
        in
          case linarithSolve.finish
                 (refutation_with false work default_config goal) of
              NONE => decline ""
            | SOME tac =>
                let
                  val _ = normalization work
                  val (_,validate) = tac goal (context_of ())
                  val _ = normalization work
                  fun discharge (th,_) result =
                    (candidate work; normalization work;
                     discharge_used th result)
                in Lib.rev_itlist discharge extra (validate []) end
        end
    in
      if not refute then prove roots
      else case Lib.get_first (attempt prove o #2) extra of
          SOME th => th
        | NONE => decline ""
    end

  (* Replay against today's proofs of the rows. A conditional source
     must not displace a local proof just because a different source
     is needed too. *)
  fun apply_rows work context fixed raw =
    let
      fun discharge th result =
        if (candidate work; HOLset.member (Thm.hypset result,concl th)) then
          (normalization work; Drule.PROVE_HYP th result)
        else result
      val apply_local = Lib.rev_itlist discharge context
      val th = apply_local raw
    in
      if null fixed orelse HOLset.isEmpty (Thm.hypset th) then th
      else
        let
          fun add (row,hs) = (candidate work; HOLset.union (Thm.hypset row,hs))
          val support = List.foldl add Term.empty_tmset context
          fun needed row result =
            if (candidate work; HOLset.member (support,concl row))
            then result else discharge row result
        in apply_local (Lib.rev_itlist needed fixed th) end
    end

  (* When the native answer uses extra hypotheses, even a failed
     attempt to replace it must leave that answer available. *)
  fun optional_limits b =
    let
      fun cap kind bound =
        case searchBudget.remaining b kind of
            NONE => bound
          | SOME n => SOME (Int.min (n,valOf bound))
    in
      {candidates = cap searchBudget.Candidate (#candidates operand_limits),
       applications = cap searchBudget.Application
                        (#applications operand_limits),
       normalization = cap searchBudget.Normalization
                         (#normalization operand_limits)}
    end

  fun direct_order context_of parent source optional context tm =
    let
      val marked = is_order_test tm
      val question = if marked then rand tm else tm
      val fixed = if optional then [] else source ()
      val tables =
        if isSome parent then direct_budgeted () else direct_global ()
      val table = (!tables) (linarithData.generation (),context,fixed)
      val budget = case parent of
          NONE => searchBudget.create operand_limits
        | SOME b => searchBudget.child b
                      (if optional then optional_limits b else operand_limits)
      val work = budget_work budget traceUtil.silent
      fun compute () =
        let val find = search work context_of marked
        in
          case attempt (find context) question of
              SOME th => SOME (false,th)
            | NONE =>
                if null fixed then NONE
                else Option.map (fn th => (true,th))
                       (attempt (find (fixed @ context)) question)
        end
      fun replay (both,raw) =
        let
          val sources = if both then fixed else []
          val proof = apply_rows work context sources raw
          val _ = normalization work
        in
          if marked then EQ_MP (SYM (unfold_order tm)) proof
          else EQ_MP (ALPHA (concl proof) tm) proof
        end
      fun cold check =
        let
          val raw = compute ()
          val answer = Option.map replay raw
          val _ = case check () of NONE => () | SOME e => raise e
          val kept = if Termtab.size (!table) < #capacity cache_size
                     then !table else Termtab.empty
        in table := Termtab.update (tm,raw) kept; answer end
      fun run () =
        case Termtab.lookup (!table) tm of
            SOME result => Option.map replay result
          | NONE => searchBudget.with_cutoffs budget cold
    in
      case searchBudget.on_refusal budget (K NONE) run of
          SOME th => th
        | NONE => decline ""
    end
in
(* Mirrors Isabelle's solver setup at lin_arith.ML:949.  Arithmetic side
   conditions share the reducer's cache. Only the provability of the
   condition is asked: a solver has no use for
   the |- tm = F the reducer's second rung would go looking for.

   For other conditions (MEM x l, P y, an equation at an unregistered
   type) try only a contradictory context. Try that route first for
   alternatives too: it can give a local proof where joining components
   uses a fixed fact with extra hypotheses or exceeds the disequality
   limit. Ask for F
   (which cache_check admits, so through the cache) and apply CONTR,
   but only of a context solver_facts says could answer.

   solver_facts looks at the simplifier's context alone, not the
   [arith] table the refutation would also see.  The table's facts hold
   together, so they refute nothing without a context theorem that
   carries arithmetic; counting the table would make the guard true in
   every session that declares a single [arith] fact, and send every
   non-arithmetic side condition through a contradiction search that
   cannot succeed. *)
fun linarith_solver_core test fallback prove : Traverse.ssolver =
  {name = linarith_solver_name,
   solve = fn {context_thms, ...} => fn tm =>
     let
       val (context,refutable,has_compound) = solver_facts context_thms
       fun relevant () =
         if aconv tm boolSyntax.F then has_compound
         else compound tm andalso isSome (order tm)
       fun native () =
         case attempt (prove context) tm of
             NONE => if relevant () then test false context tm else decline ""
           | SOME th =>
               if null context orelse HOLset.isEmpty (Thm.hypset th) orelse
                  not (relevant ()) orelse
                  memoUtil.within_hypotheses context th then th
               else test true context tm handle Declined _ => th
       fun contradiction () =
         if refutable then CONTR tm (prove context boolSyntax.F)
         else raise ERR linarith_solver_name "no arithmetic in the context"
     in
       (if is_order_test tm then test false context tm
        else if cache_check tm then
          (native () handle Declined _ => fallback context tm)
        else if arithmetic_alternatives tm then
          if refutable then
            (contradiction () handle Declined _ => prove context tm)
          else prove context tm
        else contradiction ())
       handle Declined _ => raise ERR linarith_solver_name search_failed
     end}

fun linarith_solver_from source =
  linarith_solver_core
    (direct_order Context.snapshot NONE
       (fn () => #source_facts (source ())))
    (recover Context.snapshot NONE)
    (cached_with_source source)

fun linarith_solver_with_facts facts =
  linarith_solver_from (fixed_envelope facts)

val linarith_solver = linarith_solver_from global_envelope

fun linarith_solver_budgeted ctxt budget =
  let
    val facts = linarithData.arith_facts_of ctxt
  in
    linarith_solver_core
      (direct_order (K ctxt) (SOME budget)
         (fn () => #source_facts (arith_envelope facts)))
      (recover (K ctxt) (SOME budget))
      (memo_budgeted_with_arith ctxt budget)
  end

end

(* num is registered here, not at the foot of linarithNum the way the
   int, real and rat instances register themselves.  Those live in
   instances/, which a client loads by naming the structure it wants, so
   the load is that client's request for the carrier; num is the carrier
   this library ships with and has to be there for everyone who opens
   it. *)
val _ = linarithData.register_instance_with
          {reductions=[],comparisons=[]} linarithNum.instance

end
