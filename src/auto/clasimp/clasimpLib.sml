structure clasimpLib :> clasimpLib =
struct

structure ThreadLocal = memoUtil.Local

open Abbrev HolKernel

val ERR = mk_HOL_ERR "clasimpLib"

(* Load-time congruence proofs run before a theory is selected, so they
   cannot use TAC_PROOF's ambient-theory guard. *)
fun prove (term, tactic) =
  case tactic ([], term) (Context.snapshot()) of
      ([], validation) => validation []
    | _ => raise ERR "prove" "load-time proof left goals"

val tracer =
  traceUtil.create
    {group = "clasimp", max = 3,
     emit = fn m => Feedback.HOL_MESG ("Clasimp: " ^ m)}

val safe_solver =
  let
    val {name,solve} =
      simpLib.mk_tactic_solver
        ("clasimp safe",
         Tactical.FIRST
           [Tactical.FIRST_ASSUM Tactic.ACCEPT_TAC,
            Tactic.REFL_TAC,
            Tactic.ACCEPT_TAC boolTheory.TRUTH,
            Tactical.FIRST_ASSUM Tactic.CONTR_TAC])
    (* Avoid setting up a tactic proof (including rendering a diagnostic
       outside a theory) for every miss. Leave the choice of proof and
       discharge of context hypotheses to the original solver. *)
    fun applicable (ctxt as {context_thms,...} : Traverse.simp_prover_ctxt) w =
      if aconv w boolSyntax.T orelse
         (boolSyntax.is_eq w andalso
          aconv (boolSyntax.lhs w) (boolSyntax.rhs w)) orelse
         List.exists (fn th => aconv (concl th) w orelse
                               aconv (concl th) boolSyntax.F) context_thms
      then solve ctxt w
      else raise ERR "safe_solver" "no applicable rule"
  in
    {name = name, solve = applicable}
  end

(* A rewrite whose condition carries a variable its left-hand side does
   not determine reaches the traversal with that variable existentially
   closed: [QUANTIFY_CONDITIONS] is what HOL4 has where Isabelle leaves
   a schematic in the condition.  [EVERY2_LENGTH] is the shape --
   [LIST_REL P l1 l2 ==> LENGTH l1 = LENGTH l2] prepares to
   [(?P. LIST_REL P l1 l2) ==> (LENGTH l1 = LENGTH l2 <=> T)] -- and
   Isabelle discharges the condition of its own [list_all2_lengthD] by
   assumption, the unifier reading the relation off the assumption the
   schematic meets.  The existential is what is left of that unification
   here, and nothing above answers it: the assumption is in the context,
   and the condition asks for the witness the assumption names.

   So this pass names it: the condition is matched against the context
   assumptions with the goal's own variables held fixed, and the
   witnesses the match reads off discharge the existential.  A rewrite
   with more than one premise arrives as one existential over their
   conjunction, so the conjuncts are matched in turn under what the
   earlier ones have named.  A match against an assumption already in
   the context is Isabelle's [assume_tac] step, not a search.

   It is the subgoaler, not a solver, because the subgoaler is the one
   slot only a side condition reaches: the traversal simplifies a
   condition through it and offers what survives to the solvers, while
   the solvers are also what a simplification tactic tries on the goal
   itself.  An existential goal is not a condition a rewrite left open,
   and simplification does not prove one in Isabelle either.  The
   subgoaler runs the traversal's own recursion first and looks only at
   what that leaves. *)

(* Conditions arrive as an existential closure of the rule premises.
   A simpset can move that closure into the conjunction. Pull it back
   out before matching so the same assumptions still name the witnesses.
   The rewrites apply only at a conjunction with a quantified operand, so
   a condition without one is left as it is rather than offered them at
   every subterm. *)
local
  val pull =
    Conv.QCONV (Conv.TOP_DEPTH_CONV (Conv.FIRST_CONV
      (map (Conv.HO_REWR_CONV o Drule.SPEC_ALL o Conv.GSYM)
        [boolTheory.LEFT_EXISTS_AND_THM, boolTheory.RIGHT_EXISTS_AND_THM])))
  fun quantified term =
    Term.is_comb term andalso
    Term.same_const (Term.rator term) boolSyntax.existential
  fun pullable term =
    boolSyntax.is_conj term andalso
    (quantified (boolSyntax.lhand term) orelse
     quantified (Term.rand term))
in
  fun pull_existentials term =
    if Lib.can (HolKernel.find_term pullable) term then pull term
    else Thm.REFL term
end

fun has_witness_quantifier root =
  let
    fun next [] eta_short =
          (* The conversion may recognize an eta-short predicate
             application. Preserve the original whole-term guard once. *)
          eta_short andalso
          Lib.can (HolKernel.find_term boolSyntax.is_exists) root
      | next (term :: rest) eta_short = reachable term rest eta_short
    and reachable term rest eta_short =
      if not (Term.is_comb term) then next rest eta_short
      else
        let val (operator, operand) = Term.dest_comb term
        in
          if Term.same_const operator boolSyntax.existential then
            Term.is_abs operand orelse next rest true
          else if Term.is_comb operator andalso
                  Term.same_const (Term.rator operator)
                    boolSyntax.conjunction then
            reachable (Term.rand operator) (operand :: rest) eta_short
          else
            next rest eta_short
        end
  in
    reachable root [] false
  end

(* The witness of an existential [term] that the context names: see
   [witness_subgoaler_with] below.  [{provable, prove}], given, proves a
   conjunct that no context theorem states, if it is [provable], once the
   others have named its witnesses. *)
fun contextual_witness charge =
  let
    (* The witnesses are named by matching the conditions against the
       context.  Conditions that share one have to agree on it, which is
       how the rewrite's premises determine one another in Isabelle's
       unifier too.  Each condition is matched once, on its own, and the
       search then only compares what the matches name. *)
    fun value (instance : (term, term) subst) variable =
      case List.find (fn {redex, ...} => Term.aconv redex variable)
             instance of
          SOME {residue, ...} => residue
        | NONE => variable
    fun named (instance : (term, term) subst) variable =
      List.exists (fn {redex, ...} => Term.aconv redex variable) instance
    fun condition_matches vars fixed fixed_types assumptions condition =
      let
        fun match assumption =
          (charge searchBudget.Candidate;
           Option.map #1
             (Lib.total (Term.match_terml fixed_types fixed condition)
                assumption))
      in
        {condition = condition,
         names = List.filter (fn v => Term.free_in v condition) vars,
         matches =
           Susp.delay (fn () => List.mapPartial match assumptions)}
      end
    type prover = {provable : term -> bool, prove : term -> thm option}
    type matched_condition =
      {condition : term, names : term list,
       matches : (term, term) subst list Susp.susp}
    (* Whether a search from here can succeed depends on the instance
       only through the witnesses that the conditions still to match, or
       still to prove, name.  A state that failed once fails again, so
       the search does not revisit it.  This keeps a chain of conditions,
       each meeting many context theorems, from searching every
       combination of them. *)
    fun remembering_failures () =
      let
        val failed = ref (HOLset.empty
          (Lib.pair_compare
             (Lib.list_compare Int.compare, Lib.list_compare Term.compare)))
      in
        fn (state, search) =>
          if HOLset.member (!failed, state) then NONE
          else
            case search () of
                NONE => (failed := HOLset.add (!failed, state); NONE)
              | found => found
      end
    fun values instance (conditions : matched_condition list) =
      map (value instance) (List.concat (map #names conditions))
    fun extend instance matching =
      let
        fun agrees {redex, residue} =
          let val current = value instance redex
          in
            Term.aconv current redex orelse Term.aconv current residue
          end
        val _ = charge searchBudget.Candidate
      in
        if List.all agrees matching then
          SOME (List.filter (not o named instance o #redex) matching @
                instance)
        else NONE
      end
    (* The conditions, each with those of its matches that name only what
       the others allow, cut once from the first condition to the last and
       once back; NONE if one has no match left.  Those whose witnesses are
       named already come first, so that a match that does not fit is met
       early. *)
    fun cut_to_agree (conditions : matched_condition list) =
      let
        exception Unmatched
        fun allowed domains matching =
          (charge searchBudget.Candidate;
           List.all
             (fn {redex, residue} =>
                case Binarymap.peek (domains, redex) of
                    NONE => true
                  | SOME domain => HOLset.member (domain, residue))
             matching)
        fun cut ({condition, names, matches} : matched_condition,
                 (domains, done)) =
          case List.filter (allowed domains) (Susp.force matches) of
              [] => raise Unmatched
            | kept =>
                (List.foldl
                   (fn (name, domains) =>
                      Binarymap.insert (domains, name,
                        HOLset.fromList Term.compare
                          (map (fn matching => value matching name) kept)))
                   domains names,
                 {condition = condition, names = names,
                  matches = Susp.delay (fn () => kept)} :: done)
        fun unnamed known ({names, ...} : matched_condition) =
          List.filter (fn name => not (Lib.op_mem Term.aconv name known))
            names
        fun ordered _ [] = []
          | ordered known (first :: rest) =
              let
                fun fewer (condition, (best, others)) =
                  if length (unnamed known condition) <
                     length (unnamed known best)
                  then (condition, best :: others)
                  else (best, condition :: others)
                val (next, others) = List.foldl fewer (first, []) rest
              in
                next :: ordered (unnamed known next @ known) (List.rev others)
              end
        val (domains, backward) =
          List.foldl cut (Binarymap.mkDict Term.compare, []) conditions
        val (_, forward) = List.foldl cut (domains, []) backward
      in
        SOME (ordered [] forward)
      end
      handle Unmatched => NONE
    (* Every condition is a context theorem. *)
    fun name_all conditions =
      let
        val once = remembering_failures ()
        fun search [] instance = SOME instance
          | search (({matches, ...} : matched_condition) :: rest) instance =
              let
                fun attempt [] = NONE
                  | attempt (matching :: others) =
                      case extend instance matching of
                          NONE => attempt others
                        | SOME next =>
                            (case once
                                    (([length rest], values next rest),
                                     fn () => search rest next) of
                                 NONE => attempt others
                               | found => found)
              in
                attempt (Susp.force matches)
              end
      in
        Option.mapPartial (fn conditions => search conditions [])
          (cut_to_agree conditions)
      end
    (* A condition that is [provable] and that no context theorem states is
       left to [prove], as soon as the others have named its witnesses. *)
    fun search_and_prove ({provable, prove} : prover)
          (conditions : matched_condition list) =
      let
        fun unmatched ({matches, ...} : matched_condition) =
          null (Susp.force matches)
        val hopeless =
          (* A conjunct about no witness was simplified with the rest of
             the condition already, and is not true there. *)
          List.exists
            (fn condition => null (#names condition) andalso
                             unmatched condition)
            conditions orelse
          let val matched = List.filter (not o unmatched) conditions
          in
            List.exists
              (List.exists (fn name =>
                 not (List.exists (Lib.op_mem Term.aconv name o #names)
                        matched)) o #names)
              conditions
          end
        val once = remembering_failures ()
        (* The ones now named, proved, and the ones that wait. *)
        fun prove_named instance waiting done =
          let
            val (ready, waiting) =
              List.partition
                (List.all (named instance) o #names o #2) waiting
            fun establish [] done = SOME (waiting, done)
              | establish ((_, {condition, ...} : matched_condition) :: rest)
                    done =
                  case prove (Term.subst instance condition) of
                      SOME theorem => establish rest (theorem :: done)
                    | NONE => NONE
          in
            establish ready done
          end
        fun search conditions instance waiting done =
          case prove_named instance waiting done of
              NONE => NONE
            | SOME (waiting, done) =>
                once
                  ((length conditions :: map #1 waiting,
                    values instance (map #2 waiting @ conditions)),
                   fn () => search_from conditions instance waiting done)
        and search_from [] instance waiting done =
              if null waiting then SOME (instance, done) else NONE
          | search_from (condition :: rest) instance waiting done =
              let
                fun attempt [] matched =
                      if matched orelse not (provable (#condition condition))
                      then NONE
                      else
                        search rest instance
                          (waiting @ [(length rest, condition)]) done
                  | attempt (matching :: others) matched =
                      case extend instance matching of
                          NONE => attempt others matched
                        | SOME next =>
                            (case search rest next waiting done of
                                 NONE => attempt others true
                               | found => found)
              in
                attempt (Susp.force (#matches condition)) false
              end
      in
        if hopeless then NONE else search conditions [] [] []
      end
    fun name_and_prove (prover : prover) (conditions : matched_condition list) =
      let
        val (provable, stated) =
          List.partition (#provable prover o #condition) conditions
      in
        Option.mapPartial (search_and_prove prover)
          (Option.map (fn stated => stated @ provable) (cut_to_agree stated))
      end
    (* [prove] is the traversal, given only when a condition no context
       theorem names may be proved by simplification once the others have
       named its witnesses: map_inj_on's [?f. MAP f xs = MAP f ys /\
       inj_on f (set xs UNION set ys)] meets its injectivity in the
       context, and the list equation it then states at that [f] is
       sorted_distinct_set_unique's to prove.  Isabelle's solver gets there
       from the other end, instantiating [?f] by unification while it
       proves the first condition; either way each condition is proved
       at the instance the others agree on. *)
    fun prove_witness prover context_thms term =
      let
        val pulled_thm = pull_existentials term
        val pulled = boolSyntax.rhs (Thm.concl pulled_thm)
        (* The rule's own names for its witnesses are renamed apart from
           the goal's variables: a witness the context names by a goal
           variable of the same name would otherwise match as itself and
           stay a witness still to be named. *)
        val (bound, bound_body) = boolSyntax.strip_exists pulled
        val (vars, _) =
          List.foldl
            (fn (variable, (renamed, avoid)) =>
               let val fresh = Term.variant avoid variable
               in (renamed @ [fresh], fresh :: avoid) end)
            ([], Term.free_varsl
                   (pulled :: map Thm.concl context_thms @
                    List.concat (map Thm.hyp context_thms)))
            bound
        val body =
          Term.subst (ListPair.map (fn (old, new) => old |-> new) (bound, vars))
            bound_body
        val _ =
          if null vars then
            raise ERR "witness_proof" "no contextual witness"
          else ()
        (* Only the witnesses are matched.  A variable of the context
           is as fixed as one of the existential: a context theorem
           that names a witness by it does not let a later condition
           instantiate it. *)
        val fixed =
          HOLset.difference
            (Term.FVL
               (pulled :: map Thm.concl context_thms @
                List.concat (map Thm.hyp context_thms))
               Term.empty_tmset,
             HOLset.fromList Term.compare vars)
        val fixed_types = Term.type_vars_in_term pulled
        (* A conjunction is matched whole and by its conjuncts.  This
           is stronger than Isabelle, whose solvers resolve a condition
           with whole premises only (raw_simplifier.ML [add_prems],
           simpdata.ML): it stands in for Isabelle's separate
           meta-premises, which a translated goal states as one
           conjunctive antecedent, and for the conjunct rewrites
           Isabelle's mksimps makes. *)
        val context_thms = List.concat (map
          (fn theorem =>
             if boolSyntax.is_conj (Thm.concl theorem) then
               theorem :: Drule.CONJUNCTS theorem
             else [theorem]) context_thms)
        (* The simplifier reads a membership in one of the goal's
           predicates as the predicate's application ([P a] for
           [a IN P], see [predicate_membership_ss]), and a condition
           states it as the rule does.  So a context theorem [P a], [P] a
           variable, also names the witness of a condition [a IN ?s]. *)
        fun membership_spelling proposition =
          if is_comb proposition andalso is_var (rator proposition) andalso
             type_of proposition = Type.bool
          then [pred_setSyntax.mk_in (rand proposition, rator proposition)]
          else []
        val assumptions = List.concat (map
          (fn theorem =>
             let val proposition = Thm.concl theorem
             in proposition :: membership_spelling proposition end)
          context_thms)
        (* Different matches can leave the same condition to prove. *)
        fun proved_once ({provable, prove} : prover) : prover =
          let
            val results = ref Termtab.empty
          in
            {provable = provable,
             prove = fn condition =>
               case Termtab.lookup (!results) condition of
                   SOME result => result
                 | NONE =>
                     let val result = prove condition
                     in
                       results :=
                         Termtab.update (condition, result) (!results);
                       result
                     end}
          end
        val conditions_of =
          map (condition_matches vars fixed fixed_types assumptions)
        fun from_context conditions =
          Option.map (fn instance => (instance, [])) (name_all conditions)
        (* Prefer one context theorem for the whole condition.
           Otherwise reconstruct its conjuncts from their own
           supporting theorems, and then from what simplification
           proves of those the context does not name. *)
        fun by_conjuncts conditions =
          case from_context conditions of
              NONE =>
                Option.mapPartial
                  (fn prover =>
                     name_and_prove (proved_once prover) conditions)
                  prover
            | found => found
        val matched =
          case boolSyntax.strip_conj body of
              [_] => by_conjuncts (conditions_of [body])
            | conjuncts_of_body =>
                (case from_context (conditions_of [body]) of
                     NONE => by_conjuncts (conditions_of conjuncts_of_body)
                   | found => found)
        val (instance, established) =
          case matched of
              SOME found => found
            | NONE => raise ERR "witness_proof" "no contextual witness"
        fun find_context proposition =
          let
            fun scan proposition [] = NONE
              | scan proposition (theorem :: rest) =
                  (charge searchBudget.Candidate;
                   if Term.aconv (Thm.concl theorem) proposition then
                     SOME theorem
                   else scan proposition rest)
            val theorems = context_thms @ established
          in
            case scan proposition theorems of
                NONE =>
                  if pred_setSyntax.is_in proposition andalso
                     is_var (rand proposition)
                  then
                    let
                      val (element, set) = pred_setSyntax.dest_in proposition
                    in
                      Option.map
                        (Thm.EQ_MP
                           (Thm.SYM
                              (Drule.ISPECL [set, element]
                                 pred_setTheory.SPECIFICATION)))
                        (scan (Term.mk_comb (set, element)) theorems)
                    end
                  else NONE
              | found => found
          end
        fun contextual proposition =
          case find_context proposition of
              SOME theorem => theorem
            | NONE =>
                raise ERR "witness_proof"
                  "matched condition has no context theorem"
        (* Rebuild the conjunction in the shape strip_conj took apart. *)
        fun conjuncts term =
          case Lib.total boolSyntax.dest_conj term of
              SOME (left, right) =>
                Thm.CONJ (conjuncts left) (conjuncts right)
            | NONE => contextual (Term.subst instance term)
        val _ = charge searchBudget.Normalization
        val body_thm =
          case find_context (Term.subst instance body) of
              SOME theorem => theorem
            | NONE => conjuncts body
        fun introduce quantified [] theorem = theorem
          | introduce quantified (witness :: rest) theorem =
              let
                val (variable, inner) =
                  boolSyntax.dest_exists quantified
                val inner' =
                  Term.subst
                    [{redex = variable, residue = witness}] inner
              in
                Thm.EXISTS (quantified, witness)
                  (introduce inner' rest theorem)
              end
        val _ = charge searchBudget.Application
        val witnesses = map (Term.subst instance) vars
        val introduced = introduce pulled witnesses body_thm
      in
        Thm.EQ_MP (Thm.SYM pulled_thm) introduced
      end
    fun witness_proof prover context_thms term =
      (charge searchBudget.Normalization;
       if has_witness_quantifier term then
         SOME (prove_witness prover context_thms term)
       else NONE)
      handle Portable.Interrupt => raise Portable.Interrupt
           | e as searchBudget.LimitReached _ => raise e
           | _ => NONE
  in
    witness_proof
  end

(* A rule's statement read below its top (see predicate_membership_ss)
   is conditional on [ReadAt (l, sets)], [l] its read left-hand side.  It
   stands for the rule meeting a term whose parts the simplifier has
   read already, and it is more general than the rule: at any set,
   IN_GSPEC_IFF's would read [1 IN s] as [s 1], which the rule about
   [x IN s] then no longer meets, and [fk {x | P x} = gk P]'s would
   meet [fk {1}] before [fk]'s definition does.  So it meets a term only
   where no other rewrite does.

   The simplifier takes the rules at a term in an order of its own, so
   the subgoaler refuses [ReadAt t] and notes [t].  A decision procedure
   gets [t] once every rule at it has failed, and simplifies it again
   with the guard proved.  Unless it is the last procedure of its
   simpset, it first does so with the guard still refused, for the
   procedures after it.  What either simplification rewrites is kept: one
   done only to see whether [t] changes would use up the bounded rewrites
   (Once, Ntimes) it applied.

   The guard carries the sets the statement reads through builders alone,
   and [()] if it reads any otherwise.  Where each of them is a builder
   itself, the rule meets the term as it stands, and its read statement
   would only repeat it on a wrapped builder, [{x | {y | Q y} x}], which
   the simplifier's loop check takes for another condition.

   A condition may hold the statement's left-hand side at a larger term,
   as [Zs (hs (hs P))] does under [hs P], and that one's condition a
   larger one again.  A fact may end such a chain at any depth, so it is
   followed as far as the simplifier's condition depth goes.  Where the
   call's own work budget ends first, the call is run again with the
   chains cut (see cutting_growth_when_spent): the first larger term is
   read, as with a condition that regrows (see witness_subgoaler_with),
   and a larger one while two are pending is not.  Only a term with no
   smaller argument counts as larger: a rule may well recurse on a list
   while its set grows.
   Most proofs need no such chain, and following one is dear.  So a pass
   without the simpset's views first runs with them cut, at the second
   term already, and in full only if that leaves a goal and cut one (see
   without_growth). *)

(* [bigger] applies the operator of [smaller] to arguments that hold
   the arguments of [smaller], each in its place. *)
fun holds_arguments smaller bigger =
  let
    val (operator, arguments) = strip_comb smaller
    val (operator', arguments') = strip_comb bigger
  in
    (same_const operator operator' orelse aconv operator operator') andalso
    Term.term_size smaller < Term.term_size bigger andalso
    ListPair.allEq (fn (argument, argument') =>
                      Term.free_in argument argument')
      (arguments, arguments')
  end

(* [larger smaller bigger] on some earlier entry of [pending], latest
   first, for [term] and already for one of the entries. *)
fun grows_again larger pending term =
  let
    fun grown [] = false
      | grown (entry :: older) =
          List.exists (fn oldest => larger oldest entry) older orelse
          grown older
  in
    List.exists (fn earlier => larger earlier term) pending andalso
    grown pending
  end

fun dest_builder term =
  if is_comb term andalso same_const (rator term) pred_setSyntax.gspec_tm
     andalso is_abs (rand term)
  then
    let val (variable, body) = dest_abs (rand term)
    in
      case Lib.total pairSyntax.dest_pair body of
          SOME (element, membership) =>
            if aconv element variable then SOME (variable, membership)
            else NONE
        | NONE => NONE
    end
  else NONE

(* The membership of a bounded existential that no rule stated of the
   quantifier took.  [bex_cong_simp], among [bounded_exists_congs], leaves
   it standing; once the traversal's rules at the quantifier have been
   tried, it is rewritten here, and the existential the rewrite leaves is
   the traversal's again.  A body the congruence settled to a truth value
   is taken with its membership, so that the conjunction it leaves is
   simplified too.  Every node the traversal's rules leave is asked about,
   so the test fails without raising on any other. *)
fun bounded_membership term =
  boolSyntax.is_exists term andalso
  let
    val (variable, node) = boolSyntax.dest_exists term
  in
    boolSyntax.is_conj node andalso
    case boolSyntax.strip_comb (#1 (boolSyntax.dest_conj node)) of
        (membership, [member, container]) =>
          Term.same_const membership boolSyntax.IN_tm andalso
          Term.aconv member variable andalso
          not (Term.free_in variable container)
      | _ => false
  end

fun rewrite_bounded_membership conv term =
  let
    val body = Term.rand (#2 (boolSyntax.dest_exists term))
    val settled =
      Term.aconv body boolSyntax.T orelse Term.aconv body boolSyntax.F
  in
    Conv.BINDER_CONV
      ((if settled then I else Conv.LAND_CONV) conv) term
    handle Conv.UNCHANGED =>
      raise ERR "rewrite_bounded_membership" "unchanged"
  end

(* An answer that the work budget cut short would outlast the budget,
   where that is renewed: [keeping_answers_unless spent] keeps none that is
   found once [spent]. *)
local
  val answers_cut_short : (unit -> bool) option ThreadLocal.t =
    ThreadLocal.new ()
  fun current () = Option.join (ThreadLocal.get answers_cut_short)
in
  fun keeping_answers_unless spent f =
    let
      val outer = current ()
      val cut_short =
        case outer of
            NONE => spent
          | SOME earlier => fn () => spent () orelse earlier ()
    in
      Portable.finally
        (fn () => ThreadLocal.set (answers_cut_short, outer))
        (fn () => (ThreadLocal.set (answers_cut_short, SOME cut_short);
                   f ())) ()
    end

  fun keeps_answers () =
    case current () of
        SOME spent => not (spent ())
      | NONE => true
end

(* A list that a thread keeps for the duration of a call. *)
fun current state = Option.getOpt (ThreadLocal.get state, [])
fun within state value f =
  let val outer = current state
  in
    Portable.finally (fn () => ThreadLocal.set (state, outer))
      (fn () => (ThreadLocal.set (state, value); f ())) ()
  end

(* What a question comes to that its answer depends on, beside what the
   answer is kept by: the simpset, the goal's predicates, the context and
   the conditions above it.  (An unknown's value is part of the term, and
   an answer that the work budget cuts short is not kept at all.)
     A rewrite on trial (see [settled]) is not made again, so an answer
   that is found meanwhile need not be the one outside the trial.  It is,
   where the question never came to that left-hand side.
     A term that is being read is not read again within its reading, and
   a rule read at it may rewrite it only there, once the guard is proved
   (see [read_at]).  An answer with either behind it need not be the one
   after the reading, unless the question itself began the reading.
     A call that spent its budget is run again with growing chains of
   readings cut, and more are cut in a pass that is made again in full
   where goals are left (see [without_growth]).  An answer with such a cut
   behind it is one of runs that cut the same alone.
     [Reading_at n] is such a refusal or grant by the reading that has [n]
   others around it.
     A witnessed rule's condition is refused where it is being asked
   already, or where too many are (see [asking]), with the same proviso:
   [Asked_at n] is such a refusal by the condition that has [n] others
   above it.
     [Bound_kept] records whether a counted rewrite was allowed. It is
   refused on trial unless the trial takes responsibility for the count.
     [Rules_out] is a witnessed rule that was not tried, in a
   simplification that is made again with them (see
   [witnesses_left_out]).
     So an answer is kept with what it met of these, and holds wherever
   the same ones of the sides it met are on trial, the same terms are
   being read if one of the readings decided, the same conditions are
   being asked if one was refused, chains are cut if one was, and the
   witnessed rules are left out if one was.
     [met] is a log, numbered and latest first: a question met what the
   log has gained since it was asked. *)
datatype circumstance =
    Side of {term : term, size : int}
  | Reading_at of int
  | Asked_at of int
  | Chain_cut
  | Bound_kept
  | Rules_out
(* Whether a rewrite's right-hand side holds an instance of its left:
   not, only under a conditional, a case or a connective, which may do
   away with it, or outright. *)
datatype regrowth = Never | Guarded | Outright

(* What the first simplification with the witnessed rewrites may spend, in
   candidates and in normalizations (see [with_witnesses_last]): a tenth of
   what a FORCE call has, and some twenty milliseconds. A proof that needs
   the rules mostly takes less, and is not kept waiting for a search
   without them. *)
val witnessed_share = 10000

fun witnessed_allowance budget candidates normalizations run =
  searchBudget.with_at_most budget searchBudget.Candidate candidates
    (searchBudget.with_at_most budget searchBudget.Normalization
       normalizations run) ()

(* [mark ()] marks what a call's budget and its counted rewrites have left,
   and the function it returns gives back what was used since.
   [within_share run] is [run ()] with a share of what is left. *)
type checkpoint =
  {budget : searchBudget.budget,
   mark : unit -> unit -> unit,
   within_share :
     (unit -> goal list * validation) -> goal list * validation}
local
  val trials : (term * bool) list ThreadLocal.t = ThreadLocal.new ()
  fun trial_sides () = map fst (current trials)
  fun holding_uses () =
    case current trials of (_, hold) :: _ => hold | [] => false
  val rewriting : term list ThreadLocal.t = ThreadLocal.new ()
  (* A witnessed rule's condition that is being asked, and the number of
     theorems in its context. *)
  type question = {condition : term, context : int}
  val asked : question list ThreadLocal.t = ThreadLocal.new ()
  val met : (int * circumstance) list ThreadLocal.t = ThreadLocal.new ()
  fun number_met () =
    case current met of
        [] => 0
      | (number, _) :: _ => number
  (* Growing chains (see read_at) are followed, and none or one was met; or
     they are cut, in a run that is the last one ([Cut]) or in one that is
     made again without cuts, where none or one was cut (see
     [without_growth]). *)
  datatype growth = Unmet | Met | Cut | Trying | Tried
  val growth : growth ThreadLocal.t = ThreadLocal.new ()
  fun current_growth () = Option.getOpt (ThreadLocal.get growth, Unmet)
  fun on_trial () =
    case current_growth () of Trying => true | Tried => true | _ => false
  (* Whether the simplification tries the witnessed rules, and if not,
     whether one was there to be tried. *)
  datatype witnesses =
      Taken | Left | Missed
    | Checking of {budget : searchBudget.budget, candidates : int ref,
                   normalizations : int ref}
  val witnesses : witnesses ThreadLocal.t = ThreadLocal.new ()
  fun current_witnesses () =
    Option.getOpt (ThreadLocal.get witnesses, Taken)
  fun taking () = case current_witnesses () of Taken => true | _ => false
  fun checked (Checking {normalizations, candidates, ...}) =
        !normalizations < witnessed_share orelse !candidates < witnessed_share
    | checked _ = false

  (* Only the first ordinary simplification may defer witnessed rules.
     Closing a goal with no large atoms to name need not stop its
     siblings from trying names. A failed trial still ends that offer. *)
  datatype trial = Initial | ShortOnly | Inspect of searchBudget.budget
  val first : (trial * checkpoint) option ThreadLocal.t =
    ThreadLocal.new ()
  fun current_first () = Option.join (ThreadLocal.get first)
  (* An arbitrary witness can suffice to prove the whole goal but must
     not determine the form of a goal we leave. The flag is set at the
     first departure from the usual simplification. *)
  val choosing : bool ref option ThreadLocal.t = ThreadLocal.new ()
  fun current_choice () = Option.join (ThreadLocal.get choosing)
  fun meet circumstance =
    (case (circumstance, current_growth ()) of
         (Chain_cut, Trying) => ThreadLocal.set (growth, Tried)
       | _ => ();
     case (circumstance, current_witnesses ()) of
         (Rules_out, Taken) => ()
       | (Rules_out, _) => ThreadLocal.set (witnesses, Missed)
       | _ => ();
     ThreadLocal.set
       (met, (number_met () + 1, circumstance) :: current met))
  type side = {term : term, size : int}
  (* The nested left-hand sides of a term differ only deep inside, so
     their sizes are compared first. *)
  fun compare_sides (side : side, side' : side) =
    case Int.compare (#size side, #size side') of
        EQUAL => Term.compare (#term side, #term side')
      | order => order
  (* The same ones are met over and over: each is kept once. *)
  val sides : (side, side) Redblackmap.dict ref list ThreadLocal.t =
    ThreadLocal.new ()
  fun side_of term : side =
    let val new = {term = term, size = Term.term_size term}
    in
      case current sides of
          [] => new
        | table :: _ =>
            (case Redblackmap.peek (!table, new) of
                 SOME side => side
               | NONE =>
                   (table := Redblackmap.insert (!table, new, new); new))
    end
  val no_sides = HOLset.empty compare_sides
  fun different_sides sides =
    HOLset.listItems (HOLset.addList (no_sides, sides))
  fun sides_among circumstances =
    List.mapPartial (fn Side side => SOME side | _ => NONE) circumstances
  fun readings_among circumstances =
    List.mapPartial
      (fn Reading_at position => SOME position | _ => NONE)
      circumstances
  fun questions_among circumstances =
    List.mapPartial
      (fn Asked_at position => SOME position | _ => NONE)
      circumstances
  fun meets_cut circumstances =
    List.exists (fn Chain_cut => true | _ => false) circumstances
  fun meets_bound circumstances =
    List.exists (fn Bound_kept => true | _ => false) circumstances
  fun meets_out circumstances =
    List.exists (fn Rules_out => true | _ => false) circumstances
  (* A term the procedure is simplifying: the number of theorems in its
     context, the level it is at, and whether its guard is proved. *)
  type reading =
    {term : term, context : int, level : int, admitted : bool}
  type refusal =
    {term : term, theorems : thm list, context : int, size : int}
  val readings : reading list ThreadLocal.t = ThreadLocal.new ()
  val refusals : refusal list ThreadLocal.t = ThreadLocal.new ()
  (* What has been met since [number] that was there before it, of the
     readings and the conditions, which are those there now, the
     outermost. *)
  fun met_since number =
    let
      val since =
        map #2 (List.take (current met, number_met () - number))
      fun outermost kind around positions =
        let val first = List.foldl Int.min (length around) positions
        in if first < length around then [kind first] else [] end
    in
      outermost Reading_at (current readings) (readings_among since) @
      outermost Asked_at (current asked) (questions_among since) @
      (if meets_cut since then [Chain_cut] else []) @
      (if meets_bound since then [Bound_kept] else []) @
      (if meets_out since then [Rules_out] else []) @
      map Side (different_sides (sides_among since))
    end
  type state =
    {tried : term list, around : reading list, asking : question list,
     cut : bool, trial : bool, bound : bool, out : bool}
  type 'a kept = {answer : 'a, circumstances : circumstance list,
                  state : state}
  (* A left-hand side whose arguments the traversal walks: the table for
     its context, the conditions above it, and what was met before. *)
  type walked_table = (side, (term list * unit kept) list) Redblackmap.dict
  type walk =
    {side : side, stack : term list, number : int, table : walked_table ref}
  val walks : walk list ThreadLocal.t = ThreadLocal.new ()
  val walked_tables : (thm list -> walked_table ref) list ThreadLocal.t =
    ThreadLocal.new ()
  fun walked_as side table =
    Option.getOpt (Redblackmap.peek (table, side), [])
  val same_conditions = Lib.list_eq Term.aconv
  fun all_among stack =
    List.all (fn condition => boolSyntax.tmem condition stack)
  val walked_definition = clasetMarkerTheory.Walked_def
  val walked_constant =
    rator (boolSyntax.lhs (Thm.concl (Drule.SPEC_ALL walked_definition)))
  val read_at_definition = clasetMarkerTheory.ReadAt_def
  val read_at_constant =
    #1 (strip_comb (boolSyntax.lhs
          (Thm.concl (Drule.SPEC_ALL read_at_definition))))
  fun cutting_growth () = on_trial () orelse current_growth () = Cut
  (* Whether to refuse a term that grows again. *)
  fun growth_is_cut () =
    cutting_growth () orelse (ThreadLocal.set (growth, Met); false)
  val refused = ERR "read_at" "other rewrites come first"
  val nothing_to_read =
    ERR "read_statement_reducer" "no read statement meets the term"
  exception read_statement_context
  fun same_reading (reading : reading) (reading' : reading) =
    Term.aconv (#term reading) (#term reading') andalso
    #context reading = #context reading' andalso
    #admitted reading = #admitted reading'
  fun same_question (question : question) (question' : question) =
    Term.aconv (#condition question) (#condition question') andalso
    #context question = #context question'
  (* The state now of what an answer met. *)
  fun state_of circumstances =
    let val sides = sides_among circumstances
    in
      {tried =
         if null sides then []
         else
           List.filter (fn side => boolSyntax.tmem side (map #term sides))
             (trial_sides ()),
       around =
         if null (readings_among circumstances) then []
         else current readings,
       asking =
         if null (questions_among circumstances) then []
         else current asked,
       cut = meets_cut circumstances andalso cutting_growth (),
       trial = meets_cut circumstances andalso on_trial (),
       bound = meets_bound circumstances andalso holding_uses (),
       out =
         meets_out circumstances andalso not (taking ())}
    end
  fun same_state (state : state) (state' : state) =
    Lib.list_eq Term.aconv (#tried state) (#tried state') andalso
    Lib.list_eq same_reading (#around state) (#around state') andalso
    Lib.list_eq same_question (#asking state) (#asking state') andalso
    #cut state = #cut state' andalso #trial state = #trial state' andalso
    #bound state = #bound state' andalso #out state = #out state'
in
  fun as_met answer circumstances : 'a kept =
    {answer = answer, circumstances = circumstances,
     state = state_of circumstances}

  fun still_holds ({circumstances, state, ...} : 'a kept) =
    same_state state (state_of circumstances)

  (* The terms that could not be read, each with the context and the
     conditions above it. *)
  val failures
      : (thm list * term list) kept Termtab.table ref list ThreadLocal.t =
    ThreadLocal.new ()

  (* The number of the conditions above a term and of the terms around it
     that the witnessed rules are tried at.  Every question adds one. *)
  fun level_under stack = length stack + length (current rewriting)

  fun rewriting_at term f = within rewriting (term :: current rewriting) f

  (* [f ()], which simplifies a witnessed rule's [condition] below the
     conditions in [stack].  The simplifier refuses a rule's condition
     that it is asked already, or that has [limit] others above it, but it
     only knows those in [stack].
     A condition that is to name a witness, [is_open], is also refused
     where it is one above it about variables that are new since.  With
     [(!m. m < n ==> f m = g m) ==> f n = h g n] the condition at [f m]
     asks for the witness at every [m' < m], that one for every
     [m'' < m'], and so on to the limit: the context tells no more of the
     later variables than that they are below the earlier. *)
  fun asking {limit, stack, context, is_open} condition f =
    let
      val above = current asked
      fun refuse () = raise ERR "asking" "the condition is not asked again"
      fun is_new known variable =
        not (List.exists (Term.free_in variable o Thm.concl) known)
      fun renames ({condition = other, context = count} : question) =
        case Lib.total (Term.match_term other) condition of
            SOME (renaming, []) =>
              List.all
                (fn {residue, ...} =>
                   is_var residue andalso
                   not (Term.free_in residue other) andalso
                   is_new (List.take (context, count)) residue)
                renaming
          | _ => false
      fun is_asked (question as {condition = other, ...} : question) =
        Term.aconv condition other orelse is_open andalso renames question
      fun ask [] =
            if boolSyntax.tmem condition stack then refuse ()
            else if length stack + length above >= limit then
              (meet (Asked_at 0); refuse ())
            else
              within asked
                ({condition = condition, context = length context} :: above) f
        | ask (other :: others) =
            if is_asked other then
              (meet (Asked_at (length others)); refuse ())
            else ask others
    in
      ask above
    end

  fun is_on_trial side =
    (meet (Side (side_of side)); boolSyntax.tmem side (trial_sides ()))

  (* Whether not to follow a rule from [side] to [term], a larger instance
     of its left-hand side that it has made.  Where a conditional or the
     like may end the growth, or another rewrite, it is followed until the
     call's work budget is spent. *)
  fun grows_for_ever _ Never _ = false
    | grows_for_ever may_be_ended Outright (side, term) =
        not (may_be_ended side term) orelse cuts_growth ()
    | grows_for_ever _ Guarded _ = cuts_growth ()
  and cuts_growth () = growth_is_cut () andalso (meet Chain_cut; true)

  (* Whether a term is such an instance of a side on trial. *)
  fun regrows_on_trial may_be_ended regrowth term =
    regrowth <> Never andalso
    case List.find (fn side => holds_arguments side term) (trial_sides ()) of
        NONE => false
      | SOME side =>
          grows_for_ever may_be_ended regrowth (side, term) andalso
          (meet (Side (side_of side)); true)

  fun trying side hold f = within trials ((side, hold) :: current trials) f
  fun outside_trial () = null (current trials)
  fun observing_parent () =
    taking () andalso outside_trial () andalso null (current rewriting)

  (* Whether the witnessed rules, one of which is there to be tried, are
     left out. *)
  fun witnesses_left_out () = not (taking ()) andalso (meet Rules_out; true)
  fun missed () = case current_witnesses () of Missed => true | _ => false

  (* A pass without the rewrites need not be repeated just because a
     left-hand side matched. Check whether a witness can be found, but
     never use the equation here. A hit (also a memo hit), nested check,
     choice or exhausted share leaves the decision to the ordinary retry.
     Otherwise [answered] can keep the miss for the retry too. *)
  fun with_witness_check run =
    let
      fun defer () = (meet Rules_out; NONE)
      fun check {budget, candidates, normalizations} =
        let
          val refused = isSome o searchBudget.refused_since budget
          val restore = searchBudget.checkpoint budget
          val start = searchBudget.usage budget
          val answer =
            searchBudget.on_refusal budget (K NONE) (fn () =>
              witnessed_allowance budget (!candidates) (!normalizations)
                (fn () => keeping_answers_unless refused run))
          val stop = searchBudget.usage budget
          fun spend left count = left := !left - (count stop - count start)
        in
          spend candidates #candidates;
          spend normalizations #normalization;
          if refused () then (restore (); defer ())
          else if isSome answer then defer () else NONE
        end
    in
      case current_witnesses () of
          Taken => run ()
        | Checking state =>
            if null (current rewriting) then check state else defer ()
        | _ => defer ()
    end

  fun keeps_walks () =
    case current_witnesses () of
        Taken => true
      | state as Checking _ =>
          checked state orelse not (null (current rewriting))
      | _ => false

  fun is_off_trial () = (meet Bound_kept; not (holding_uses ()))

  fun with_own_log f = within met [] f

  (* [f ()], and whether its answer is the same whatever is on trial, read
     or asked around it, and with growing chains cut. *)
  fun answer_anywhere f =
    let
      val number = number_met ()
      val outer = current_growth ()
      fun leave () =
        if outer = Met then ThreadLocal.set (growth, Met) else ()
      fun answer () =
        let
          val _ = if outer = Met then ThreadLocal.set (growth, Unmet) else ()
          val result = f ()
        in
          (result, null (met_since number) andalso current_growth () <> Met)
        end
    in
      Portable.finally leave answer ()
    end

  (* A goal that is simplified while a rewrite is on trial, or a
     condition is asked, has no part in that. *)
  fun with_own_trials f =
    with_own_log (fn () => within trials [] (fn () => within asked [] f))

  (* The first of the [kept] answers that holds here and is [usable], as
     [reuse] gives it, or else the one [find] gives, which is given to
     [keep]. *)
  fun answered {usable, reuse, keep} (kept : 'a kept list) find =
    case List.find
           (fn known => still_holds known andalso usable (#answer known))
           kept of
        SOME {answer, circumstances, ...} =>
          (app meet circumstances; reuse answer)
      | NONE =>
          let
            val before_it = current met
            val number = number_met ()
            val answer = find ()
            val circumstances = met_since number
          in
            ThreadLocal.set (met, before_it);
            app meet circumstances;
            if keeps_answers () then keep (as_met answer circumstances)
            else ();
            answer
          end

  fun read_at_guard term sets =
    let
      val through_builders =
        if null sets then oneSyntax.one_tm else pairSyntax.list_mk_pair sets
    in
      boolSyntax.mk_icomb
        (read_at_constant, pairSyntax.mk_pair (term, through_builders))
    end

  fun is_read_at term =
    is_comb term andalso same_const (rator term) read_at_constant

  fun is_walked term =
    is_comb term andalso same_const (rator term) walked_constant

  (* A term that is in normal form is not walked. *)
  val walked_congruence =
    prove (``!x : 'a. ^walked_constant x ==> (x = x)``,
           Rewrite.REWRITE_TAC [])

  (* The walks not yet at their end, the latest first, of terms larger than
     [size]: a term comes after its arguments. *)
  fun walks_around size =
    let
      fun around ((walk : walk) :: rest) =
            if #size (#side walk) > size then walk :: rest else around rest
        | around [] = []
    in
      around (current walks)
    end

  (* [Walked t] holds where the arguments of [t] are in normal form, as
     its walk has shown under the same conditions: the congruence that
     asks for it then keeps the traversal from walking them again.  That
     is for the terms revisited by witnessed rules and by conditional
     readings. A pass that checks for witnesses starts keeping walks
     only when it has a condition to check. *)
  fun walked ({context_thms, stack, ...} : Traverse.simp_prover_ctxt) term =
    let
      val left = rand term
      val _ =
        if is_comb left andalso keeps_walks () then ()
        else raise refused
      val side = {term = left, size = Term.term_size left}
      val table =
        case current walked_tables of
            tables :: _ => tables context_thms
          | [] => raise refused
    in
      case List.find
             (fn (conditions, known) =>
                all_among stack conditions andalso still_holds known)
             (walked_as side (!table)) of
          SOME (_, {circumstances, ...}) =>
            (app meet circumstances; Drule.ISPEC left walked_definition)
        | NONE =>
            (ThreadLocal.set
               (walks,
                {side = side, stack = stack, number = number_met (),
                 table = table} :: walks_around (#size side));
             raise refused)
    end

  (* The rules refuse [term], whose arguments come first. *)
  fun note_walked stack term =
    case current walks of
        [] => ()
      | _ =>
          case walks_around (Term.term_size term - 1) of
              [] => ()
            | {side, stack = conditions, number, table} :: around =>
                if Term.aconv term (#term side) andalso
                   same_conditions stack conditions andalso keeps_answers ()
                then
                  (ThreadLocal.set (walks, around);
                   table :=
                     Redblackmap.insert
                       (!table, side,
                        (stack, as_met () (met_since number)) ::
                        walked_as side (!table)))
                else ()

  fun admitted_readings () =
    List.mapPartial
      (fn {term, admitted, ...} : reading =>
         if admitted then SOME term else NONE)
      (current readings)

  (* Of the same constant or variable, and larger: the simplifier may turn
     what is read into a term that no longer holds the one before. *)
  fun larger_at_head term instance =
    let fun head term = #1 (boolSyntax.strip_comb term)
    in
      Term.aconv (head term) (head instance) andalso
      Term.term_size term < Term.term_size instance
    end

  (* A rewrite [r = l] that states what another one, [l = r], does the
     other way round is conditional on [Unturned (l, left)], [left] being
     [l] abstracted over the rewrite's variables: that holds of an
     instance of [l] the other one does not match.  With
     [P (f x) <=> !y. R x y ==> P y] the statement [!y. R a y ==> y = c]
     may thus become [f a = c], but not [!y. R a y ==> Q y] become
     [Q (f a)]. *)
  val unturned_definition = clasetMarkerTheory.Unturned_def
  val unturned_constant =
    #1 (strip_comb (boolSyntax.lhs
          (Thm.concl (Drule.SPEC_ALL unturned_definition))))
  val unturned_statement =
    prove (``!x p. p <=> (^unturned_constant (x : 'a) ==> p)``,
           Rewrite.REWRITE_TAC [unturned_definition])

  fun unless_undone theorem =
    let
      val statement = Thm.concl theorem
      val left = boolSyntax.rhs (#2 (boolSyntax.strip_imp_only statement))
      val fixed = Term.FVL (Thm.hyp theorem) Term.empty_tmset
      val variables =
        List.filter (fn v => not (HOLset.member (fixed, v)))
          (Term.free_vars left)
      val instance =
        pairSyntax.mk_pair (left, boolSyntax.list_mk_abs (variables, left))
    in
      Thm.EQ_MP (Drule.ISPECL [instance, statement] unturned_statement)
        theorem
    end

  fun is_unturned term =
    is_comb term andalso same_const (rator term) unturned_constant

  fun unturned term =
    let
      val (instance, abstracted) = pairSyntax.dest_pair (rand term)
      fun body abstraction =
        if type_of abstraction = type_of instance then abstraction
        else body (#2 (dest_abs abstraction))
      val fixed = Term.FVL [abstracted] Term.empty_tmset
    in
      if Lib.can (ho_match_term [] fixed (body abstracted)) instance then
        raise ERR "unturned" "the rewrite would be undone"
      else Drule.ISPEC (rand term) unturned_definition
    end

  (* The terms still waiting for the procedure contain the one being
     simplified, so a refusal drops those that are no larger.  The parts
     of a term the procedure has are simplified already: what refusing one
     depends on is what its own reading met, if that failed in this context
     and would still.  Conditions above a term only keep rewrites from it,
     so it would below those it failed below and any others.  It was not
     tried under a congruence that keeps it as it is. *)
  fun read_at ({context_thms, stack, ...} : Traverse.simp_prover_ctxt) term =
    let
      val (instance, sets) = pairSyntax.dest_pair (rand term)
      val repeats_rule =
        List.all (Option.isSome o dest_builder) (pairSyntax.strip_pair sets)
      val context = length context_thms
      (* The reading of such a term in this context, and how many are
         around it. *)
      fun find_reading found =
        let
          fun search [] = NONE
            | search ((reading : reading) :: around) =
                if #context reading = context andalso found (#term reading)
                then SOME (reading, length around)
                else search around
        in
          search (current readings)
        end
      fun note () =
        let
          val size = Term.term_size instance
          fun larger (refusal : refusal) = #size refusal > size
        in
          ThreadLocal.set
            (refusals,
             {term = instance, theorems = context_thms, context = context,
              size = size} ::
             List.filter larger (current refusals))
        end
      fun failed_before (known : (thm list * term list) kept) =
        let val (theorems, conditions) = #answer known
        in
          List.all (fn condition => boolSyntax.tmem condition stack)
            conditions andalso
          memoUtil.same_statements theorems context_thms andalso
          still_holds known
        end
      fun refuse_part position =
        case List.find failed_before
               (List.mapPartial
                  (fn table => Termtab.lookup (!table) instance)
                  (current failures)) of
            SOME {circumstances, ...} => app meet circumstances
          | NONE => meet (Reading_at position)
      fun grows term =
        let val pending = admitted_readings ()
        in
          grows_again holds_arguments pending term orelse
          on_trial () andalso
          List.exists (fn earlier => larger_at_head earlier term) pending
        end
    in
      if repeats_rule then raise refused
      else
      case find_reading (Term.aconv instance) of
          SOME ({admitted, ...}, position) =>
            (meet (Reading_at position);
             if admitted then Drule.ISPEC (rand term) read_at_definition
             else raise refused)
        | NONE =>
            (case find_reading (Term.free_in instance) of
                 SOME (_, position) => refuse_part position
               | NONE =>
                   if grows instance andalso growth_is_cut () then
                     meet Chain_cut
                   else note ();
             raise refused)
    end

  val cutting_growth = cutting_growth
  val answer_anywhere = answer_anywhere

  (* Only the call's own refusal can end a later attempt and leave the
     earlier answer standing. A wrapper can have its own budget, even
     with the same limits and usage. Compare the actual refusal payload.
     A growing chain still gets its retry in [cutting_growth_when_spent]. *)
  fun when_spent false _ _ run = run ()
    | when_spent true budget fallback run =
        searchBudget.on_refusal budget
          (fn error => if current_growth () = Met then raise error
                       else fallback ()) run

  fun left_with own_budget budget answer improve =
    when_spent own_budget budget (K answer) improve
    handle HOL_ERR _ => answer

  (* A conversion may call a standalone simplifier on another goal. Its
     private budget owns the whole pass, including the growth retry. It
     must neither borrow the surrounding trial's checkpoint and witness
     choices nor report growth to it. Scope this outside the retry, not
     around every goal: goals of one search share the pass. *)
  fun private_simplification (simplify : tactic) goal ctxt =
    let
      val saved = (current_growth (), current_witnesses (),
                   current_first (), current_choice ())
      fun install (status, rules, offer, choice) =
        (ThreadLocal.set (growth, status);
         ThreadLocal.set (witnesses, rules);
         ThreadLocal.set (first, offer);
         ThreadLocal.set (choosing, choice))
      fun run () =
        (install (Unmet, Taken, NONE, NONE);
         within rewriting [] (fn () => simplify goal ctxt))
    in
      Portable.finally (fn () => install saved) run ()
    end

  (* [run guard] allocates its budget afresh on a retry. Guard the
     work under that budget, not every limit escaping the call. *)
  fun cutting_growth_when_spent spent run =
    let
      exception Retry
      val outer = current_growth ()
      fun guard budget work =
        searchBudget.on_refusal budget
          (fn e => if current_growth () = Met then raise Retry else spent e)
          work
      fun leave () =
        ThreadLocal.set
          (growth, if current_growth () = Unmet then outer else Met)
      fun attempt () =
        (ThreadLocal.set (growth, Unmet);
         run guard
         handle Retry => (ThreadLocal.set (growth, Cut); run guard))
    in
      if cutting_growth () then run guard
      else Portable.finally leave attempt ()
    end

  datatype 'a attempt = Returned of 'a | Raised of exn

  fun answer_of (Returned value) = value
    | answer_of (Raised error) = raise error

  fun proved (Returned ([],_)) = true
    | proved _ = false

  fun outcome budget run =
    searchBudget.on_cutoff budget Raised (fn () => Returned (run ()))
    handle error as HOL_ERR _ => Raised error

  (* [run ()] with growing chains cut, or NONE if one was cut and that left
     goals.  Such a chain mostly ends in nothing, and a proof may need
     none.  [checkpoint] is for the first simplification (see
     [with_witnesses_last]). *)
  fun without_growth checkpoint run =
    let
      val outer = current_growth ()
      val outer_first = current_first ()
      val outer_witnesses = current_witnesses ()
      fun leave () =
        (ThreadLocal.set (growth, outer);
         ThreadLocal.set (witnesses, outer_witnesses);
         ThreadLocal.set (first, outer_first))
      fun attempt () =
        let
          val _ = ThreadLocal.set (growth, Trying)
          val _ = ThreadLocal.set (first, SOME (Initial, checkpoint))
          val answer = outcome (#budget checkpoint) run
        in
          if not (proved answer) andalso current_growth () = Tried then NONE
          else SOME (answer_of answer)
        end
    in
      if cutting_growth () then SOME (run ())
      else Portable.finally leave attempt ()
    end

  fun may_choose () =
    case current_choice () of
        NONE => (ignore (witnesses_left_out ()); false)
      | SOME used => (used := true; true)

  (* Try a name the context supplies even where it supplies two. Where
     that leaves a goal, start again with the usual requirement of a
     unique result. No answer depending on a choice may serve the retry. *)
  fun trying_names budget restore run =
    let
      val saved = current_choice ()
      val used = ref false
      fun attempt () =
        (ThreadLocal.set (choosing, SOME used);
         keeping_answers_unless (fn () => !used) run)
      val answer = Portable.finally
        (fn () => ThreadLocal.set (choosing, saved)) (outcome budget) attempt
    in
      if proved answer orelse not (!used) then answer_of answer
      else (restore (); run ())
    end

  (* [run ()], a goal's simplification.  The first one of a pass that is
     tried leaves the witnessed rules out: other rewrites may prove the
     goal, and those rules are tried at every term before them.  If it
     leaves a goal and one was there to be tried, it is made again with
     them.  That has a share of the budget: they may make a term grow at
     every level of its nesting where the goal needs them elsewhere or not
     at all.  If the share is spent, the first answer stands, the pass goes
     on without them, and counts as one with a chain cut: if it leaves
     goals, it is made again in full. *)
  fun with_witnesses_last run =
    case current_first () of
        NONE => run ()
      | SOME (ShortOnly, _) => (ThreadLocal.set (first, NONE); run ())
      | SOME (mode, saved as {budget, mark, within_share}) =>
          let
            val (offered, refused) =
              case mode of
                  Inspect budget =>
                    (Checking {budget = budget,
                               candidates = ref witnessed_share,
                               normalizations = ref witnessed_share},
                     isSome o searchBudget.refused_since budget)
                | _ => (Left, K false)
            val before_it = current_growth ()
            val take_back = mark ()
            fun attempt () =
              let
                val _ = ThreadLocal.set (first, NONE)
                val _ = ThreadLocal.set (witnesses, offered)
                val answer = outcome budget run
              in (answer, not (proved answer) andalso missed ()) end
            val (answer, in_vain) =
              Portable.finally
                (fn () => ThreadLocal.set (witnesses, Taken)) attempt ()
            fun restore () =
              (take_back (); ThreadLocal.set (growth, before_it))
            (* A first-pass cutoff was rolled back to try witnesses.
               If neither pass fits, report the live cutoff instead:
               without_growth needs it to request the full pass. *)
            fun spent limit =
              (ThreadLocal.set (growth, Tried);
               ThreadLocal.set (witnesses, Left);
               case answer of
                   Raised (searchBudget.LimitReached _) => raise limit
                 | _ => (take_back (); answer_of answer))
          in
            (* The checks must not crowd out the original pass. *)
            if refused () andalso checked offered then
              (restore ();
               ThreadLocal.set (first, SOME (Initial, saved));
               with_witnesses_last run)
            else if in_vain then
              (restore ();
               searchBudget.on_cutoff budget spent
                 (fn () => trying_names budget restore
                             (fn () => within_share run)))
            else answer_of answer
          end

  (* A witnessed rewrite may duplicate its argument at every level of
     an assumption. If most of the goal is in such atoms, first try
     their propositional use only. The names are shared across the
     assumptions. Only a closed proof is useful, and instantiating the
     names in that proof restores the original assumptions. *)
  fun short_goal (goal as (asl, w)) =
    let
      (* An atom may be just a rewrite away from the conclusion even
         if it is slightly larger. Name only atoms larger than both
         the conclusion and the mean size of a formula in the goal. *)
      val total = clasetGoal.goal_size goal
      val target = Int.max (clasetGoal.term_size w, total div (1 + length asl))
      fun collect (tm, acc as (atoms, saved)) =
        if boolSyntax.is_imp_only tm orelse boolSyntax.is_conj tm orelse
           boolSyntax.is_disj tm then
          collect (rand tm, collect (boolSyntax.lhand tm, acc))
        else if boolSyntax.is_neg tm then collect (rand tm, acc)
        else
          let val n = clasetGoal.term_size tm
          in
            if n <= target then acc
            else (HOLset.add (atoms, tm), saved + n - 1)
          end
      val (atoms, saved) = List.foldl collect (Term.empty_tmset, 0) asl
    in
      if saved = 0 orelse 2 * saved < total then NONE
      else
        let
          val names =
            map (fn tm => tm |-> genvar bool) (HOLset.listItems atoms)
          val restore = map (fn {redex, residue} => residue |-> redex) names
        in SOME ((map (Term.subst names) asl, w), Thm.INST restore) end
    end

  (* Only a closed proof can replace the ordinary tactic. Return the
     share and any counted uses if the trial did not find one. *)
  fun try_proof {budget,mark,within_share} trial otherwise =
    let
      val restore = mark ()
      val answer = outcome budget (fn () => within_share trial)
    in
      if proved answer then answer_of answer else (restore (); otherwise ())
    end

  (* A proof of a smaller goal may suffice. Do not spend the first
     simplification's offer to try names, or record growth on its behalf. *)
  fun try_smaller checkpoint trial otherwise =
    let
      val saved = current_first ()
      val outer = current_growth ()
      fun leave () =
        (ThreadLocal.set (first, saved); ThreadLocal.set (growth, outer))
      fun attempt () = (ThreadLocal.set (first, NONE); trial ())
    in
      try_proof checkpoint (Portable.finally leave attempt) otherwise
    end

  fun try_short (simplify : tactic) goal ctxt =
    case current_first () of
        NONE => simplify goal ctxt
      | SOME (_, checkpoint) =>
          case short_goal goal of
              NONE =>
                (case simplify goal ctxt of
                     proof as ([], _) =>
                       (ThreadLocal.set (first, SOME (ShortOnly, checkpoint));
                        proof)
                   | result => result)
            | SOME (short, restore) =>
                try_smaller checkpoint
                  (fn () =>
                     let val (goals, prove) = simplify short ctxt
                     in (goals, restore o prove) end)
                  (fn () => simplify goal ctxt)

  fun inspecting_witnesses budget (simplify : tactic) goal ctxt =
    (case current_first () of
         SOME (Initial, saved) =>
           ThreadLocal.set (first, SOME (Inspect budget, saved))
       | _ => ();
     simplify goal ctxt)

  (* The conditions of the rules at a term come between its refusal and
     the procedure, so each keeps its own refusals. *)
  fun with_own_refusals f =
    within refusals [] (fn () => within walks [] f)

  (* A goal's simplification starts with none of these: an exception that
     ends one leaves no refusal for the next, and a decision procedure may
     simplify a goal of its own while a term is read in the outer one.
     A traversal makes the list of its context anew, so what it has walked
     is kept for the list itself: the same statements may be rewrites in
     one traversal and only prove conditions in another.  With a limit on
     rewrites, a term may only seem to be in normal form. *)
  fun with_own_reading {keeps_walks} f =
    within readings []
      (fn () =>
         within failures [ref Termtab.empty] (fn () =>
           within walked_tables
             (if keeps_walks then
                [memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
                   (fn _ => ref (Redblackmap.mkDict compare_sides))]
              else [])
             (fn () =>
               within sides [ref (Redblackmap.mkDict compare_sides)]
                 (fn () => with_own_refusals f))))

  (* A term met while another is simplified is left to the traversal,
     which returns to the result, unless a condition or a witnessed rule
     needs it: a chain of read statements does not nest. *)
  val read_statements_name = "READ_STATEMENTS"

  fun read_waiting {last, declined} (conv : term list -> conv) stack term =
    let
      fun waiting [] = (declined (); raise nothing_to_read)
        | waiting ((refusal : refusal) :: larger) =
            if Term.aconv term (#term refusal) then
              (refusal, larger)
            else waiting larger
      val ({context, theorems, ...}, larger) = waiting (current refusals)
      val _ = ThreadLocal.set (refusals, larger)
      val outer = current readings
      val level = level_under stack
      val number = number_met ()
      val nested =
        case outer of
            [] => false
          | (reading : reading) :: _ => #level reading = level
      fun simplify admitted =
        let
          val theorem =
            within readings
              ({term = term, context = context, level = level,
                admitted = admitted} :: outer)
              (fn () => conv stack term)
        in
          if Term.aconv (boolSyntax.rhs (Thm.concl theorem)) term then
            raise nothing_to_read
          else theorem
        end
        handle Conv.UNCHANGED => raise nothing_to_read
      fun failed table =
        table :=
          Termtab.update
            (term, as_met (theorems, stack) (met_since number)) (!table)
    in
      if nested then raise nothing_to_read
      else
        ((if last then simplify true
          else simplify false handle HOL_ERR _ => simplify true)
         handle e as HOL_ERR _ =>
           (List.app failed (current failures); raise e))
    end

  (* [declined] is called where a term is only looked at. *)
  fun read_or_rewrite (position as {last, declined = _}) conv stack term =
    if bounded_membership term then
      rewrite_bounded_membership (conv stack) term
      handle HOL_ERR _ =>
        read_waiting {last = last, declined = fn () => ()} conv stack term
    else read_waiting position conv stack term

  (* The last procedure's turn at a term that the others have left as it is,
     and before them the traversal. *)
  fun read_last position conv stack term =
    read_or_rewrite position conv stack term
    handle error as HOL_ERR _ => (note_walked stack term; raise error)

  fun read_statements_ss position =
    simpLib.dproc_ss
      (Traverse.REDUCER
         {name = SOME "read statements",
          initial = read_statement_context,
          addcontext = fn (context, _) => context,
          apply = fn {conv, stack, ...} =>
            (if #last position then read_last else read_or_rewrite)
              position conv stack})
    |> simpLib.name_ss read_statements_name

  (* The simplifier charges each procedure for each term it is asked
     about, and few terms wait: asked in the turn of [reducer], the last
     one, the read statements and the memberships cost nothing where none
     does. *)
  fun then_reading reducer =
    let
      val {name, initial, addcontext, apply} = Traverse.dest_reducer reducer
    in
      Traverse.REDUCER
        {name = name, initial = initial, addcontext = addcontext,
         apply = fn arguments =>
           let
             val decide = apply arguments
             val {conv, stack, ...} = arguments
           in
             fn term =>
               decide term
               handle HOL_ERR _ =>
                 read_last {last = true, declined = fn () => ()}
                   conv stack term
           end}
    end
end

local
  open Portable.HOLSusp

  (* A condition that a rule's premise poses, for the tests of
     witness_subgoaler_with.  [applied] has the variables it applies. *)
  type condition =
    {term : term, exists : bool, size : int susp, applied : term set susp}

  fun read_condition term : condition =
    let
      fun is_applied subterm =
        is_comb subterm andalso is_var (fst (strip_comb subterm))
    in
      {term = term, exists = boolSyntax.is_exists term,
       size = delay (fn () => Term.term_size term),
       applied =
         delay
           (fn () =>
             HOLset.fromList Term.compare
               (map (fst o strip_comb) (find_terms is_applied term)))}
    end

  (* Whether [bigger] is a larger instance of [smaller] that keeps the
     variables [fixed]. *)
  fun larger fixed (smaller : condition) (bigger : condition) =
    #exists smaller andalso
    force (#size smaller) < force (#size bigger) andalso
    Lib.can (Term.match_terml [] (force fixed) (#term smaller))
      (#term bigger)

  (* Whether a condition is an instance of [earlier] that keeps the
     variables [earlier] applies. *)
  fun restates (earlier : condition) (condition : condition) =
    #exists earlier andalso
    Lib.can (Term.match_terml [] (force (#applied earlier)) (#term earlier))
      (#term condition)

  (* Whether a condition has a free variable that is not in [outer]. *)
  fun opened outer ({term, exists, ...} : condition) =
    exists andalso
    List.exists (fn variable => not (HOLset.member (force outer, variable)))
      (Term.free_vars term)

  (* The conditions pending on [stack], the latest first, and what they say
     of each other: a condition is larger than an earlier one ([grown]),
     restates an earlier one ([restated]), or was opened under earlier ones
     ([nested]).  [fixed] has the variables of the hypotheses of
     [context_thms], and [outer] those of the outermost condition too. *)
  datatype pending =
    Pending of
      {context_thms : thm list, stack : term list, conditions : condition list,
       fixed : term set susp, outer : term set susp,
       grown : bool susp, restated : bool susp, nested : bool susp,
       older : pending option}

  fun none_pending context_thms =
    let
      val fixed =
        delay
          (fn () =>
            Term.FVL (List.concat (map Thm.hyp context_thms))
              Term.empty_tmset)
      val no = delay (fn () => false)
    in
      Pending
        {context_thms = context_thms, stack = [], conditions = [],
         fixed = fixed, outer = fixed, grown = no, restated = no,
         nested = no, older = NONE}
    end

  fun add_pending stack
        (older as Pending {context_thms, conditions, fixed, outer, grown,
                           restated, nested, ...}) =
    let
      val condition = read_condition (hd stack)
      val first = null conditions
      fun or_older relates known =
        delay (fn () => List.exists relates conditions orelse force known)
    in
      Pending
        {context_thms = context_thms, stack = stack,
         conditions = condition :: conditions, fixed = fixed,
         outer =
           if first then
             delay (fn () => Term.FVL [#term condition] (force fixed))
           else outer,
         grown = or_older (fn earlier => larger fixed earlier condition) grown,
         restated =
           or_older (fn earlier => restates earlier condition) restated,
         nested =
           delay
             (fn () =>
               not first andalso (opened outer condition orelse force nested)),
         older = SOME older}
    end

  (* A premise's conditions stay pending for all that is simplified under
     it, so most of [stack] is in [known], what was read last. *)
  fun read_pending known context_thms stack =
    let
      fun recall NONE _ = NONE
        | recall (SOME (pending as Pending {stack, older, ...})) wanted =
            if Portable.pointer_eq (stack, wanted) then SOME pending
            else recall older wanted
      val usable =
        case known of
            SOME (Pending {context_thms = thms, ...}) =>
              if Portable.pointer_eq (thms, context_thms) then known else NONE
          | NONE => NONE
      fun read stack =
        case recall usable stack of
            SOME pending => pending
          | NONE =>
              if null stack then none_pending context_thms
              else add_pending stack (read (tl stack))
    in
      read stack
    end

  (* [stack] without [term], sharing the part below it. *)
  fun stack_without _ [] = []
    | stack_without term (stack as condition :: older) =
        let val rest = stack_without term older
        in
          if Term.aconv condition term then rest
          else if Portable.pointer_eq (rest, older) then stack
          else condition :: rest
        end
in
fun witness_subgoaler_with charge (arithmetic : Traverse.ssolver)
      : Traverse.subgoaler =
  let
    (* A rule whose condition holds an instance of its own left-hand side
       fires again while that condition is simplified, with a larger
       condition each time: map_inj_on's
       [?f. MAP f xs = MAP f ys /\ ...] on its own [MAP f xs = MAP f ys],
       through MAP_MAP_o.  A condition that is a strictly larger instance
       of an existential condition pending on the stack is not simplified
       further once the stack holds such a regrowth already, which cuts
       that recursion; it is still discharged from the context directly.
       The first regrowth is simplified: a rule may well discharge it
       ([!j n. r j (g n)] does [?j. r j (g b)] under [?k. r k b]).  The
       later ones need not grow in turn -- each may bind a fresh variable
       where the one before held a term -- so any one of them counts.
       The variables of the goal's assumptions are fixed in the instance
       test: a condition about [g b] where one about [b] is pending is
       another condition, not a larger one. *)
    fun regrows (Pending {fixed, conditions, grown, ...}) condition =
      force grown andalso
      List.exists (fn earlier => larger fixed earlier condition) conditions
    (* Simplifying an existential condition simplifies its conjuncts at
       the variable it binds, and a rule firing there brings a condition
       of its own about that variable: INJ_MAP_EQ's
       [?f. INJ f .. /\ MAP f l1 = MAP f l2] at an assumption's list
       equation fires again at [MAP f l1 = MAP f l2], with
       [?f'. .. MAP f' (MAP f l1) ..], and so on, none of them an
       instance of the one before, whose terms the assumption fixes.
       Isabelle never simplifies such a condition: its solver answers a
       rule's premises in turn, and a premise about a schematic no
       earlier premise instantiated waits for that answer.

       A condition is about an opened variable when it has a free
       variable that neither the outermost pending condition nor the
       context's hypotheses have: one the traversal opened from a
       binder on the way down, whatever its name.  The first such
       condition is still simplified, as simplification may well prove
       it ([?y. MEM y [x]] by MEM and one-point).  The descent is cut at
       such a condition under another one, as the loop above produces;
       that condition is only discharged from the context, and only
       when it restates a pending existential condition at other
       terms, the variables it applies as functions kept: [l1] may
       become [MAP f l1], and the witness [g] the next one [f].  That
       is the chain's shape.  As with a regrowth, the first
       restatement is still simplified, since a rule may prove it:
       from [P1 x ==> C], [Q1 x y ==> P1 x], [Q1 (g y) y' ==> Q1 x y]
       and [MEM z [w] ==> Q1 (g v) w] Isabelle's simp proves [C], the
       last rule proving [Q1 (g y) y'], which restates [Q1 x y].  A
       restatement under one is cut.  An opened condition of any other
       shape is a rule's premise about a variable an earlier rule
       bound, and is simplified, as Isabelle's simp proves [C] from
       [P1 x ==> C], [Q1 x y ==> P1 x] and [MEM z [y] ==> Q1 x y],
       and, the
       predicates being variables, from [P1 x ==> C],
       [Q1 x y ==> P1 x], [Q2 y y' ==> Q1 x y] and
       [MEM z [w] ==> Q2 v w]: [Q2 y y'] restates no [Q1 x y]. *)
    fun speculative (Pending {outer, conditions, nested, restated, ...})
          condition =
      force nested andalso force restated andalso
      opened outer condition andalso
      List.exists (fn earlier => restates earlier condition) conditions
    val known = ref (NONE : pending option)
    fun awaits_pending context_thms stack term =
      boolSyntax.is_exists term andalso
      let
        val condition = read_condition term
        (* Cond_rewr puts the condition itself on the stack it hands on. *)
        val pending =
          read_pending (!known) context_thms (stack_without term stack)
      in
        known := SOME pending;
        regrows pending condition orelse speculative pending condition
      end
    fun discharge (prover_ctxt as {recurse, context_thms, stack}
                     : Traverse.simp_prover_ctxt) term =
      if awaits_pending context_thms stack term then
        case contextual_witness charge NONE context_thms term of
            SOME theorem => Drule.EQT_INTRO theorem
          | NONE =>
              raise ERR "witness_subgoaler"
                "condition regrows or awaits a pending one"
      else
      let
        val reduction = recurse term
        val reduced = boolSyntax.rhs (Thm.concl reduction)
        fun simplify condition =
          let
            val _ = charge searchBudget.Normalization
            val theorem = recurse condition
          in
            if Term.aconv (boolSyntax.rhs (Thm.concl theorem))
                 boolSyntax.T
            then SOME (Drule.EQT_ELIM theorem)
            else NONE
          end
          handle Portable.Interrupt => raise Portable.Interrupt
               | e as searchBudget.LimitReached _ => raise e
               | HOL_ERR _ => NONE
      in
        if Term.aconv reduced boolSyntax.T then reduction
        else
          case contextual_witness charge
                 (SOME {provable = K true, prove = simplify}) context_thms
                 reduced of
              SOME theorem =>
                Thm.TRANS reduction (Drule.EQT_INTRO theorem)
            | NONE =>
                (* An arithmetic literal that simplification took out
                   of arithmetic -- [0 < LENGTH l] to [l <> []] -- is
                   offered to the arithmetic solver as it stands, which
                   can still decide it from the context; the solvers
                   get the reduced condition if it cannot. *)
                if linarithDecomp.is_relevant term andalso
                   not (linarithDecomp.is_relevant reduced)
                then
                  (Drule.EQT_INTRO (#solve arithmetic prover_ctxt term)
                   handle HOL_ERR _ => reduction)
                else reduction
      end
  in
    fn (prover_ctxt : Traverse.simp_prover_ctxt) => fn term =>
      if is_read_at term then read_at prover_ctxt term
      else if is_walked term then walked prover_ctxt term
      else if is_unturned term then unturned term
      else with_own_refusals (fn () => discharge prover_ctxt term)
  end

val witness_subgoaler : Traverse.subgoaler =
  memoUtil.per_thread_function (fn () =>
    witness_subgoaler_with (fn _ => ()) linarithLib.linarith_solver)
end

fun witness_subgoaler_budgeted ctxt budget =
  witness_subgoaler_with (searchBudget.charge budget)
    (linarithLib.linarith_solver_budgeted ctxt budget)

(* Isabelle keeps a set and a predicate apart by type: [x : A] for a
   set [A], [P x] for a predicate [P], whose set [{x. P x}] is
   [Collect P], and [mem_Collect_eq] reads a membership in it as [P x].
   HOL4's sets are predicates, so one variable is both, and a goal can
   reach the simplifier in both spellings: [\y. P y] contracts to [P]
   at a set argument, a rule about that argument reads it as [y IN P],
   and that never meets the [P y] beside it.  A variable the goal
   applies is a predicate, and a membership in it is read as its
   application, as Isabelle reads [Collect P], whose builder [{y | P y}]
   is the set [P]; a variable the goal only uses as a set keeps its
   memberships.  The goal is the simplified one:
   [simplifying_goal] names its predicates, and keeps the terms it reads
   (see read_at) apart, per thread, for the duration of its
   simplification.  It names the simpset too, unless that has a rewrite
   limit, for the answers that are kept from one goal to the next. *)
local
  (* NONE outside a goal's simplification. *)
  type simplification =
    {predicates : term list, simpset : simpLib.simpset option}
  val simplification : simplification option ThreadLocal.t =
    ThreadLocal.new ()
  fun current () = Option.join (ThreadLocal.get simplification)
in
  fun in_simplification () = isSome (current ())

  fun goal_predicates () =
    case current () of
        SOME {predicates, ...} => predicates
      | NONE => []

  fun goal_simpset () =
    case current () of
        SOME {simpset, ...} => simpset
      | NONE => NONE

  (* Whether the goal being simplified reads its memberships in [set];
     outside a goal's simplification, any variable may be one of the
     goal's predicates. *)
  fun goal_reads set =
    case current () of
        SOME {predicates, ...} => boolSyntax.tmem set predicates
      | NONE => true

  (* An assumption, including a stripped premise, can install a named
     fragment for just one traversal. It may bring its own counters.
     Notice such markers in the same pass that finds the predicates. *)
  val fragment_marker = Term.prim_mk_const {Thy="marker", Name="FRAG"}
  fun inspect_goal (assumptions, conclusion) =
    let
      val local_rules = ref false
      fun applied bound term found =
        case Term.dest_term term of
            COMB (operator, operand) =>
              (if same_const fragment_marker operator then local_rules := true
               else ();
               applied bound operand
                (applied bound operator
                   (if is_var operator andalso
                       not (boolSyntax.tmem operator bound) andalso
                       type_of term = Type.bool
                    then HOLset.add (found, operator)
                    else found)))
          | LAMB (variable, body) => applied (variable :: bound) body found
          | _ => found
      val found = List.foldl (fn (term, set) => applied [] term set)
                    Term.empty_tmset (conclusion :: assumptions)
    in (HOLset.listItems found, !local_rules) end

  fun applied_predicates goal = #1 (inspect_goal goal)

  (* Both questions recur at each step of a search, with the same
     simpset. Neither depends on the state of a bounded rewrite. *)
  val traversal_flags =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (fn ss =>
           let
             val {history,limit,excluded} = simpLib.dest_simpset ss
             fun beta (simpLib.FRAGMENT {fragment,...}) =
                   List.exists (fn {cd,...} => #name cd = "BETA_CONV")
                     (#convs (simpLib.dest_ssfrag fragment))
               | beta _ = false
           in {limited = Option.isSome limit, beta = List.exists beta history,
               history = history, excluded = excluded}
           end))

  fun simplifying_goal ss (tactic : tactic) goal ctxt =
    let
      val outer = current ()
      val (predicates,local_rules) = inspect_goal goal
      val simpset =
        if local_rules orelse #limited (traversal_flags ss) then NONE
        else SOME ss
    in
      Portable.finally
        (fn () => ThreadLocal.set (simplification, outer))
        (fn () =>
           (ThreadLocal.set
              (simplification,
               SOME {predicates = predicates, simpset = simpset});
            with_witnesses_last
              (fn () =>
                 with_own_trials
                   (fn () =>
                      with_own_reading
                        {keeps_walks = Option.isSome simpset}
                        (fn () => tactic goal ctxt))))) ()
    end
end

(* The simplifier proves a rewrite's side condition by simplifying it,
   and a search simplifies its assumptions afresh at every step, so the
   same condition comes before the subgoaler again and again under the
   same context; most of those times it is not provable, which is the
   expensive answer.  The subgoaler's equation for a condition is a
   function of the simpset, the condition, the side conditions it is
   proved within, the context theorems and the goal's predicates
   ([goal_predicates]), so a subgoaler that serves
   one simpset keeps them for the 8 contexts most recently asked about,
   by condition and then by the side conditions above it.  Those are
   not part of the context's key: simplifying one condition asks about
   the conditions of the rewrites inside it, each under a deeper stack,
   and were each stack a context of its own they would push the outer
   condition's answer out before it is asked for again.  An equation is
   reused only where its hypotheses are the context's.

   A condition that is an equation is one question whichever way round
   it is stated, and it comes both ways round: a rule met again with
   its arguments exchanged states its condition the other way round.
   Its answer is kept under one orientation and read either way.  The
   side conditions above it are compared as they are stated, as the
   simplifier's loop check compares them, except the condition itself,
   which the simplifier puts there and which is read either way round as
   the question is.

   A simpset with a rewrite limit gets no memory: the simplifier answers
   a condition it ran out of rewrites on as it stands, and that answer
   would outlast the limit. Likewise, callers avoid this cache for
   counted rewrites: a condition may have spent a use of one.
   Nor do we want to remember an answer that the work budget cut
   short (see [keeping_answers_unless]). *)

(* A table of answers for each of the 8 contexts most recently asked
   about, contexts being told apart by [same]. *)
fun answers_in_context same =
  let
    val tables =
      memoUtil.answer_tables 8
        (fn (predicates, statements) => fn (predicates', statements') =>
           Lib.list_eq Term.aconv predicates predicates' andalso
           same statements statements')
  in
    fn theorems => tables (goal_predicates (), theorems)
  end

(* An answer is kept where finding it took [least] conditions or more,
   itself among them. *)
fun remembering_subgoaler reuse {same, least} (subgoaler : Traverse.subgoaler)
    : Traverse.subgoaler =
  let
    (* Handle our own congruence here, outside the answer cache. Otherwise
       keep the incoming handler, including any installed by WITNESSED. *)
    val on_walked = if reuse then walked else subgoaler
    val tables = answers_in_context same
    (* How many conditions had no answer kept. *)
    val sought = ref 0
    fun question term =
      case Lib.total boolSyntax.dest_eq term of
          SOME (left, right) =>
            if Term.compare (right, left) = LESS then
              boolSyntax.mk_eq (right, left)
            else term
        | NONE => term
    (* The side conditions above one that asks [asked], itself among them,
       each that asks the same the other way round read as [asked]. *)
    fun above asked stack =
      case Lib.total boolSyntax.dest_eq asked of
          NONE => stack
        | SOME (left, right) =>
            let val mirrored = boolSyntax.mk_eq (right, left)
            in
              map (fn held => if Term.aconv held mirrored then asked else held)
                stack
            end
    val unanswered = Redblackmap.mkDict (Lib.list_compare Term.compare)
    (* The recorded equation answers [term] or its mirror image. *)
    fun restated term answer =
      let val asked = boolSyntax.lhs (Thm.concl answer)
      in
        if Term.aconv term asked then
          Thm.TRANS (Thm.ALPHA term asked) answer
        else
          let val (left, right) = boolSyntax.dest_eq term
          in
            Thm.TRANS (Drule.ISPECL [left, right] boolTheory.EQ_SYM_EQ)
              (Thm.TRANS
                 (Thm.ALPHA (boolSyntax.mk_eq (right, left)) asked)
                 answer)
          end
      end
  in
    fn (prover as {stack, context_thms, ...} : Traverse.simp_prover_ctxt) =>
      fn term =>
        if is_walked term then on_walked prover term
        else if not (isSome (goal_simpset ())) then subgoaler prover term
        else let
          val table = tables context_thms
          val asked = question term
          val conditions = above asked stack
          fun recorded () =
            Option.getOpt (Termtab.lookup (!table) asked, unanswered)
          fun under_these answers =
            Option.getOpt (Redblackmap.peek (answers, conditions), [])
          val earlier = !sought
          fun find () = (sought := earlier + 1; subgoaler prover term)
          fun keep answer =
            if !sought - earlier < least then ()
            else
              let val answers = recorded ()
              in
                table :=
                  Termtab.update
                    (asked,
                     Redblackmap.insert
                       (answers, conditions, answer :: under_these answers))
                    (!table)
              end
        in
          answered
            {usable = memoUtil.within_hypotheses context_thms,
             reuse = restated term, keep = keep}
            (under_these (recorded ())) find
        end
  end

(* A goal that a search splits off has the assumptions of the goal before
   it, and what was split off in front of them or behind them.  What two
   goals have in common at the front is set aside first: it can be long. *)
fun same_in_any_order statements statements' =
  memoUtil.same_statements statements statements' orelse
  let
    fun apart (this :: rest, that :: rest') =
          if Portable.pointer_eq (this, that) then apart (rest, rest')
          else (this :: rest, that :: rest')
      | apart both = both
    val (own, others) = apart (statements, statements')
    fun among those this =
      List.exists
        (fn that =>
           Portable.pointer_eq (this, that) orelse
           Term.aconv (Thm.concl this) (Thm.concl that))
        those
  in
    length own = length others andalso
    List.all (among others) own andalso List.all (among own) others
  end

(* A search's simplification steps get the remembering subgoaler, one
   for each simpset they simplify with, which is the same simpset at
   every step of a search.  Without a subgoaler of its own a condition is
   only simplified.  That is cheap for most conditions, but one can have
   others within it to any depth, so only the answers that took the work
   of sixteen conditions are kept: what an attempt that was cut short has
   to do anew is then a small part of what it did.  A simpset that has no
   solvers either is left so, for the simplifier to see that it does not
   read the context. *)
val remembering_with_reads =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8
      (fn (r,ss) => fn (r',ss') => r = r' andalso Portable.pointer_eq (ss,ss'))
      (fn (reuse,ss) =>
         let
           val {subgoaler, solvers, ...} = simpLib.traverseconfig_for_ss ss
           fun with_answers how subgoaler =
             let val answer = remembering_subgoaler reuse how subgoaler in
               simpLib.set_subgoaler answer
                 (if not reuse then ss
                  else simpLib.++ (ss, simpLib.SSFRAG
                    {name=NONE, ac=[], convs=[], dprocs=[], filter=NONE,
                     rewrs=[], congs=[walked_congruence]}))
             end
         in
           case (subgoaler, #limit (simpLib.dest_simpset ss)) of
               (SOME subgoaler, NONE) =>
                 with_answers {same = memoUtil.same_statements, least = 1}
                   subgoaler
             | (NONE, NONE) =>
                 if null solvers then ss
                 else
                   with_answers {same = same_in_any_order, least = 16} #recurse
             | _ => ss
         end))

fun remembering_simpset ss = remembering_with_reads (false,ss)

(* HOL4's COND_CONG simplifies both branches of a conditional as well as
   its condition.  A recursive equation whose right-hand side is a
   conditional -- how an interval or an iteration is ordinarily stated --
   then rewrites its own unfolding without end: the branch holds an
   instance of the rule's own left-hand side, and rewriting it produces
   another.  Isabelle states such equations and rewrites with them, which
   its weak conditional congruence -- the condition simplified, the
   branches left alone -- is what allows.  Nothing short of that helps:
   the unfolding is licensed by the rule alone, so a congruence that
   descends into the branches at all diverges, whether or not it carries
   the condition down with it.  This layer follows Isabelle; the branch
   reasoning comes back from the case split, split_ss below.

   A congruence belongs to a fragment and a fragment is replaced whole,
   so the three other congruences of CONG_ss are restated here. *)
local
  infix THEN
  val op THEN = Tactical.THEN
in
val cond_weak_cong =
  prove
    (``!condition simplified left right.
         (condition = simplified) ==>
         ((if condition then left else right) =
          (if simplified then left else right))``,
     Tactical.REPEAT Tactic.GEN_TAC THEN
     Tactic.DISCH_TAC THEN
     Rewrite.ASM_REWRITE_TAC [])
end

(* src/HOL/Set.thy:461,471 @ f7e02b7e.  [ball_cong_simp] and
   [bex_cong_simp] are default congruences there, so the body of a
   bounded quantifier is simplified with its bound in context.  HOL4
   spells a bounded quantifier unfolded -- [EXISTS_MEM] states
   [EXISTS P l] as [?e. MEM e l /\ P e], [IN_IMAGE] leaves the
   membership on the other side of the conjunction -- so the rules have
   to be stated of the conjunction the quantifier binds, once per
   membership and once per side.

   With the membership on the left the existential is Isabelle's
   [?x:A. P x], and the rule is [bex_cong_simp] itself: the container is
   simplified, the body with the membership in context, and the
   membership is left as it stands.  Isabelle's [Bex] has no membership
   to rewrite, so the rules stated of the bounded quantifier --
   [bex_simps]' image and insert clauses, EXISTS_IN_IMAGE_AUTO and
   EXISTS_MEM_CONS_AUTO here -- meet it before anything else does.  HOL4
   has rewrites of the membership itself (IN_IMAGE, IN_INSERT, MEM
   over a cons), and simplified first, as a child-first traversal
   would, the membership becomes an existential or a disjunction those
   rules no longer match.  The membership is rewritten afterwards, by
   the reducer below, once the rules at the quantifier have had their
   turn.

   With the membership on the right the body is the context the
   membership simplifies in, which is where an assumption constraining
   the elements that answer an equation gets to fire.  Isabelle has no
   such quantifier: the side is HOL4's own spelling, and the membership
   is what is simplified there.

   What neither rule may be stated of is every conjunction, which is
   Isabelle's [conj_cong]: Isabelle declines to make that a default
   congruence, and stated of every conjunction it gives each conjunctive
   side condition of a rewrite a context, which drives ring rewriting
   (the four-square identity of the algebra corpus) far past its
   budget.  Keeping the bound rigid is the source's own shape: a
   bounded quantifier is what Isabelle carries a congruence for.  It
   also keeps the rule away from
   an existential a *rewrite* is conditional on -- [submonoid_element]
   in src/algebra states [x IN H] under [?h. h << g /\ ...], whose
   conjuncts are not a bound on the variable -- where opening the body
   re-enables the rewrite that raised the condition and the search
   recurses to the conditional depth.

   The last premise of the membership-on-the-right rule is what keeps it
   from taking the conjunction away from everything else.  A congruence
   decides the descent at the node it matches, so without it the
   conjunction under the quantifier would never again be a term the
   rewrites and the caller's own congruences see.  Handing the rebuilt
   conjunction back to the traversal restores that, at one further pass
   over a body that is already in normal form.

   The bounded universal needs nothing: it unfolds to an implication,
   which [IMP_CONG] below already opens.  [ball_cong_simp] stated of the
   universal the way [bex_cong_simp] is stated of the existential would
   cost every bounded universal the higher-order congruence's matching
   and rebuilding, where [IMP_CONG] matches first-order; a universal
   rule stated of the quantifier meets the rewritten membership through
   its view. *)
local
  infix THEN
  val op THEN = Tactical.THEN

  val element = Term.mk_var ("element", Type.alpha)
  val boolean = Type.alpha --> Type.bool

  fun membership_bounds element =
    [listSyntax.mk_mem
       (element, Term.mk_var ("elements", listSyntax.mk_list_type Type.alpha)),
     Term.mk_comb
       (boolSyntax.mk_icomb
          (Term.prim_mk_const {Thy = "bool", Name = "IN"}, element),
        Term.mk_var ("elements", boolean))]

  fun apply f = Term.mk_comb (f, element)
  fun quantify statement = boolSyntax.mk_forall (element, statement)
  val body = Term.mk_var ("body", boolean)
  val simplified_body = Term.mk_var ("simplified_body", boolean)

  (* The membership on the right: the body is simplified on its own, the
     membership with the simplified body in context, and the conjunction
     they rebuild is handed back to the traversal. *)
  fun bound_after_cong bound =
    let
      val simplified_bound = Term.mk_var ("simplified_bound", boolean)
      val rebuilt = Term.mk_var ("rebuilt", boolean)
      val body_alone =
        quantify (boolSyntax.mk_eq (apply body, apply simplified_body))
      val bound_in_context =
        quantify
          (boolSyntax.mk_imp
             (apply simplified_body,
              boolSyntax.mk_eq (bound, apply simplified_bound)))
      val handed_back =
        quantify
          (boolSyntax.mk_eq
             (boolSyntax.mk_conj
                (apply simplified_body, apply simplified_bound),
              apply rebuilt))
      val statement =
        boolSyntax.list_mk_imp
          ([body_alone, bound_in_context, handed_back],
           boolSyntax.mk_eq
             (boolSyntax.mk_exists
                (element, boolSyntax.mk_conj (apply body, bound)),
              boolSyntax.mk_exists (element, apply rebuilt)))
    in
      prove
        (statement,
         Tactic.DISCH_TAC THEN
         Tactic.DISCH_TAC THEN
         Thm_cont.DISCH_THEN
           (fn equation => Rewrite.REWRITE_TAC [Conv.GSYM equation]) THEN
         Tactic.AP_TERM_TAC THEN
         Tactic.ABS_TAC THEN
         Rewrite.ASM_REWRITE_TAC [] THEN
         Tactic.ASM_CASES_TAC (apply simplified_body) THEN
         Tactic.RES_TAC THEN
         Rewrite.ASM_REWRITE_TAC [])
    end

  (* The membership on the left: [bex_cong_simp]. *)
  fun bound_first_cong bound =
    let
      val elements = hd (Term.free_vars (Term.rand bound))
      val simplified_elements =
        Term.mk_var ("simplified_elements", Term.type_of elements)
      val simplified_bound =
        Term.subst [elements |-> simplified_elements] bound
      fun node b f =
        boolSyntax.mk_exists (element, boolSyntax.mk_conj (b, apply f))
      val statement =
        boolSyntax.list_mk_imp
          ([boolSyntax.mk_eq (elements, simplified_elements),
            quantify
              (boolSyntax.mk_imp
                 (simplified_bound,
                  boolSyntax.mk_eq (apply body, apply simplified_body)))],
           boolSyntax.mk_eq
             (node bound body, node simplified_bound simplified_body))
    in
      prove
        (statement,
         Thm_cont.DISCH_THEN Tactic.SUBST_ALL_TAC THEN
         Tactic.DISCH_TAC THEN
         Tactic.AP_TERM_TAC THEN
         Tactic.ABS_TAC THEN
         Tactic.ASM_CASES_TAC simplified_bound THEN
         Tactic.RES_TAC THEN
         Rewrite.ASM_REWRITE_TAC [])
    end
in
val bounded_exists_congs =
  List.concat
    (map (fn bound => [bound_first_cong bound, bound_after_cong bound])
       (membership_bounds element))
end

exception bounded_membership_context

local
  val turned_down : (unit -> unit) ThreadLocal.t = ThreadLocal.new ()
  fun current () = Option.getOpt (ThreadLocal.get turned_down, fn () => ())
in
  (* [f ()], whose simplifications are charged to [budget].  It has back
     what [bounded_membership_reducer] is charged for the terms it turns
     down.  The reducer cannot be told the budget: aesop's simpset holds
     it, and to replace it there would cost each call more than a
     simplification. *)
  fun giving_back budget f =
    let val outer = current ()
    in
      Portable.finally (fn () => ThreadLocal.set (turned_down, outer))
        (fn () =>
           (ThreadLocal.set
              (turned_down, fn () =>
                 searchBudget.refund budget searchBudget.Normalization);
            f ())) ()
    end

  fun turn_down () = current () ()
end

(* For a simpset without the read statements, in whose turn
   [read_or_rewrite] rewrites the membership. *)
val bounded_membership_reducer =
  Traverse.REDUCER
    {name = SOME "bounded membership",
     initial = bounded_membership_context,
     addcontext = fn (context, _) => context,
     apply = fn {conv, stack, ...} => fn term =>
       if bounded_membership term then
         rewrite_bounded_membership (conv stack) term
       else
         (turn_down ();
          raise ERR "bounded_membership_reducer"
            "not a bounded existential")}

fun weak_cong_ss dprocs = simpLib.named_merge_ss "CONGWEAK"
  [simpLib.SSFRAG
     {name = NONE,
      congs =
        [Rewrite.REWRITE_RULE [Conv.GSYM boolTheory.AND_IMP_INTRO]
           boolTheory.IMP_CONG,
         cond_weak_cong,
         boolTheory.RES_FORALL_CONG,
         boolTheory.RES_EXISTS_CONG],
      convs = [], rewrs = [], filter = NONE, ac = [], dprocs = dprocs},
   (* Later premises use the functions computed by earlier premises.
      The ordinary congruence opener cannot thread these instantiations. *)
   simpLib.threaded_cong_ss bounded_exists_congs]

(* HOL4's list-equation procedure is the analogue of the one src/HOL/
   List.thy installs over [append1_eq_conv], [append_same_eq] and
   [same_append_eq]: cancelling a common prefix or suffix of an
   equation is a step no rewrite set takes by itself, and both sides
   want it.  HOL4's reaches it through a normal form the layer does not
   share -- it left-nests an append and turns a trailing cons into a
   singleton append -- and it leaves the term renested even when
   nothing cancelled, which is how a goal arrives at a source rule in a
   spelling the rule cannot read.  Running it and then putting the
   result back into the source's spelling keeps the cancellation and
   drops the normal form; a run that only renested becomes no step at
   all, and the fragment says so rather than reporting progress it did
   not make. *)
val source_spelling_conv =
  Rewrite.PURE_REWRITE_CONV
    [Conv.GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]

fun list_equation_conv term =
  let
    val cancelled = listSimps.LIST_EQ_SIMP_CONV term
    val respelled =
      Thm.TRANS cancelled
        (source_spelling_conv (boolSyntax.rhs (Thm.concl cancelled)))
      handle Conv.UNCHANGED => cancelled
  in
    if aconv (boolSyntax.rhs (Thm.concl respelled)) term then
      raise Conv.UNCHANGED
    else respelled
  end

val list_equation_ss =
  simpLib.name_ss "AUTO list EQ"
    (simpLib.conv_ss
       {name = "SOURCE_LIST_EQ_CONV",
        trace = 2,
        key =
          SOME ([],
                let
                  val left =
                    mk_var ("l1", listSyntax.mk_list_type Type.alpha)
                in
                  boolSyntax.mk_eq (left, mk_var ("l2", type_of left))
                end),
        conv = K (K list_equation_conv)})

(* Two spellings of one statement reach a rewrite as two terms.
   Isabelle never meets the difference -- its rule and its goal are
   stated in the same theory and already agree on the order of a
   conjunction and the side an equation is written on, so its
   simplifier needs no ordering step and carries none: [conj_ac],
   [disj_ac] and [eq_ac] are all stated in HOL.thy and none of them is
   [simp] there.  A translated goal does meet it, because the HOL4
   result answering the source's states the same fact in its own order,
   and what is left is an equivalence between a term and a permutation
   of itself.

   Ordering the goal instead is not open to this layer.  A conjunction
   carries its left conjuncts into the right one's context -- that is
   what [rev_conj_cong] is, and the corpus names it -- so reordering a
   conjunction takes away the context a conditional rewrite is
   discharged in.  So the permutation is *decided* rather than imposed:
   the two sides are ordered privately, and if they agree the
   equivalence is closed.  The goal is either proved or untouched, and
   no term anywhere is reordered. *)
local
  val permutation_frag =
    simpLib.SSFRAG
      {name = SOME "AUTOPERMNF",
       convs = [], congs = [], filter = NONE, dprocs = [],
       ac = [(boolTheory.CONJ_ASSOC, boolTheory.CONJ_COMM),
             (boolTheory.DISJ_ASSOC, boolTheory.DISJ_COMM)],
       rewrs = [(NONE, boolTheory.EQ_SYM_EQ)]}
  val permutation_ss = simpLib.mk_simpset [permutation_frag]
in
  fun ordered term =
    simpLib.SIMP_CONV permutation_ss [] term
    handle Conv.UNCHANGED => Thm.REFL term
end

(* Isabelle's [imp_disjL], a seed, turns [!x. x = a \/ P x ==> Q x]
   into [!x. (x = a ==> Q x) /\ (P x ==> Q x)], and the one-point rule
   that would read off [Q a] then meets a conjunction it does not enter:
   neither system's simpset distributes a quantifier over a conjunction
   (all_conj_distrib, HOL.thy:1127, is not simp there).  Distributing
   every such quantifier costs more than it saves -- with FORALL_AND_THM
   ambient, 40 corpus goals take more inferences and no outcome changes
   (2026-12-20) -- so a universal is split only where a conjunct is an
   implication from an equation that fixes its variable, which the
   split hands to the unwinding conversions. *)
fun fixes_variable variable premise =
  List.exists
    (fn equation =>
       case Lib.total boolSyntax.dest_eq equation of
           SOME (left, right) =>
             (aconv left variable andalso not (free_in variable right))
             orelse
             (aconv right variable andalso not (free_in variable left))
         | NONE => false)
    (boolSyntax.strip_conj premise)

fun one_point_conjunct variable conjunct =
  case Lib.total boolSyntax.dest_imp_only conjunct of
      SOME (premise, _) => fixes_variable variable premise
    | NONE => false

fun forall_one_point_conv term =
  let
    val (variable, body) = boolSyntax.dest_forall term
    val conjuncts = boolSyntax.strip_conj body
  in
    if length conjuncts > 1 andalso
       List.exists (one_point_conjunct variable) conjuncts
    then Conv.FORALL_AND_CONV term
    else raise ERR "forall_one_point_conv" "no one-point conjunct"
  end

val forall_one_point_ss =
  simpLib.name_ss "AUTO forall one-point"
    (simpLib.conv_ss
       {name = "FORALL_ONE_POINT_CONV",
        trace = 2,
        key =
          SOME ([],
                Term.mk_comb
                  (boolSyntax.universal,
                   mk_var ("predicate", Type.alpha --> Type.bool))),
        conv = K (K forall_one_point_conv)})

(* The two cheap conditions a permutation satisfies, tested before
   anything is ordered: the equation is an equivalence -- the net keys
   on [=], which is polymorphic, so most of what reaches here is an
   equation between terms of some other type -- and reordering and
   turning round both preserve the size of a term. *)
fun could_be_permuted (left, right) =
  Type.compare (type_of left, Type.bool) = EQUAL andalso
  Term.term_size left = Term.term_size right andalso
  not (aconv left right)

fun permuted_equivalence_conv term =
  let
    val (left, right) = boolSyntax.dest_eq term
    val _ =
      if could_be_permuted (left, right) then ()
      else raise ERR "permuted_equivalence_conv" "not a permutation"
    val ordered_left = ordered left
    val ordered_right = ordered right
  in
    if aconv (boolSyntax.rhs (Thm.concl ordered_left))
             (boolSyntax.rhs (Thm.concl ordered_right))
    then
      Drule.EQT_INTRO (Thm.TRANS ordered_left (Thm.SYM ordered_right))
    else raise ERR "permuted_equivalence_conv" "not one statement"
  end

val permuted_equivalence_ss =
  simpLib.name_ss "AUTO permuted equivalence"
    (simpLib.conv_ss
       {name = "PERMUTED_EQUIVALENCE_CONV",
        trace = 2,
        key =
          SOME ([],
                boolSyntax.mk_eq
                  (mk_var ("permuted_left", Type.bool),
                   mk_var ("permuted_right", Type.bool))),
        conv = K (K permuted_equivalence_conv)})

(* [remove_ssfrags] signals an absent fragment by raising UNCHANGED.
   Reporting that is what keeps the replacement honest: a caught
   exception here would leave the strong congruence in place under a
   name that says otherwise. *)
fun weaken_cond_congruence_with dprocs ss =
  simpLib.++
    (simpLib.remove_ssfrags ["CONG"] ss
       handle Conv.UNCHANGED =>
         raise ERR "weaken_cond_congruence"
           "the simpset carries no CONG fragment to replace",
     weak_cong_ss dprocs)

val weaken_cond_congruence =
  weaken_cond_congruence_with [bounded_membership_reducer]

val cond_depth = 40

(* The one-point rule through a nested existential prefix:
     [?x. ... /\ (?ys. ... /\ x = t /\ ...) /\ ...]   (x not free in t)
   is [?ys. ?x. (... /\ x = t /\ ...) /\ ...], whose inner quantifier
   the simplifier's unwinding then removes.  The membership expansions
   build the shape -- [MEM l (MAP g ps)] under [?l] becomes
   [?p. l = g p /\ MEM p ps], and [x IN IMAGE f s] likewise -- and
   without this the defining equation stays out of the unwinding's reach.
   It fires only where the inner prefix defines the outer variable,
   which the unwinding then removes, so it cannot cycle with the
   miniscoping rules that push an existential back in.
     Every conjunct keeps its place.  A search takes them as they stand,
   and the first one that meets an assumption names the witness: of
   [P x /\ x < n /\ (?m. x = SUC m /\ m < n)] it has to be [P (SUC m)],
   as [m < n] also meets an assumption [SUC a < n]. *)
local
  fun defines variable equation =
    boolSyntax.is_eq equation andalso
    let val (left, right) = boolSyntax.dest_eq equation
    in
      (Term.aconv left variable andalso not (Term.free_in variable right))
      orelse
      (Term.aconv right variable andalso not (Term.free_in variable left))
    end
  fun nested_definition variable conjunct =
    let val (inner, body) = boolSyntax.strip_exists conjunct
    in
      not (null inner) andalso
      List.exists (defines variable) (boolSyntax.strip_conj body)
    end
  fun nested_one_point_conv term =
    let
      val (variable, body) = boolSyntax.dest_exists term
      fun defined_in term =
        List.exists (nested_definition variable) (boolSyntax.strip_conj term)
      val _ =
        if defined_in body then ()
        else raise ERR "nested_one_point_conv" "no nested definition"
      fun lift conv term =
        Conv.TRY_CONV (Conv.THENC (conv, Conv.QUANT_CONV (lift conv))) term
      fun pull term =
        if not (boolSyntax.is_conj term) then Conv.ALL_CONV term
        else if defined_in (fst (boolSyntax.dest_conj term)) then
          Conv.THENC
            (Conv.LAND_CONV pull, lift Conv.LEFT_AND_EXISTS_CONV) term
        else
          Conv.THENC
            (Conv.RAND_CONV pull, lift Conv.RIGHT_AND_EXISTS_CONV) term
      fun sink term =
        if boolSyntax.is_exists (snd (boolSyntax.dest_exists term)) then
          Conv.THENC (Conv.SWAP_EXISTS_CONV, Conv.QUANT_CONV sink) term
        else Conv.ALL_CONV term
    in
      Conv.THENC (Conv.QUANT_CONV pull, sink) term
    end
in
  val nested_one_point_ss =
    simpLib.SSFRAG
      {name = SOME "NESTED_ONE_POINT", ac = [], congs = [], dprocs = [],
       filter = NONE, rewrs = [],
       convs =
         [{name = "nested_one_point", trace = 2,
           key = SOME ([], ``?x : 'a. P x``),
           conv = K (K nested_one_point_conv)}]}
end

(* Isabelle orients a rewrite made of an assumption before using it
   ([orient_rrule] and [default_reorient], src/Pure/raw_simplifier.ML);
   a rule of the simpset is used as stated.  An assumption rule is turned
   round when its left-hand side occurs in its right-hand side or in a
   condition, when the right-hand side has a schematic variable the left
   and the conditions lack, when the left-hand side is headed by a
   schematic variable, when it is unconditional and the right-hand side
   is an instance of the left, or when the left-hand side is a constant
   and the right is not.  Where the reverse is as bad, the equation is
   kept as a fact, rewritten to T, which is what HOL4's rule maker
   already does with most such rules.  A permutative rule, such as a
   commutativity, is left alone: it rewrites in order.  An assumption
   [(?y. m1 a = SOME y) ==> m1 a = m2 a] thus rewrites [m2 a] to
   [m1 a] where HOL4's rule would rewrite [m1 a] inside its own
   condition.

   HOL4 makes its context rules with the simpset's rule maker, so the
   orientation is a filter on that maker.  A rule with hypotheses comes
   from an assumption; the simpset's own rules are closed.  Schematic
   variables are the free variables the hypotheses do not fix.  A fact
   of the call can be a rewrite and an assumption too.  As a rewrite it
   keeps the direction it is cited in, so where that would undo the
   assumption's rewrite, turned round, this one is not made (see
   [cited_orientation]).  The
   [ReadAt] guard of a statement read below its top (see read_at) is no
   condition of the assumption's: its left-hand side is the guard's
   argument. *)

(* Whether one of the terms occurs free in the term.  Directly recursive
   so that it stays out of line: Term.free_in inlines its traversal at
   every call. *)
fun free_in_any [] _ = false
  | free_in_any (t :: ts) term = Term.free_in t term orelse free_in_any ts term

(* [conv] on the equation a rule with [count] conditions states. *)
fun equation_conv count conv =
  if count = 0 then conv
  else Conv.RAND_CONV (equation_conv (count - 1) conv)

local
  fun reorient fixed (conditions, left, right) =
    let
      val schematic = Lib.filter (fn v => not (HOLset.member (fixed, v)))
      val bound = Term.FVL (left :: conditions) Term.empty_tmset
      val (head, _) = boolSyntax.strip_comb left
    in
      List.exists (fn v => not (HOLset.member (bound, v)))
        (schematic (Term.free_vars right)) orelse
      (is_var head andalso not (HOLset.member (fixed, head))) orelse
      List.exists (free_in_any [left])
        (right :: List.filter (not o is_read_at) conditions) orelse
      (null conditions andalso
       Lib.can (Term.match_terml [] fixed left) right) orelse
      (is_const left andalso not (is_const right))
    end
  (* Isabelle's [var_perm]: the two sides differ only in a permutation
     of their schematic variables. *)
  fun permutative fixed (left, right) =
    let
      fun schematic v = is_var v andalso not (HOLset.member (fixed, v))
      fun same (l, r) =
        if schematic l then schematic r
        else if is_comb l then
          is_comb r andalso
          same (rator l, rator r) andalso same (rand l, rand r)
        else if is_abs l then
          is_abs r andalso
          let
            val (lv, lb) = dest_abs l
            val (rv, rb) = dest_abs r
          in
            Term.aconv lv rv andalso same (lb, rb)
          end
        else Term.aconv l r
      fun variables t =
        HOLset.filter schematic (Term.FVL [t] Term.empty_tmset)
    in
      not (schematic left) andalso not (Term.aconv left right) andalso
      same (left, right) andalso
      HOLset.equal (variables left, variables right)
    end
  (* Where HOL4's rule maker already makes the equation a rewrite to T
     -- a right-hand side with a variable neither the left-hand side nor
     the hypotheses fix, a left-hand side inside the right, or a boolean
     variable on the left -- the rule is left to it. *)
  fun rewritten_to_truth fixed (left, right) =
    List.exists
      (fn v => not (free_in_any [v] left) andalso
               not (HOLset.member (fixed, v)))
      (Term.free_vars right) orelse
    free_in_any [left] right orelse
    (is_var left andalso type_of left = Type.bool)
  (* [p] to [p <=> T]. *)
  fun as_fact proposition =
    Thm.SYM (Thm.CONJUNCT1 (Thm.CONJUNCT2
      (Thm.SPEC proposition boolTheory.EQ_CLAUSES)))
  datatype orientation = Kept | Stated | Turned
  fun orientation fixed statement =
    let val (conditions, equation) = boolSyntax.strip_imp_only statement
    in
      case Lib.total boolSyntax.dest_eq equation of
          NONE => Kept
        | SOME (left, right) =>
          if Term.aconv right boolSyntax.T orelse
             permutative fixed (left, right) orelse
             not (reorient fixed (conditions, left, right))
          then Kept
          else if not (reorient fixed (conditions, right, left)) then Turned
          else if rewritten_to_truth fixed (left, right) then Kept
          else Stated
    end
  fun on_equation conv theorem =
    let val (conditions, _) = boolSyntax.strip_imp_only (Thm.concl theorem)
    in Conv.CONV_RULE (equation_conv (length conditions) conv) theorem end
  fun orient (controlled as (theorem, control)) =
    if null (Thm.hyp theorem) then [controlled]
    else
      case orientation (Term.FVL (Thm.hyp theorem) Term.empty_tmset)
             (Thm.concl theorem) of
          Kept => [controlled]
        | Stated => [(on_equation as_fact theorem, control)]
        | Turned => [(on_equation Conv.SYM_CONV theorem, control)]
in
  val assumption_orientation_ss =
    simpLib.SSFRAG
      {name = SOME "ASSUMPTION_ORIENTATION", ac = [], congs = [],
       dprocs = [], convs = [], rewrs = [], filter = SOME orient}

  (* [ss] where an assumption that states one of these rewrites, cited by
     the call, and that [orient] turned round rewrites to no term that the
     citation rewrites back. *)
  fun cited_orientation rewrites ss =
    let
      (* The statement a rewrite makes, turned round, if [orient] does
         that. *)
      fun turned theorem =
        let
          val statement = #2 (boolSyntax.strip_forall (Thm.concl theorem))
        in
          case orientation Term.empty_tmset statement of
              Turned =>
                let
                  val (conditions, equation) =
                    boolSyntax.strip_imp_only statement
                  val (left, right) = boolSyntax.dest_eq equation
                in
                  SOME (boolSyntax.list_mk_imp
                          (conditions, boolSyntax.mk_eq (right, left)))
                end
            | _ => NONE
        end
      fun spare patterns (controlled as (theorem, control)) =
        if not (null (Thm.hyp theorem)) andalso
           List.exists
             (fn pattern =>
                Lib.can (Term.match_term pattern) (Thm.concl theorem))
             patterns
        then [(unless_undone theorem, control)]
        else [controlled]
    in
      case List.mapPartial turned rewrites of
          [] => ss
        | patterns =>
            simpLib.++
              (ss,
               simpLib.SSFRAG
                 {name = SOME "CITED_ORIENTATION", ac = [], congs = [],
                  dprocs = [], convs = [], rewrs = [],
                  filter = SOME (spare patterns)})
    end
end

(* Isabelle reads an emptiness as an equation: [all_not_in_conv]
   (Set.thy:1640) is simp, so an assumption [!x. x ~: A] becomes
   [A = {}], and the simplifier uses that assumption to rewrite [A] to
   [{}] -- as it does an assumption [A = {}] stated so.  The seeds read
   emptiness the other way, as membership ([SET_EQ_EMPTY_AUTO]), the
   form the classical search reasons with, and an assumption in that
   form rewrites only the memberships [x IN A].  So an assumption rule
   [x IN A = F] whose item is schematic also rewrites [A] to [{}]: a
   goal about [A] then meets the rules and assumptions stated at [{}],
   which is how Isabelle closes an emptiness assumed in the membership
   form or reached by the seeds.  [A] may be any term but [{}] and one
   headed by a schematic variable, as for Isabelle's orientation. *)
local
  val emptied =
    prove (``!s. (!item. (item IN s) = F) ==> (s = {})``,
           Rewrite.REWRITE_TAC
             [pred_setTheory.EXTENSION, pred_setTheory.NOT_IN_EMPTY])
  fun empty_set (controlled as (theorem, control)) =
    if null (Thm.hyp theorem) then [controlled]
    else
      case Lib.total boolSyntax.dest_eq (Thm.concl theorem) of
          NONE => [controlled]
        | SOME (membership, falsity) =>
          case (Term.aconv falsity boolSyntax.F,
                Lib.total pred_setSyntax.dest_in membership) of
              (true, SOME (item, set)) =>
              let
                val fixed = Term.FVL (Thm.hyp theorem) Term.empty_tmset
                fun schematic v =
                  is_var v andalso not (HOLset.member (fixed, v))
              in
                if schematic item andalso not (Term.free_in item set) andalso
                   not (pred_setSyntax.is_empty set) andalso
                   not (schematic (fst (boolSyntax.strip_comb set)))
                then
                  [controlled,
                   (Thm.MP (Drule.ISPEC set emptied) (Thm.GEN item theorem),
                    control)]
                else [controlled]
              end
            | _ => [controlled]
in
  val assumed_emptiness_ss =
    simpLib.SSFRAG
      {name = SOME "ASSUMED_EMPTINESS", ac = [], congs = [], dprocs = [],
       convs = [], rewrs = [], filter = SOME empty_set}
end

(* A successor written as an addition.  At nat Isabelle rewrites [n + 1]
   and [1 + n] to [Suc n] -- [One_nat_def] (Nat.thy:261) turns the 1 into
   [Suc 0], and [add_Suc_right] (Nat.thy:223) or [add_Suc] with the
   neutral laws take the Suc outside -- and [n + 2] and [2 + n] to
   [Suc (Suc n)] ([add_2_eq_Suc'], [add_2_eq_Suc], Num.thy:1174-1177), so
   a fact stated with one spelling meets a goal written with the other.
   HOL4 keeps both standing.  The numeral 1 alone is left as it is:
   rewriting it to [SUC 0] would fight the numeral evaluation that folds
   [SUC 0] back, and the sums the rules reach are the same either way.  A
   numeral summand is left to that evaluation too.

   Isabelle's [nateq_cancel_sums], [natless_cancel_sums] and
   [natle_cancel_sums] simprocs (Nat.thy:1971-1981) cancel what a
   successor shares with the other side, so [Suc n = n] is false there.
   HOL4's laws for that ([ADD_INV_0_EQ], [X_LT_X_PLUS], [X_LE_X_PLUS])
   are stated about sums, which no longer reach them once written as
   successors, so the fragment carries them at the successors it
   writes. *)
local
  fun successor_conv rule summand term =
    let val operand = summand term
    in
      if numSyntax.is_numeral operand then raise Conv.UNCHANGED
      else Thm.SPEC operand rule
    end
  fun conversion name key conv =
    {name = name, trace = 2, key = SOME ([], key), conv = K (K conv)}
  fun entry (name, key, rule, summand) =
    conversion name key (successor_conv rule summand)
  val n = mk_var ("n", numSyntax.num)
  fun sum (left, right) =
    numSyntax.mk_plus (left, right)
  val (one, two) = (numSyntax.term_of_int 1, numSyntax.term_of_int 2)
  val (first, second) =
    (fst o numSyntax.dest_plus, snd o numSyntax.dest_plus)
  val add_two =
    prove (``!n. n + 2 = SUC (SUC n)``,
           Rewrite.REWRITE_TAC
             [arithmeticTheory.TWO, arithmeticTheory.ONE,
              arithmeticTheory.ADD_CLAUSES])
  (* Bring a successor out of either summand so that AC sees the rest
     of the sum.  Use conversions, not rewrites: SUC_FILTER would also
     take a numeral for a successor and expand it one unit at a time.
     Keep even a long chain of successors standing: rules about [SUC n]
     must still match, in particular the equations of recursive functions.
     Gather the offsets only in a separate comparison (see [close_sums]). *)
  fun literal_rewrite (name, law) =
    conversion name (boolSyntax.lhs (concl (Drule.SPEC_ALL law)))
      (Conv.REWR_CONV law)
  val add_successors =
    map literal_rewrite
      [("SUC_add", Thm.CONJUNCT2 arithmeticTheory.ADD),
       ("add_SUC", Conv.GSYM arithmeticTheory.ADD_SUC)]
  val three =
    literal_rewrite
      ("SUC_three", Drule.EQT_ELIM
         (Arith.ARITH_CONV ``SUC (SUC (SUC n)) = n + 3``))
  (* AC associates to the right.  Only push SUC down that spine if it
     reaches an offset to increment; otherwise add_SUC would undo it. *)
  fun gather term =
    let
      fun offset t =
        numSyntax.is_numeral t andalso not (aconv t numSyntax.zero_tm)
        andalso not (aconv t one)
      fun push conv =
        Conv.THENC (Conv.REWR_CONV arithmeticTheory.ADD_SUC,
                    Conv.RAND_CONV conv)
      fun descend sum =
        let val (left, right) = numSyntax.dest_plus sum
        in
          if offset right then push Arithconv.SUC_CONV
          else if offset left then
            Conv.THENC
              (Conv.RAND_CONV (Conv.REWR_CONV arithmeticTheory.ADD_COMM),
               push Arithconv.SUC_CONV)
          else if numSyntax.is_plus right then push (descend right)
          else raise Conv.UNCHANGED
        end
    in descend (numSyntax.dest_suc term) term end
  (* A law [!n. l n = r n], applied to the instances of [l n] alone: the
     key net does not check that both occurrences of [n] agree. *)
  fun cancellation (name, statement) =
    let
      val law = Drule.EQT_ELIM (Arith.ARITH_CONV statement)
      val (bound, equation) = boolSyntax.dest_forall (concl law)
      val pattern = boolSyntax.lhs equation
      fun conv term =
        Thm.SPEC (Term.subst (fst (Term.match_term pattern term)) bound) law
        handle HOL_ERR _ => raise Conv.UNCHANGED
    in
      {name = name, trace = 2, key = SOME ([], pattern), conv = K (K conv)}
    end
  val offsets =
    [("add_Suc_right", sum (n, one), Conv.GSYM arithmeticTheory.ADD1, first),
     ("add_Suc", sum (one, n), Conv.GSYM arithmeticTheory.SUC_ONE_ADD, second),
     ("add_2_eq_Suc'", sum (n, two), add_two, first),
     ("add_2_eq_Suc", sum (two, n),
      Rewrite.ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM] add_two, second)]
in
  (* Outside numeral evaluation a sum can be read as a successor even
     when the other summand is a numeral.  Do not expand bare numerals. *)
  val offset_rules =
    map (fn (name,_,law,_) => (name,Conv.REWR_CONV law)) offsets
  val offset_conv = Conv.FIRST_CONV (map #2 offset_rules)
  fun has_offset term =
    let fun small t = aconv t one orelse aconv t two
    in numSyntax.is_plus term andalso
       (small (first term) orelse small (second term))
    end
  val combined_sums =
    simpLib.++ (simpLib.empty_ss,
      simpLib.SSFRAG
        {name = NONE, ac = [(arithmeticTheory.ADD_ASSOC,
                             arithmeticTheory.ADD_COMM)],
         congs = [], dprocs = [], filter = NONE, rewrs = [],
         convs = [three, conversion "SUC_offset" ``SUC (m + n)`` gather]})

  (* A citation of the converse of one of the conversions, or of the
     reassociation done by ARITH_AC_ss, would rewrite its answer back
     to its input. Orient such equations as the conversion does. *)
  val backwards =
    map (concl o Drule.SPEC_ALL)
      (arithmeticTheory.ADD_ASSOC :: arithmeticTheory.ADD_SUC ::
       arithmeticTheory.SUC_ADD_SYM ::
       Conv.GSYM (Thm.CONJUNCT2 arithmeticTheory.ADD) ::
       map (fn (_, _, th, _) => Conv.GSYM th) offsets)
  fun reverses_sum tm =
    boolSyntax.is_eq tm andalso numSyntax.is_plus (boolSyntax.rhs tm) andalso
    List.exists (fn rule => Lib.can (Term.match_term rule) tm) backwards
  fun agree (pair as (theorem, control)) =
    let val (conditions, tm) = boolSyntax.strip_imp_only (concl theorem)
    in
      if reverses_sum tm then
        [(Conv.CONV_RULE (equation_conv (length conditions) Conv.SYM_CONV)
            theorem, control)]
      else [pair]
    end
  val successor_ss =
    simpLib.SSFRAG
      {name = SOME "SUCCESSOR", ac = [], congs = [], dprocs = [],
       filter = SOME agree, rewrs = [],
       convs =
         map entry offsets @ add_successors @
         map cancellation
           [("nateq_cancel_sums", ``!n. (SUC n = n) <=> F``),
            ("nateq_cancel_sums'", ``!n. (n = SUC n) <=> F``),
            ("nateq_cancel_sums2", ``!n. (SUC (SUC n) = n) <=> F``),
            ("nateq_cancel_sums2'", ``!n. (n = SUC (SUC n)) <=> F``),
            ("natless_cancel_sums2", ``!n. n < SUC (SUC n) <=> T``),
            ("natle_cancel_sums2", ``!n. n <= SUC (SUC n) <=> T``)]}
end

(* Isabelle's [let_simp] simproc (src/HOL/HOL.thy) unfolds a [let] whose
   bound value is a variable or a constant, whose body is no abstraction
   -- a paired [let] is one, its body a [case_prod] -- or whose bound
   variable occurs at most once in the body.  HOL4's simpsets keep every
   [let] standing, so a paired [let] over an explicit pair never reaches
   the pair.  The simproc's last case, which simplifies the body to see
   whether the variable drops out, is not reproduced. *)
local
  fun free_occurrences variable term =
    case Term.dest_term term of
        COMB (rator, rand) =>
          free_occurrences variable rator + free_occurrences variable rand
      | LAMB (bound, body) =>
          if Term.aconv bound variable then 0
          else free_occurrences variable body
      | _ => if Term.aconv term variable then 1 else 0
  fun trivial_let term =
    let
      val (function, value) = boolSyntax.dest_let term
    in
      is_var value orelse is_const value orelse
      (case Lib.total Term.dest_abs function of
           NONE => true
         | SOME (variable, body) => free_occurrences variable body <= 1)
    end
in
  fun let_simp_conv term =
    if trivial_let term then Conv.REWR_CONV boolTheory.LET_THM term
    else raise Conv.UNCHANGED
  val let_simp_ss =
    simpLib.SSFRAG
      {name = SOME "LET_SIMP", ac = [], congs = [], dprocs = [],
       filter = NONE, rewrs = [],
       convs =
         [{name = "let_simp", trace = 2,
           key = SOME ([], ``LET (function : 'a -> 'b) value``),
           conv = K (K let_simp_conv)}]}
end

(* numSimps' SUC_FILTER derives from a rule about [f (SUC n)] the
   variant [0 < n ==> f n = g (PRE n)], which matches any [n] whose
   positivity can be shown and not just the numerals it is there for:
   at a symbolic bound it unfolds [source_upt i (i + LENGTH xs)] one
   step, below the [EL] or [LENGTH] rule about the whole interval that
   would have closed the goal.  The variant here is that rule at
   numerals, [0 < NUMERAL n ==> f (NUMERAL n) = g (PRE (NUMERAL n))].
   The variant for a rule that also mentions [n] outside its SUC, which
   SUC_FILTER binds by an equation [SUC n = m], is left as it is. *)
local
  val successor_filter =
    valOf (#filter (simpLib.dest_ssfrag numSimps.SUC_FILTER_ss))
  fun positive_variable condition =
    case Lib.total numSyntax.dest_less condition of
        SOME (zero, variable) =>
          if Term.aconv zero numSyntax.zero_tm andalso Term.is_var variable
          then SOME variable
          else NONE
      | NONE => NONE
  fun at_numerals theorem =
    let
      val (conditions, _) = boolSyntax.strip_imp_only (Thm.concl theorem)
      val variables = List.mapPartial positive_variable conditions
    in
      Thm.INST
        (map (fn variable =>
                variable |-> Term.mk_comb (numSyntax.numeral_tm, variable))
           variables)
        theorem
    end
  fun filter rule =
    case successor_filter rule of
        [original, (variant, bound)] =>
          [original, (at_numerals variant, bound)]
      | rules => rules
in
  val numeral_successor_ss =
    simpLib.SSFRAG
      {name = SOME "SUC_FILTER", ac = [], congs = [], convs = [],
       dprocs = [], filter = SOME filter, rewrs = []}
end

(* The two statements of a predicate's set: a membership in it is its
   application ([mem_Collect_eq]), and its builder [{x | P x}] is the set
   itself.  Each is instantiated at a term it matches in one inference,
   where the matched [P] is one of the goal's predicates; a builder
   other than [{x | P x}] does not match.

   The simplifier reads a term's parts before the term, so a rule whose
   left-hand side states a membership or a builder below its top would
   never meet the goal's reading of it: [!P. CARD {y | P y} = 7] at
   [CARD {y | Q y}], or [!P. gk {y | y IN P /\ R y} = 7] at
   [gk {y | y IN Q /\ R y}].  Isabelle keeps [Collect Q] and matches it.
   So a rule made with this fragment's simpset gets a second statement
   too, its left-hand side read below its top: [CARD P = 7],
   [gk {y | P y /\ R y} = 7].  A variable the rule instantiates is read,
   and the second statement holds for every [P]; it meets a term only
   where no other rewrite does, under [ReadAt] (see read_at).  A
   variable the rule fixes is read where the goal reads it, and in a
   rule made outside a goal's simplification -- a supplied rule is made
   once for every goal a tactic simplifies -- wherever it stands.
   The second statement meets the read goal where the rule meets the
   unread one.  A left-hand side read to a variable or to a
   variable's application would match far more than the rule does, and
   gets no second statement. *)
local
  (* The variable a membership or a builder is read through, found by
     taking the term apart before anything is matched: the simplifier
     offers every membership and every builder. *)
  fun membership_set term =
    if pred_setSyntax.is_in term andalso is_var (rand term) then
      SOME (rand term)
    else NONE
  fun builder_set term =
    case dest_builder term of
        SOME (variable, membership) =>
          if is_comb membership andalso aconv (rand membership) variable
             andalso is_var (rator membership)
          then SOME (rator membership)
          else NONE
      | NONE => NONE
  fun reading theorem set_of =
    let
      val statement = Drule.SPEC_ALL theorem
      val pattern = boolSyntax.lhs (concl statement)
      fun read admitted term =
        case set_of term of
            SOME set =>
              if admitted set then
                let val (terms, types) = Term.match_term pattern term
                in
                  Thm.INST terms
                    (if null types then statement
                     else Thm.INST_TYPE types statement)
                end
              else raise Conv.UNCHANGED
          | NONE => raise Conv.UNCHANGED
    in
      (pattern, read)
    end
  val (membership_pattern, membership) =
    reading pred_setTheory.SPECIFICATION membership_set
  val (builder_pattern, builder) =
    reading pred_setTheory.GSPEC_ETA builder_set
  fun goal_predicate set = boolSyntax.tmem set (goal_predicates ())
  fun readable admitted term =
    case membership_set term of
        SOME set => admitted set
      | NONE =>
          case builder_set term of
              SOME set => admitted set
            | NONE => false
  fun below_top admitted term =
    let val holds = Lib.can (HolKernel.find_term (readable admitted))
    in
      if is_comb term then holds (rator term) orelse holds (rand term)
      else if is_abs term then holds (#2 (dest_abs term))
      else false
    end
  fun read_below admitted =
    Conv.SUB_CONV
      (Conv.DEPTH_CONV (fn term =>
         if Option.isSome (membership_set term) then membership admitted term
         else builder admitted term))
  (* The sets [read_below] reads in [term] that are not [fixed]. *)
  fun pattern_sets fixed term =
    let
      fun set_of term =
        case membership_set term of
            SOME set => SOME set
          | NONE => builder_set term
      fun pattern term =
        case set_of term of
            SOME set => not (HOLset.member (fixed, set))
          | NONE => false
      val below =
        if is_comb term then [rator term, rand term]
        else if is_abs term then [#2 (dest_abs term)]
        else []
      val sets =
        List.mapPartial set_of
          (List.concat (map (HolKernel.find_terms pattern) below))
    in
      HOLset.listItems (HOLset.addList (Term.empty_tmset, sets))
    end
  (* Those of [sets] or, if [term] has one of them outside a builder, none. *)
  fun builder_sets sets term =
    let
      (* A builder is found once for each place it stands in. *)
      val builders =
        HOLset.addList
          (Term.empty_tmset,
           HolKernel.find_terms (Option.isSome o builder_set) term)
      fun hide builder =
        builder |-> Term.genvar (Term.type_of builder)
      val rest = Term.subst (map hide (HOLset.listItems builders)) term
    in
      if List.exists (fn set => Term.free_in set rest) sets then [] else sets
    end
  fun read_rule (controlled as (theorem, control)) =
    let
      val (conditions, equation) =
        boolSyntax.strip_imp_only (Thm.concl theorem)
      fun view left right =
        let
          val fixed = Thm.hyp_frees theorem
          fun admitted set =
            not (HOLset.member (fixed, set)) orelse goal_reads set
        in
          if not (below_top admitted left) then []
          else
            let
              val viewed =
                Conv.CONV_RULE
                  (equation_conv (length conditions)
                     (Conv.LAND_CONV (read_below admitted)))
                  theorem
              val read =
                boolSyntax.lhs
                  (#2 (boolSyntax.strip_imp_only (Thm.concl viewed)))
            in
              if is_var (#1 (boolSyntax.strip_comb read)) orelse
                 aconv read right
              then []
              else
                case pattern_sets fixed left of
                    [] => [(viewed, control)]
                  | sets =>
                      [(Thm.DISCH
                          (read_at_guard read (builder_sets sets left)) viewed,
                        control)]
            end
        end
    in
      case Lib.total boolSyntax.dest_eq equation of
          SOME (left, right) =>
            if below_top (K true) left then controlled :: view left right
            else [controlled]
        | NONE => [controlled]
    end
in
  val predicate_membership_ss =
    simpLib.SSFRAG
      {name = SOME "PREDICATE_MEMBERSHIP", ac = [], congs = [],
       dprocs = [],
       filter = SOME read_rule, rewrs = [],
       convs =
         [{name = "mem_Collect_eq", trace = 2,
           key = SOME ([], membership_pattern),
           conv = K (K (membership goal_predicate))},
          {name = "GSPEC_ETA", trace = 2, key = SOME ([], builder_pattern),
           conv = K (K (builder goal_predicate))}]}
end

(* The clasimp simpset in two layers.  The core ([clasimp_cores]) is
   everything that does not depend on the [arith] facts of a context, and
   is derived once for an srw_ss.  [clasimp_with_facts] adds the
   linear-arithmetic layer, which is all the facts change, so a new fact
   list costs a fragment and a solver rather than a derivation, and the
   LHS views, which are derived from the core, are shared between fact
   lists (see [view_base]).  The linear-arithmetic fragment is added last:
   the one fragment after it in the original order, [ARITH_AC_ss], has no
   decision procedure, so the decision procedures are in the same order
   either way. *)
fun clasimp_core_before_order ss =
  ss
  |> weaken_cond_congruence_with []
  |> simpLib.set_cond_depth cond_depth
  |> (fn ss' => simpLib.++ (ss', simpLib.split_ss))
  (* ETA_ss is where Isabelle's matcher is and HOL4's is not.  Isabelle
     rewrites under higher-order patterns, which are matched modulo eta,
     so a rule about [$+ start] fires on a goal spelled
     [\offset. start + offset] as well.  HOL4's rewriter matches up to
     alpha and beta only, so without this the two silently fail to meet;
     a translated term arrives in both spellings, since the translation
     writes the abstraction and the simplifier contracts it only
     sometimes.  The classical search does close some such goals on its
     own -- it is the rewriting that stops at the mismatch. *)
  |> (fn ss' => simpLib.++ (ss', boolSimps.ETA_ss))
  |> (fn ss' => simpLib.++ (ss', let_simp_ss))
  |> (fn ss' => simpLib.++ (ss', nested_one_point_ss))
  |> (fn ss' => simpLib.++ (ss', predicate_membership_ss))
  (* The same mismatch one spelling further on.  Isabelle normalises the
     natural number 1 to [Suc 0] -- One_nat_def is a simp rule there --
     so a fact stated on SUC fires against a goal that bounds by a
     numeral.  HOL4 normalises the other way, numerals being the normal
     form, and a cited SUC rule then never meets the goal.  SUC_FILTER
     closes the gap from HOL4's side, deriving the numeral-matching
     variant of each SUC rule as it enters, which leaves HOL4's normal
     form alone ([numeral_successor_ss]). *)
  |> (fn ss' => simpLib.++ (ss', numeral_successor_ss))
  (* A sum that is a successor is the one place this cannot be done from
     HOL4's side: Isabelle's rules rewrite it, so the layer does too
     ([successor_ss]). *)
  |> (fn ss' => simpLib.++ (ss', successor_ss))
  (* The same mismatch again, and this one HOL4's normal form cannot be
     left alone through.  Isabelle's [append_assoc] is a simp rule that
     reads into the right-nested form and its [append_Cons] keeps a cons
     at the front, so every source result about a walk down [xs @ ys] is
     stated of a right-nested append.  HOL4 exports [APPEND_ASSOC] as a
     rewrite in the other direction and [listSimps]' equation
     normalisation turns a trailing cons into a singleton append, so the
     same term arrives as [(xs ++ [y]) ++ zs]; a rule about the prefix
     every element satisfies then has to read [xs ++ [y]] as that
     prefix, which is false of [y], and it never fires.  The two
     directions cannot both be ambient -- each is the other's reverse
     and the pair loops -- and the layer needs neither: dropping HOL4's
     leaves an append with the nesting it was written with, which for a
     translated goal is the source's.  The cons clause of APPEND is simp
     on both sides and keeps a leading cons at the front.  The equation
     procedure the exclusion drops comes back respelled: cancelling is
     wanted, its normal form is not. *)
  |> simpLib.remove_simps ["APPEND_ASSOC"]
  |> simpLib.exclude_ssfrags ["list EQ"]
  |> (fn ss' => simpLib.++ (ss', list_equation_ss))
  (* The same mismatch in the premises.  src/HOL/HOL.thy declares
     [disj_not1] -- [~P \/ Q <=> (P ==> Q)] -- simp, so a negated
     conjunction or existential reaches a source rule as an implication;
     HOL4 stops at the disjunction its own de Morgan rules leave.  The
     difference is not cosmetic: the simplifier's condition solver
     discharges a conditional rewrite's side condition from
     [!item. MEM item prefix ==> ~predicate item] and not from
     [!item. ~MEM item prefix \/ ~predicate item], so a rule whose
     condition constrains the elements of a list stops firing at exactly
     the goals that state the constraint negatively.  Isabelle declares
     this direction only -- [disj_not2] is left out there for changing
     the orientation -- and HOL4 carries no rewrite the other way, so
     the pair cannot loop. *)
  |> (fn ss' =>
        simpLib.++ (ss',
          simpLib.rewrites [Conv.GSYM boolTheory.IMP_DISJ_THM]))
  (* For the reason given at [forall_one_point_conv]. *)
  |> (fn ss' => simpLib.++ (ss', forall_one_point_ss))
  (* The permutation decision, for the reason given at
     [permuted_equivalence_conv]. *)
  |> (fn ss' => simpLib.++ (ss', permuted_equivalence_ss))

(* HOL4 carries no order reasoning ambiently: a goal that supplies its
   own order -- as a [WeakLinearOrder] premise, say -- has the axioms
   and the steps in the assumptions and nothing chains them.  Isabelle
   reads such a chain off the linorder class without naming it
   (Provers/order_tac.ML, installed by Orderings.thy).  The decision
   procedure covers both places a chain is wanted, since it is asked
   about an atom wherever the traversal meets one: the atom the
   rewriting has left standing, and the side condition of a conditional
   rewrite, which is simplified with this same simpset.  It leaves alone
   the orders of linarith's carriers, the num and int <= and < among
   them: the arithmetic layer below decides every literal of those, and
   a [WeakLinearOrder] instance at num the rewrites settle a premise
   with is no chain to read. *)
fun add_ambient_order ss =
  simpLib.++ (ss, orderLib.ORDER_ss_leaving linarithLib.decides_relation)

fun add_ambient_procedures ss =
  add_ambient_order
    (simpLib.++
       (ss, read_statements_ss {last = false, declined = fn () => ()}))

fun clasimp_core_after_order ss =
  ss
  (* The other half of the arithmetic layer.  HOL4's own arithmetic
     simproc fragment normalises a linear term as well as deciding an
     atom -- [std_ss ++ numSimps.ARITH_DP_ss] answers [LENGTH l - 1 - n]
     with [LENGTH l - (n + 1)] -- and the reducer of the facts layer only
     decides.  Without the normalisation two spellings of one term do not
     meet: the repeated subtraction folds to [LENGTH l - (1 + n)] and
     stays beside [LENGTH l - (n + 1)].  [ARITH_AC_ss] is that
     normalisation on its own, and it is num only; the int and real
     instances have no AC fragment to add. *)
  |> (fn ss' => simpLib.++ (ss', numSimps.ARITH_AC_ss))
  |> (fn ss' => simpLib.++ (ss', assumption_orientation_ss))
  |> (fn ss' => simpLib.++ (ss', assumed_emptiness_ss))
  |> simpLib.set_safe_solvers [safe_solver]
  |> simpLib.set_subgoaler witness_subgoaler

(* The core and, delayed, the core without its order procedure and its
   read statements: the decision base (see [decision_base]) of every
   simpset the core and the facts layer make, built by leaving them out
   rather than by taking them out of the history and replaying the
   rest. *)
fun clasimp_cores ss =
  let val unordered = clasimp_core_before_order ss
  in
    (clasimp_core_after_order (add_ambient_procedures unordered),
     Susp.delay (fn () => clasimp_core_after_order unordered))
  end

(* The unsafe side-condition solver added here reaches this simpset only:
   the simplifier offers unsafe solvers to every traversal regardless of
   the safe solvers, so a simpset with a normalisation phase to protect
   (aesop) names the decision procedures it wants rather than inheriting
   from here. *)
fun clasimp_with_facts core facts =
  (* Isabelle decides an arithmetic atom wherever the traversal meets
     one.  [Fields.thy]'s [fast_arith_nat] and [Int.thy]'s [fast_arith]
     are simprocs on [m < n], [m <= n] and [m = n], and the comment on
     the first says what the solver below is left with once they are
     there: the arithmetic solver "is really only useful to detect
     inconsistencies among the premises for subgoals which are not
     themselves (in)equalities, because the latter activate
     fast_nat_arith_simproc anyway".  With the solver alone, a linear
     fact about num that an unfolded interval leaves -- an atom in the
     goal rather than the condition of a rewrite -- would stay standing;
     the fragment decides it. *)
  simpLib.++ (core, linarithLib.LINARITH_ss_with facts)
  |> simpLib.add_unsafe_solver
       (linarithLib.linarith_solver_with_facts facts)

(* Generic abstraction arguments are keyed by constant identity and arity. *)
type abstraction_position = KernelSig.kernelid * int
val position_compare =
  Lib.pair_compare (KernelSig.id_compare, Int.compare)
val no_positions = HOLset.empty position_compare

fun rule_abstraction_positions theorem positions =
  let
    val fixed = free_varsl (hyp theorem)
    fun collect bound tm found =
      if is_abs tm then
        let val (v, body) = dest_abs tm
        in collect (v :: bound) body found end
      else if is_comb tm then
        let
          val (head, args) = strip_comb tm
          val constant = is_const head
          fun selected argument =
            if is_abs argument then
              let
                val (v, body) = dest_abs argument
                val pattern = if is_comb body then rator body else body
              in
                is_comb body andalso aconv (rand body) v andalso
                is_var pattern andalso not (aconv pattern v) andalso
                not (boolSyntax.tmem pattern bound) andalso
                not (boolSyntax.tmem pattern fixed)
              end
            else false
          (* Visit the outermost argument first, as in the walk down
             successive rators. Each is at a different partial arity. *)
          fun walk [] _ found = collect bound head found
            | walk (argument :: rest) arity found =
                let
                  val next =
                    if constant andalso selected argument then
                      let val {Name, ...} = Term.dest_thy_constid head
                      in HOLset.add (found, (Name, arity)) end
                    else found
                in
                  walk rest (arity - 1) (collect bound argument next)
                end
        in
          walk (List.rev args) (length args) found
        end
      else found
    fun statement tm found =
      let
        val body = #2 (boolSyntax.strip_forall tm)
        val result = #2 (boolSyntax.strip_imp_only body)
      in
        if boolSyntax.is_conj result then
          let val (left, right) = boolSyntax.dest_conj result
          in statement right (statement left found) end
        else
          collect [] (boolSyntax.lhs result handle HOL_ERR _ => result) found
      end
  in
    statement (concl theorem) positions
  end

(* A fold of each source's theorem into a summary of a simpset's rewrites,
   kept for the most recent source lists.  Supplied rule sources share
   tails with the ambient ones, so a list met for the first time is folded
   only as far as the first tail already summarized.  Lists that extend
   one base -- the ambient rules under each invocation's own supplied
   ones -- share it as a tail without the base having been met alone, so
   the longest tail a new list shares with a kept one is summarized too,
   and the next extension of the base folds its own rules only.  Lists
   sharing any tail share their last cell, which is what picks the kept
   lists to compare. *)
fun memoized_source_fold (step : thm * 'a -> 'a) initial
      : (simpLib.thname option * thm) list -> 'a =
  let
    (* Each entry is a source list, its length, its last cell and its
       summary. *)
    val cache = memoUtil.per_thread (fn () => ref [])
    fun cached rules =
      List.find
        (fn (previous, _, _, _) => Portable.pointer_eq (previous, rules))
        (!(cache ()))
    (* The tail of [sources] that [other] shares, where it has more than
       [floor] cells, with its length.  The search reads no more cells of
       either list than [sources] has above [floor], which are the cells
       the fold reads anyway. *)
    fun shared_tail (sources, size) floor ((other, other_size, _, _), NONE) =
          let
            val common = Int.min (size, other_size)
            fun walk left right count =
              if count <= floor then NONE
              else if Portable.pointer_eq (left, right) then
                SOME (left, count)
              else walk (tl left) (tl right) (count - 1)
          in
            if common <= floor orelse other_size - common > size - floor
            then NONE
            else
              walk (List.drop (sources, size - common))
                (List.drop (other, other_size - common)) common
          end
      | shared_tail _ _ (_, found) = found
    fun summarize sources =
      let
        fun suffix rules pending count last =
          case cached rules of
              SOME entry => (entry, pending, count, last)
            | NONE =>
                case rules of
                    [] => (([], 0, [], initial), pending, count, last)
                  | (_, theorem) :: rest =>
                      suffix rest (theorem :: pending) (count + 1) rules
        val (entry as (found_rules, found_size, found_last, found), added,
             count, walked_last) =
          suffix sources [] 0 []
        val size = found_size + count
        val last = if found_size > 0 then found_last else walked_last
        val base =
          List.foldl (shared_tail (sources, size) found_size) NONE
            (List.filter
               (fn (_, other_size, other_last, _) =>
                  other_size > found_size andalso
                  Portable.pointer_eq (other_last, last))
               (!(cache ())))
        val (bases, result) =
          case base of
              NONE => ([], List.foldl step found added)
            | SOME (tail, tail_size) =>
                let
                  val below = tail_size - found_size
                  val at_base =
                    List.foldl step found (List.take (added, below))
                in
                  ([(tail, tail_size, last, at_base)],
                   List.foldl step at_base (List.drop (added, below)))
                end
        val anchors =
          bases @
          (if Portable.pointer_eq (sources, found_rules) then [] else [entry])
        fun anchored key =
          List.exists
            (fn (rules, _, _, _) => Portable.pointer_eq (key, rules))
            anchors
        val previous =
          List.filter
            (fn (key, _, _, _) =>
               not (Portable.pointer_eq (key, sources)) andalso
               not (anchored key))
            (!(cache ()))
        val room = 31 - length anchors
        val retained = List.take (previous, Int.min (room, length previous))
      in
        cache () := (sources, size, last, result) :: (anchors @ retained);
        result
      end
  in
    fn sources =>
      case !(cache ()) of
          (previous, _, _, result) :: _ =>
            if Portable.pointer_eq (previous, sources) then result
            else summarize sources
        | [] => summarize sources
  end

val positions_of_sources : (simpLib.thname option * thm) list ->
                           abstraction_position HOLset.set =
  memoized_source_fold
    (fn (theorem, found) => rule_abstraction_positions theorem found)
    no_positions

(* A binding's few positions joined to its simpset's many: the same two
   meet at every invocation, and in every application of a tactic given
   the same rules, so the join is kept and is the same set each time.
   The simpset's positions are kept summaries, compared by identity. *)
val joined_positions =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8
      (fn (few, many) => fn (few', many') =>
         Portable.pointer_eq (many, many') andalso HOLset.equal (few, few'))
      HOLset.union)

(* The traversal contracts an abstraction argument with ETA_CONV, which
   instantiates ETA_AX before it finds that a body is not an eta-redex;
   keeping such an argument is the same walk, without the instances. *)
fun is_eta_redex abstraction =
  let val (variable, body) = dest_abs abstraction
  in
    is_comb body andalso aconv (rand body) variable andalso
    not (free_in variable (rator body))
  end

(* Keeps an eta-redex at one of [positions]; [observe] is told each
   position that is looked up. *)
fun observed_position_policy observe charge positions
      : Traverse.child_first_policy =
  let
    fun keep tm =
      not (is_eta_redex (rand tm)) orelse
      let
        val (head, args) = strip_comb tm
        val {Name, ...} = Term.dest_thy_constid head
        val position = (Name, length args)
        val _ = observe position
      in
        HOLset.member (positions, position)
      end
      handle HOL_ERR _ => false
  in
    {charge=charge, keep_abstraction=keep}
  end

val position_policy = observed_position_policy (fn _ => ())

fun abstraction_policy charge ss arguments =
  let
    val (sources,supplied) = simpLib.rewrite_sources ss arguments
    val positions = List.foldl
      (fn (theorem,found) => rule_abstraction_positions theorem found)
      (positions_of_sources sources) supplied
  in position_policy charge positions end

(* A simpset with its static ORDER and LINARITH decision procedures, its
   read statements' (see [read_at]) and its context-free arithmetic
   solver removed, and which of the four it carried.  The solver is
   looked for on its own: a simpset can carry it without the fragment, as
   aesop's does. *)
type decision_base =
  {stripped : simpLib.simpset, order : bool, linarith : bool,
   reads : bool, solver : bool}

(* A source has no LHS view when it is unconditional and the pre-test
   (may_reduce_arguments of simpLib's prepare_child_first) rules out
   reducing its LHS's arguments; when normalizing the arguments leaves
   the LHS as it was; when the normalized LHS meets the RHS or its
   normal form; when renaming the source's variables changes the view;
   when the per-source normalization allowance runs out; and when the
   derivation fails or the view would keep an assumed premise as a
   hypothesis. *)
type lhs_view_entry =
  {origin : simpLib.rewrite_source, view : thm option,
   footprint : term list, consulted : abstraction_position HOLset.set,
   normalization : int}

fun rename_view_variables theorem =
  let
    val variables = HOLset.listItems
      (Term.FVL (concl theorem :: hyp theorem) Term.empty_tmset)
    val width = size (Int.toString (length variables))
    val prefix = "lhs_view_"
    (* [variant] only appends primes and also checks declared constants. *)
    val avoids =
      List.filter (String.isPrefix prefix o fst o dest_var) variables
    val fresh = Lib.mapi
      (fn n => fn variable => variant avoids
        (mk_var (prefix ^ StringCvt.padLeft #"0" width (Int.toString n),
                 type_of variable)))
      (rev variables)
    val replacements = ListPair.mapEq
      (fn (v,w) => {redex=v,residue=w}) (variables,rev fresh)
    val inverse = map
      (fn {redex,residue} => {redex=residue,residue=redex}) replacements
  in (Thm.INST replacements theorem,Term.subst inverse) end

fun frag_present ss =
  let val names = simpLib.ssfrag_names_of ss
  in fn name => Lib.mem name names end

fun remove_present_frags names ss =
  simpLib.remove_ssfrags_preserving_controls
    (List.filter (frag_present ss) names) ss
  handle Conv.UNCHANGED => ss

(* LHS views are derived from a view base: the simpset with its
   linear-arithmetic fragment and solver stripped.  Views must not depend
   on arithmetic: those procedures carry the [arith] facts of the context
   the simpset was derived for, and a view table is reused as the
   predecessor of another simpset's, which may carry other facts.  An
   invocation runs them on its goal with its own context.

   A table records the base it was derived from, so whether a table is
   stale for a simpset is a question about their bases: clasimp
   simpsets that differ only in their [arith] facts share one.  A
   clasimp-derived value's base is the strip of its core, with the
   bottom-up layer added; the core keeps whatever linear-arithmetic
   procedures srw_ss itself carries.  Any other simpset's base is its own
   strip, memoised for the most recent simpset.  The base is delayed, so
   that a cache hit forces no strip.

   simpLib gives a decision procedure, relational ones included, the
   rewrites of every fragment added after it as context, and views are
   derived in the simpset's own order, so a procedure sees the rewrites
   it sees at goal time.  A base is kept as the [derivation] simpset,
   the strip, and its [core], the derivation without its procedure
   fragments (named fragments that carry such procedures, and
   congruence rules at most, but no rewrite or conversion), delayed.
   Views depend on the core's rewrites through the terms the derivation
   visits, which an entry's footprint records, so a change of them makes
   stale only the entries whose footprint it reaches.  A procedure is
   offered every term a derivation visits, with the rewrites as its
   context, so a change of a rewrite it reads can change any entry its
   answer reaches.  What a procedure fragment reads is its [reads]: the
   terms a context theorem can change its answer on, none for a theorem
   it does not read (see [declare_context_reads]).  A
   relational procedure reads the theorems of its relation and of the
   relations its subset theorems name, and changes its answer on the
   terms their left-hand sides match, as simpLib's relational reducer
   stores them.  A base whose procedures all declare their reads has
   [reads], the union, and a change of rewrites makes stale the entries
   that the changed rewrites' own keys and their reads reach; one with a
   procedure that declares none has no [reads], and any change of
   rewrites makes every entry stale. *)
datatype reach =
    (* The terms that a rewrite with this key, its fixed variables and
       its left-hand side, may apply to. *)
    Matching of term list * term
    (* The literals [r x y] and [~r x y], for any [r], with [x] and [y] of
       an instance of this type, in a derivation that has a theorem or an
       assumption naming an order predicate. *)
  | Literals of hol_type
type context_reads = thm -> reach list

type view_base =
  {core : simpLib.simpset Susp.susp,
   derivation : simpLib.simpset Susp.susp,
   procedures : simpLib.ssfrag list Susp.susp,
   reads : context_reads option,
   (* Whether the order procedure sees a rewrite that names an order. *)
   ordered : bool Susp.susp}

val bottom_up_fragment_name = "clasimp-bottom-up"

val declared_reads =
  ref (Binarymap.mkDict String.compare
         : (string, context_reads) Binarymap.dict)

fun declare_reach (name, reads) =
  declared_reads := Binarymap.insert (!declared_reads, name, reads)

fun declare_context_reads (name, reads) =
  declare_reach (name, map Matching o reads)

(* The bottom-up layer's procedures read no context, and neither do the
   read statements, the bounded-membership reducer among the weak
   congruences or patternMatchesLib's PMATCH simplification, whose
   context functions keep none: what they ask the simplifier is a
   recursion the derivation observes. *)
val _ = declare_context_reads (bottom_up_fragment_name, K [])
val _ = declare_context_reads (read_statements_name, K [])
val _ = declare_context_reads ("CONGWEAK", K [])
val _ = declare_context_reads ("patternMatchesSimp", K [])

fun names_order theorem = orderData.has_order_axiom [theorem]

(* A procedure sees the rewrites of the fragments added after it. *)
fun order_sees_order ss =
  let
    fun newer [] = []
      | newer (fragment :: rest) =
          if simpLib.frag_name fragment = SOME "ORDER" then rest
          else newer rest
  in
    List.exists (List.exists names_order o simpLib.frag_rewrites)
      (newer (List.rev (simpLib.ssfrags_of ss)))
  end

(* The type whose terms [tm] relates, if it is a literal. *)
fun literal_type tm =
  let
    val atom = Option.getOpt (Lib.total boolSyntax.dest_neg tm, tm)
    val (domain, range) = Type.dom_rng (type_of (rator (rator atom)))
  in
    if range = (domain --> bool) then SOME domain else NONE
  end
  handle HOL_ERR _ => NONE

(* orderLib's ORDER_DP decides a literal of an order from the contexts
   the order axioms among its context theorems give, and from the facts
   the top-level conjuncts of the others state.  A theorem with an
   order axiom can give a context for any relation, as can one whose
   relation is loose: each of those reaches every term.  Any other fact
   counts only where the procedure has an order to decide a literal in.
   There an equation or its negation joins the chains of every relation on
   its type, and [R a b] those of [R], of its strict part and of its
   reflexive closure, and antisymmetry decides equations by it.  So a fact
   reaches the literals of the type it relates; a relation inside it can
   be the one that literals of the type that one relates are decided in.
   A conjunct that is no binary application states no fact.  The
   procedure leaves linarith's relations to it (see add_ambient_order),
   so a conjunct naming orders only of those is not read at all. *)
local
  val every = Matching ([], mk_var ("x", bool))
  fun binary atom =
    let val (operator, right) = dest_comb atom
    in (rator operator, rand operator, right) end
  fun fact_reads theorem =
    let
      val fixed = free_varsl (hyp theorem)
      fun loose term =
        List.exists (fn variable => not (boolSyntax.tmem variable fixed))
          (free_vars term) orelse
        not (null (type_vars_in_term term))
      fun atom_keys atom =
        case Lib.total binary atom of
            NONE => SOME []
          | SOME (relation, left, right) =>
              if not (is_const relation) andalso loose relation
              then NONE
              else if type_of left <> type_of right then
                if null (type_vars_in_term relation) then SOME []
                else NONE
              else
                SOME (map Literals
                  (type_of left ::
                   List.mapPartial literal_type
                     (find_terms (null o type_vars_in_term) atom)))
      fun conjunct_keys term =
        if boolSyntax.is_conj term then
          case conjunct_keys (rand (rator term)) of
              NONE => NONE
            | SOME left =>
                Option.map (fn right => left @ right)
                  (conjunct_keys (rand term))
        else
          atom_keys
            (Option.getOpt (Lib.total boolSyntax.dest_neg term, term))
    in
      case conjunct_keys (concl theorem) of
          NONE => [every]
        | SOME keys => keys
    end
in
  fun order_reads theorem =
    if orderData.has_order_axiom [theorem] then
      case orderData.read_context linarithLib.decides_relation
             (Drule.CONJUNCTS theorem) of
          (_, true) => [every]
        | (facts, false) => List.concat (map fact_reads facts)
    else fact_reads theorem
end

val _ = declare_reach ("ORDER", order_reads)

(* As simpLib's relational reducer files a context theorem
   ([simpLib.mk_reducer]'s munger): conjuncts and the conclusions of
   implications, at the relation or, through a subset theorem, at the
   relation it names. *)
fun relational_reads ({refl, subsets, ...} : simpLib.relsimpdata) =
  let
    val (relation, _) =
      dest_comb (rator (#2 (boolSyntax.strip_forall (concl refl))))
    val subset_relations =
      map (rator o rator o #1 o boolSyntax.dest_imp o #2 o
           boolSyntax.strip_forall o concl)
        subsets
    fun binary term =
      let val (operator_left, right) = dest_comb term
      in (dest_comb operator_left, right) end
    fun under_foralls term =
      if boolSyntax.is_forall term then
        under_foralls (#2 (boolSyntax.dest_forall term))
      else term
    fun keys strip fixed conclusion =
      case Lib.total binary (strip conclusion) of
          NONE => []
        | SOME ((operator, left), right) =>
            if same_const operator boolSyntax.conjunction then
              keys strip fixed left @ keys strip fixed right
            else if same_const operator boolSyntax.implication then
              keys strip fixed right
            else if Opening.samerel relation operator orelse
                    List.exists (aconv operator) subset_relations
            then [Matching (fixed, left)]
            else []
  in
    (* Whether a theorem has keys does not depend on the names of its
       bound variables, which are renamed apart only for the keys. *)
    fn theorem =>
      if null (keys under_foralls [] (concl theorem)) then []
      else
        keys (#2 o boolSyntax.strip_forall) (free_varsl (hyp theorem))
          (concl (Drule.SPEC_ALL theorem))
  end

(* A procedure fragment's reads: those of its relations, with those
   declared under its name when it carries decision procedures. *)
fun fragment_reads fragment =
  let
    val {dprocs, relsimps, ...} = simpLib.dest_ssfrag fragment
    val relational = map relational_reads relsimps
    val declared =
      if null dprocs then SOME []
      else
        case simpLib.frag_name fragment of
            NONE => NONE
          | SOME name =>
              Option.map (fn reads => [reads])
                (Binarymap.peek (!declared_reads, name))
  in
    Option.map
      (fn declared =>
         let val readers = declared @ relational
         in fn theorem => List.concat (map (fn reads => reads theorem) readers)
         end)
      declared
  end

fun union_reads readss =
  if List.all Option.isSome readss then
    SOME (fn theorem =>
            List.concat (map (fn reads => valOf reads theorem) readss))
  else NONE

fun is_procedure_fragment fragment =
  let val {dprocs, rewrs, convs, ac, filter, relsimps, has_extensions, ...} =
        simpLib.dest_ssfrag fragment
  in
    not (null dprocs andalso null relsimps) andalso null rewrs andalso
    null convs andalso null ac andalso not (Option.isSome filter) andalso
    not has_extensions
  end

(* A procedure sees only the rewrites installed after it. Comparing the
   procedures alone misses a fact moved from one side of a procedure to
   the other, even when the core has exactly the same rewrite sources.
   Keep their history up to the last procedure. Later additions are
   handled by the ordinary rewrite dependency check. *)
fun procedure_history [] = []
  | procedure_history (history as fragment :: older) =
      if is_procedure_fragment fragment then history
      else procedure_history older

(* The fragments, oldest first, whose rewrites the procedure fragments
   [procedures] were last found not to read, under the declarations
   [declared].  Scopes of one simpset share most fragments. *)
val unread_fragments =
  memoUtil.per_thread (fn () =>
    ref (NONE : {procedures : simpLib.ssfrag list,
                 declared : (string, context_reads) Binarymap.dict,
                 unread : simpLib.ssfrag list} option))

(* The core and the derivation are made when first needed, the core by
   one replay of the simpset's history: an update that finds nothing
   stale builds no derivation.  A procedure sees as context the rewrites
   added after it, so the derivation replays the history with the
   procedures in place, unless the procedures declare that they read
   none of the simpset's rewrites: they then answer as they do with no
   context, and the derivation is the core with them added on top.  Their
   congruence rules then come after the core's, which changes nothing
   where they are for relations the core has no congruence rule for. *)
fun strip_view_procedures ss : view_base =
  let
    val linarith = linarithLib.linarith_fragment_name
    fun strip names =
      remove_present_frags names ss
      |> simpLib.remove_solver linarithLib.linarith_solver_name
    val fragments =
      List.filter
        (fn fragment =>
           Option.getOpt (Option.map (fn name => name <> linarith)
                            (simpLib.frag_name fragment), true))
        (simpLib.ssfrags_of ss)
    val named =
      List.filter
        (fn fragment =>
           is_procedure_fragment fragment andalso
           Option.isSome (simpLib.frag_name fragment))
        fragments
    val names = List.mapPartial simpLib.frag_name named
    val named_reads = map fragment_reads named
    val reads = union_reads named_reads
    val core = Susp.delay (fn () => strip (linarith :: names))
    fun congruence_relations fragment =
      let val {congs, threaded_congs, ...} = simpLib.dest_ssfrag fragment
      in
        map (fn theorem =>
               #1 (strip_comb (rator (rator
                 (#2 (boolSyntax.strip_imp
                   (#2 (boolSyntax.strip_forall (concl theorem)))))))))
          (congs @ threaded_congs)
      end
    fun own_relations () =
      let
        val core_relations =
          List.concat (map congruence_relations
            (List.filter (fn fragment =>
               not (List.exists (curry Portable.pointer_eq fragment) named))
             fragments))
        fun same_relation relation other =
          if is_const relation andalso is_const other then
            same_const relation other
          else aconv relation other
      in
        List.all
          (fn relation =>
             not (List.exists (same_relation relation) core_relations))
          (List.concat (map congruence_relations named))
      end
    (* The history lists the fragments newest first, and a procedure
       sees the rewrites of those before it. *)
    fun reads_no_rewrite readers =
      let
        fun from_oldest_procedure [] = []
          | from_oldest_procedure (fragment :: newer) =
              if List.exists (curry Portable.pointer_eq fragment) named
              then fragment :: newer
              else from_oldest_procedure newer
        val seen = from_oldest_procedure (List.rev fragments)
        val declared = !declared_reads
        val known =
          case !(unread_fragments ()) of
              SOME {procedures, declared = known_declared, unread} =>
                if ListPair.allEq Portable.pointer_eq (procedures, named)
                   andalso Portable.pointer_eq (declared, known_declared)
                then unread else []
            | NONE => []
        fun unread fragment =
          let val theorems = simpLib.frag_rewrites fragment
          in List.all (fn reads => List.all (null o reads) theorems) readers
          end
        fun check [] _ = true
          | check (fragment :: newer) known =
              case known of
                  previous :: known_newer =>
                    (Portable.pointer_eq (fragment, previous) orelse
                     unread fragment) andalso check newer known_newer
                | [] => unread fragment andalso check newer []
        val result = check seen known
      in
        if result then
          unread_fragments () :=
            SOME {procedures = named, declared = declared, unread = seen}
        else ();
        result
      end
    fun derivation () =
      if Option.isSome reads andalso
         reads_no_rewrite (map valOf named_reads) andalso own_relations ()
      then
        List.foldr (fn (fragment, ss) => simpLib.++ (ss, fragment))
          (Susp.force core) named
      else strip [linarith]
    val derivation = Susp.delay derivation
  in
    {core = core,
     derivation = derivation,
     ordered = Susp.delay (fn () => order_sees_order (Susp.force derivation)),
     procedures = Susp.delay (fn () => procedure_history fragments),
     reads = reads}
  end

val view_derivation_base =
  memoUtil.per_thread_function (fn () =>
    memoUtil.keyed_memo (Lib.curry Portable.pointer_eq) strip_view_procedures)

fun stripped_view_base ss : view_base Susp.susp =
  Susp.delay (fn () => view_derivation_base ss)

(* The base with a layer added on top of its derivation simpset; the
   layer must be procedure fragments that read no context, which the core
   leaves out. *)
fun layered_view_base add ({core, derivation, reads, ...} : view_base)
      : view_base =
  let val derivation = Susp.delay (fn () => add (Susp.force derivation))
  in
    {core = core, derivation = derivation,
     ordered = Susp.delay (fn () => order_sees_order (Susp.force derivation)),
     procedures = Susp.delay (fn () =>
       procedure_history (simpLib.ssfrags_of (Susp.force derivation))),
     reads = reads}
  end

(* What the procedures of either base read of the rewrites, where they
   all declare it. *)
fun either_reads (old : view_base, new : view_base) : context_reads option =
  case (#reads old, #reads new) of
      (SOME old_reads, SOME new_reads) =>
        SOME (fn theorem => old_reads theorem @ new_reads theorem)
    | _ => NONE

(* Whether views derived from two bases may differ beyond what changed
   among their rewrites: by the keyed conversions that changed ([keys])
   or in all ([rebuild]).  A base shares its procedures, delayed, only
   with one made of it by suspending rewrites, which changes nothing
   else.  Where one has a procedure that declares no
   reads, any change makes every entry stale, so the derivations are
   compared as they are, and their cores are not built. *)
fun view_base_changes (old : view_base, new : view_base) =
  if Portable.pointer_eq (#procedures old, #procedures new) then
    {keys = [], rebuild = false}
  else case either_reads (old, new) of
      SOME _ =>
        let
          val {keys, rebuild, ...} = simpLib.rewrite_context_changes
            (Susp.force (#core old), Susp.force (#core new))
        in
          {keys = keys,
           rebuild = rebuild orelse
             not (ListPair.allEq Portable.pointer_eq
                    (Susp.force (#procedures old),
                     Susp.force (#procedures new)))}
        end
    | NONE =>
        let
          val {keys, rebuild, ...} = simpLib.rewrite_context_changes
            (Susp.force (#derivation old), Susp.force (#derivation new))
        in {keys = keys, rebuild = rebuild} end

(* The private allowance of a view (RESOURCE_BUDGETS.md): each source
   may spend [view_allowance_steps] normalization steps, each also charged
   to [caller_charge], whose exceptions propagate.  [charge] spends a step
   and raises an exception [exhausted] recognises once the source's steps
   are spent; [renew] restarts the allowance for the next source, and
   [used] counts the steps the current one spent.
     [renew_shared] is for the sources of one call, which pays for each
   that is rewritten for ever, and gives a source the steps asked for.
   Once one has spent its steps to no end, the later ones have no more than
   half as many, but [view_allowance_steps] in any case.  When the call
   would then have less than another [view_allowance_steps] of the steps it
   has [left], they have [least_view_steps], so that the search still has
   some.  It returns the steps it grants, and [count] counts the steps of a
   conversion that is kept and not made again.
     A small source can expand into a large term and spend its base grant.
   In that case [renew_ordinary] can still give a larger source its size
   allowance from the surplus after reserving a grant for each later
   source. Do not extend the allowance again after a large cutoff. *)
val view_allowance_steps = 20000
val least_view_steps = 1000

fun view_allowance left caller_charge =
  let
    exception Exhausted
    val granted = ref view_allowance_steps
    val remaining = ref view_allowance_steps
    val most = ref NONE
    val large_cut = ref false
    fun renew steps = (granted := steps; remaining := steps)
    fun affords_another () =
      case left () of
          SOME units => units >= 2 * view_allowance_steps
        | NONE => true
    fun renew_ordinary surplus steps =
      let
        val _ =
          if !remaining <> 0 then ()
          else
            (if !granted > view_allowance_steps then large_cut := true
             else ();
             if !most = SOME view_allowance_steps then ()
             else most := SOME (Int.max (view_allowance_steps,
                                         !granted div 2)))
        fun cap n =
          if not (affords_another ()) then least_view_steps
          else if !large_cut orelse steps <= n then n
          else Int.max (n, surplus ())
      in
        renew (case !most of NONE => steps | SOME n => Int.min (steps,cap n));
        !granted
      end
  in
    {charge = fn () =>
       if !remaining <= 0 then raise Exhausted
       else (remaining := !remaining - 1; caller_charge ()),
     renew = fn () => renew view_allowance_steps,
     renew_shared = renew_ordinary (K 0),
     renew_ordinary = renew_ordinary,
     count = fn steps => remaining := !remaining - steps,
     used = fn () => !granted - !remaining,
     exhausted = fn Exhausted => true | _ => false}
  end

(* The normalization steps left to a call that allocates its budget. *)
fun steps_left own_budget budget () =
  if own_budget then
    searchBudget.remaining budget searchBudget.Normalization
  else NONE

fun is_bounded theorem =
  case BoundedRewrites.dest_tagged_rewrite theorem of
      (_,BoundedRewrites.BOUNDED _) => true
    | _ => false

(* A memo hit charges the units the derivation it replaces charged,
   including those spent before a cutoff. *)
fun replay_normalization charge units =
  let fun loop 0 = () | loop n = (charge (); loop (n-1))
  in loop units end

(* An unfamiliar filter may introduce new rewrites or bounds. *)
fun familiar_filter fragment filter =
  not (isSome filter) orelse
  List.exists (fn f => Portable.pointer_eq (fragment,f))
    [assumption_orientation_ss, assumed_emptiness_ss, pureSimps.PURE_ss,
     predicate_membership_ss, numeral_successor_ss, successor_ss]

(* [clear_rules] retains the rewrite maker as a configuration change,
   without the fragments that supplied its filters. *)
fun visible_maker (simpLib.FRAGMENT _ :: _) = true
  | visible_maker _ = false

fun known_filter fragment =
  let val data = simpLib.dest_ssfrag fragment
  in if familiar_filter fragment (#filter data) then SOME data else NONE end

(* A bundle may have been compiled with a different rewrite maker. *)
val unbounded_rewrites =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
      (fn ss =>
         let
           val {history,limit,...} = simpLib.dest_simpset ss
           fun independent (simpLib.FRAGMENT {fragment,has_prepared_rules}) =
                 not has_prepared_rules andalso
                 Option.isSome (known_filter fragment) andalso
                 not (List.exists is_bounded (simpLib.frag_rewrites fragment))
             | independent _ = true
         in
           not (Option.isSome limit) andalso List.all independent history
         end))

(* A view restates a source with its left-hand side's arguments in the
   normal form of [base].  Every source of the inventory is a candidate,
   whatever the goal.  Each source has an allowance of 20000
   normalization steps, each also charged to [caller_charge], whose
   exceptions propagate.  The footprint is every term the derivation
   inspected, and [consulted] every abstraction position it looked up,
   for dependency invalidation. *)
fun prepare_lhs_view_derivation_with_positions caller_charge base positions =
  let
    datatype candidate_result =
        Rejected
      | Candidate of term * term * thm
    val callback_failure = ref (NONE : exn option)
    val footprint = ref (HOLset.empty Term.compare)
    fun remember tm = footprint := HOLset.add (!footprint, tm)
    val consulted = ref no_positions
    fun consult position =
      consulted := HOLset.add (!consulted, position)
    fun inventory tm =
      (remember tm;
       if is_comb tm then (inventory (rator tm); inventory (rand tm))
       else if is_abs tm then inventory (#2 (dest_abs tm))
       else ())
    val allowance =
      view_allowance (K NONE) (fn () =>
        caller_charge ()
          handle e => (callback_failure := SOME e; raise e))
    val policy =
      observed_position_policy consult (#charge allowance) positions
    val prepared =
      simpLib.prepare_child_first_observed remember policy base
    (* Many left-hand sides have the very same arguments. In the absence
       of premises, keep the ones the traversal leaves unchanged, with
       their dependencies and work. Keep no binders: the terms visited
       under one depend on the name it opens with. A walk that runs out
       of steps records only the part it reaches. A bounded rewrite has
       one allowance for all the arguments together, so those traversals
       are never taken apart. *)
    val unchanged = ref Termtab.empty
    val normalize = #normalize prepared []
    fun inspect term =
      let
        val earlier = !footprint and positions = !consulted
        val start = #used allowance ()
        fun restore () =
          (footprint := HOLset.union (earlier, !footprint);
           consulted := HOLset.union (positions, !consulted))
        fun walk () =
          let
            val _ = footprint := Term.empty_tmset
            val _ = consulted := no_positions
            val th = normalize term
            val cost = #used allowance () - start
          in
            if null (hyp th) andalso aconv term (rand (concl th)) andalso
               not (Lib.can (find_term is_abs) term) then
              unchanged := Termtab.update
                (term, (cost, !footprint, !consulted)) (!unchanged)
            else ();
            th
          end
      in Portable.finally restore walk () end
    fun argument term =
      case Termtab.lookup (!unchanged) term of
          SOME (cost,read,asked) =>
            if cost > view_allowance_steps - #used allowance () then
              normalize term
            else
              (replay_normalization (#charge allowance) cost;
               footprint := HOLset.union (!footprint,read);
               consulted := HOLset.union (!consulted,asked);
               Thm.REFL term)
        | NONE => inspect term
    val plain = Susp.delay (fn () =>
      if unbounded_rewrites base then
        Traverse.NORMALIZE_ARGUMENTS policy argument
      else #arguments prepared [])
    fun candidate theorem =
      let
        val specialised = Drule.SPEC_ALL theorem
        val _ = List.app inventory (concl specialised :: hyp specialised)
        val (premises, equation) =
          boolSyntax.strip_imp_only (concl specialised)
        val (left, right) = boolSyntax.dest_eq equation
      in
        if null premises andalso
           not (#may_reduce_arguments prepared left) then
          Rejected
        else
          let
            val assumptions = map Thm.ASSUME premises
            val normal =
              if null assumptions then Susp.force plain left
              else #arguments prepared assumptions left
            val left' = boolSyntax.rhs (concl normal)
            val _ = inventory left'
          in
            if aconv left left' then Rejected
            else if aconv left' right then Rejected
            else
              let
                val right_normal = #normalize prepared assumptions right
                val right' = boolSyntax.rhs (concl right_normal)
                val _ = inventory right'
                val body = List.foldl
                  (fn (p, th) => Thm.MP th (Thm.ASSUME p))
                  specialised premises
                val derived = Thm.TRANS (Thm.SYM normal) body
                val discharged = List.foldr
                  (fn (p, th) => Thm.DISCH p th) derived premises
              in
                if aconv left' right' then Rejected
                else if not (null (hyp discharged)) then
                  Rejected
                else Candidate (left', right', Drule.GEN_ALL discharged)
              end
          end
      end
    fun derive theorem =
      case candidate theorem of
          Rejected => NONE
        | Candidate (left, right, view) =>
            let val (other, undo) =
                  rename_view_variables (Drule.SPEC_ALL theorem)
            in
              case candidate other of
                  Candidate (left', right', _) =>
                    if aconv left (undo left') andalso
                       aconv right (undo right')
                    then SOME view
                    else NONE
                | Rejected => NONE
            end
    fun one origin : lhs_view_entry =
      let
        val (_, theorem) = simpLib.source_rewrite origin
        val _ = #renew allowance ()
        val _ = callback_failure := NONE
        val _ = footprint := HOLset.empty Term.compare
        val _ = consulted := no_positions
        val view =
          derive theorem
          handle HOL_ERR _ =>
                   (case !callback_failure of
                        SOME e => raise e
                      | NONE => NONE)
               | e =>
                   if #exhausted allowance e then NONE
                   else raise e
      in
        {origin=origin, view=view,
         footprint=HOLset.listItems (!footprint),
         consulted= !consulted,
         normalization= #used allowance ()}
      end
  in one end

(* The decision bases [derive_simpset] made with the simpsets it derived,
   the most recent first. *)
val derived_decision_bases =
  memoUtil.per_thread (fn () =>
    ref ([] : (simpLib.simpset * decision_base Susp.susp) list))

fun note_decision_base ss base =
  derived_decision_bases () :=
    (ss, base) ::
    List.take (!(derived_decision_bases ()),
               Int.min (31, length (!(derived_decision_bases ()))))

fun noted_decision_base ss =
  List.exists (fn (derived, _) => Portable.pointer_eq (derived, ss))
    (!(derived_decision_bases ()))

(* Decision-fragment replay must retain consumed native rewrite controls. *)
fun replayed_decision_base ss =
  let
    val present = frag_present ss
    val removed =
      remove_present_frags
        ["ORDER", linarithLib.linarith_fragment_name, read_statements_name] ss
    (* Test the original simpset: the solver may have been part of a
       removed fragment, or removed separately from its reducer. *)
    val remove = simpLib.remove_solver linarithLib.linarith_solver_name
    val stripped = remove removed
  in
    {stripped = stripped,
     order = present "ORDER",
     linarith = present linarithLib.linarith_fragment_name,
     reads = present read_statements_name,
     solver = not (Portable.pointer_eq (remove ss, ss))}
  end

(* Whether [ss] carries a decision procedure [replayed_decision_base] would
   take out. *)
fun carries_decisions ss =
  frag_present ss "ORDER" orelse
  frag_present ss linarithLib.linarith_fragment_name orelse
  frag_present ss read_statements_name orelse
  not (Portable.pointer_eq
         (simpLib.remove_solver linarithLib.linarith_solver_name ss, ss))

fun strip_decisions ss =
  case List.find (fn (derived, _) => Portable.pointer_eq (derived, ss))
         (!(derived_decision_bases ())) of
      SOME (_, base) =>
        (* Deriving the same layer twice can install two counters. A
           suspension uses the actual history, and an unmasked use
           must spend the very same surviving counters. *)
        if unbounded_rewrites ss andalso
           visible_maker (#history (simpLib.dest_simpset ss))
        then Susp.force base else replayed_decision_base ss
    | NONE => replayed_decision_base ss

fun supplied_view_associations entries = List.mapPartial
  (fn ({origin,view,...} : lhs_view_entry) =>
    Option.map (fn theorem => (origin,theorem)) view) entries

type source_set = simpLib.rewrite_source HOLset.set
type source_index = (simpLib.rewrite_source,lhs_view_entry) Binarymap.dict
(* The footprint terms of what is kept, by head constant, and what has a
   literal in its footprint and an order to decide it in, by the type of
   the terms related. *)
type 'a dependency_index =
  {heads : (KernelSig.kernelid,(term * 'a) list) Binarymap.dict,
   literals : (hol_type,'a list) Binarymap.dict}

(* What the linear-arithmetic procedures read besides a simpset. *)
type arithmetic_data =
  {facts : thm list,splits : thm list,generation : int}

(* A claset rule's view in a table's simpset, NONE if it has none there,
   with the work of the conversion.  Simpset rebuilds belong to the
   current group, not this record.  [cut] says that the conversion had
   fewer steps than the rule's size calls for and spent them all, so that
   with more it may have a view.  The footprints of the views are in
   [dependencies], under their numbers. *)
type kept_transport =
  {number : int,theorem : thm,exemption : clasetRules.spine_exemption,
   view : thm option,spent : searchBudget.usage,cut : bool,
   omitted : thm list ref}
type transport_table =
  {data : arithmetic_data,count : int,
   views : kept_transport list Termtab.table,
   dependencies : int dependency_index}
(* Positions from the oldest end of the raw rewrite history. Newer
   rewrites do not displace the ones already indexed. *)
type transport_retry =
  {source : thm, exemption : clasetRules.spine_exemption,
   omitted : int HOLset.set, reached : int HOLset.set,
   steps : int, used : int, cost : int}
type retry_plan =
  {arithmetic : arithmetic_data, trials : transport_retry list,
   declared : (string, context_reads) Binarymap.dict}
type exclusion_index =
  {retries : retry_plan option ref,
   statements : thm vector, exact : int list Termtab.table,
   sides : (int * term option list) list Termtab.table}
type converse_rewriter = simpLib.rewrite_source * conv Susp.susp option
type rewrite_pattern_index = (converse_rewriter * hol_type) Net.net
datatype lhs_view_table = LHSViewTable of
  {simpset : simpLib.simpset, base : view_base Susp.susp,
   sources : simpLib.rewrite_source list, entries : lhs_view_entry list,
   index : source_index Susp.susp,
   dependencies : simpLib.rewrite_source dependency_index Susp.susp,
   positions : abstraction_position HOLset.set,
   generation : int,transports : transport_table option ref,
   exclusions : exclusion_index option ref}

fun lhs_view_table_entries (LHSViewTable data) = #entries data

val next_view_generation = Portable.make_counter {init = 1, inc = 1}
val source_compare = simpLib.rewrite_source_compare
val no_sources = HOLset.empty source_compare
val no_numbers = HOLset.empty Int.compare
val no_converse_rewriters : converse_rewriter HOLset.set =
  HOLset.empty (fn ((left, _), (right, _)) => source_compare (left, right))

(* Net.match conservatively indexes the same first-order patterns as
   REWR_CONV. Keep the type for the converse walk's compatibility check
   and share the matcher for each origin. Force it only after charging. *)
fun pattern_key source =
  let
    val theorem = Drule.SPEC_ALL (#2 (simpLib.source_rewrite source))
  in
    (theorem, boolSyntax.lhs (#2 (boolSyntax.strip_imp_only (concl theorem))))
  end

fun enter_pattern (source,index) =
  let
    val (theorem,left) = pattern_key source
    val rewrite =
      if HOLset.isEmpty (hypset theorem) andalso
         boolSyntax.is_eq (concl theorem) then
        SOME (Susp.delay (fn () => Conv.REWR_CONV theorem))
      else NONE
  in Net.insert (left,((source,rewrite),type_of left)) index end

fun remove_pattern (source,index) =
  Net.delete
    (#2 (pattern_key source),
     fn ((indexed,_),_) => simpLib.same_rewrite_source (indexed,source))
    index

fun rewrite_pattern_index sources = List.foldl enter_pattern Net.empty sources

(* The index of [sources], given the index of [previous].  A simpset
   rebuilt for one invocation -- a fragment a directive adds, a rewrite
   a filter drops -- keeps most of its rewrites, and the ones it keeps
   are the older ones, which end the list.  The tail the two lists share
   stays indexed: what comes before it in [previous] is removed and what
   comes before it in [sources] entered, and indexing every rewrite
   again is the expense this avoids. *)
fun updated_pattern_index previous index sources =
  let
    val (n,m) = (length sources,length previous)
    val width = Int.min (n,m)
    (* Pairs aligned at the end; the shared tail is the run of equal
       pairs that closes the zip. *)
    val shared = ListPair.foldl
      (fn (left,right,run) =>
        if simpLib.same_rewrite_source (left,right) then run + 1 else 0)
      0 (List.drop (sources,n - width),List.drop (previous,m - width))
  in
    if shared = 0 then rewrite_pattern_index sources
    else
      List.foldl enter_pattern
        (List.foldl remove_pattern index (List.take (previous,m - shared)))
        (List.take (sources,n - shared))
  end

fun table_source_index entries =
  List.foldl
    (fn (entry : lhs_view_entry,sources) =>
      Binarymap.insert (sources,#origin entry,entry))
    (Binarymap.mkDict source_compare) entries

fun no_dependencies () : 'a dependency_index =
  {heads=Binarymap.mkDict KernelSig.id_compare,
   literals=Binarymap.mkDict Type.compare}

fun no_transports data : transport_table =
  {data=data,count=0,views=Termtab.empty,
   dependencies=no_dependencies ()}

(* The types of the literals of a conversion with this footprint, where it
   has an order to decide them in: one its base names, if [ordered], or
   one that a term it visited names. *)
fun decided_types ordered footprint =
  if ordered orelse
     List.exists (orderData.order_predicate o fst o strip_comb) footprint
  then Lib.mk_set (List.mapPartial literal_type footprint)
  else []

fun add_dependencies ordered origin footprint
      ({heads,literals} : 'a dependency_index) : 'a dependency_index =
  let
    fun enter (key,item,index) =
      Binarymap.insert (index,key,item ::
        Option.getOpt (Binarymap.peek (index,key),[]))
    fun add_head (tm,index) =
      case Lib.total Term.dest_thy_constid (fst (strip_comb tm)) of
          NONE => index
        | SOME {Name,...} => enter (Name,(tm,origin),index)
  in
    {heads=List.foldl add_head heads footprint,
     literals=List.foldl (fn (ty,index) => enter (ty,origin,index)) literals
       (decided_types ordered footprint)}
  end

fun table_dependency_index ordered entries =
  List.foldl
    (fn (entry : lhs_view_entry,index) =>
      add_dependencies ordered (#origin entry) (#footprint entry) index)
    (no_dependencies ()) entries

fun reading_net reaches =
  List.foldl
    (fn (Matching (fixed,pattern),net) => Ho_Net.enter (fixed,pattern,()) net
      | (Literals _,net) => net)
    Ho_Net.empty reaches

fun relates_instances reaches =
  let
    val types = Lib.mk_set (List.mapPartial
      (fn Literals ty => SOME ty | Matching _ => NONE) reaches)
  in
    fn domain => List.exists (fn ty => Lib.can (match_type ty) domain) types
  end

(* Whether a conversion with this footprint met one of the terms that
   [reaches] describe. *)
fun reaches_footprint ordered reaches =
  let
    val net = reading_net reaches
    val related = relates_instances reaches
  in
    fn footprint =>
      List.exists (fn tm => not (null (Ho_Net.lookup tm net))) footprint
      orelse List.exists related (decided_types ordered footprint)
  end

(* The constant a term with this key begins with. *)
fun key_head pattern =
  Option.map #Name
    (Lib.total Term.dest_thy_constid (fst (strip_comb pattern)))

(* A key without a constant head is taken to reach every term. *)
fun reaches_every (Matching (_,pattern)) =
      not (Option.isSome (key_head pattern))
  | reaches_every (Literals _) = false

(* The origins with a footprint term that is one of those [reaches]
   describe, added to [none]: for a key, one that the simplifier's net
   would try it on.  NONE when one of them reaches every term. *)
fun reached_origins none ({heads,literals} : 'a dependency_index) reaches =
  if List.exists reaches_every reaches then NONE
  else
    let
      val net = reading_net reaches
      val related = relates_instances reaches
      fun reached ((tm,origin),found) =
        if HOLset.member (found,origin) orelse null (Ho_Net.lookup tm net)
        then found
        else HOLset.add (found,origin)
      val names = Lib.mk_set (List.mapPartial
        (fn Matching (_,pattern) => key_head pattern | Literals _ => NONE)
        reaches)
      val matched = List.foldl
        (fn (name,found) =>
          List.foldl reached found
            (Option.getOpt (Binarymap.peek (heads,name),[])))
        none names
    in
      SOME (Binarymap.foldl
        (fn (domain,origins,found) =>
          if related domain then HOLset.addList (found,origins) else found)
        matched literals)
    end

(* Pairs each source of [added] with a source of [removed] that has the
   same name and theorem, where there is one; returns the unpaired ones
   of each and the pairs (added source, removed source).  A fragment
   added again gives its rewrites new handles, and a rewrite that only
   moved changes nothing a view depends on. *)
fun pair_moved_sources added removed =
  let
    fun content_key source =
      let val (name,theorem) = simpLib.source_rewrite source
      in (name,concl theorem) end
    fun same_hypotheses (a,b) =
      HOLset.equal (hypset (#2 (simpLib.source_rewrite a)),
                    hypset (#2 (simpLib.source_rewrite b)))
    val key_compare = Lib.pair_compare
      (Portable.option_compare (fn (a : KernelSig.kernelname,b) =>
         Lib.pair_compare (String.compare,String.compare)
           ((#Thy a,#Name a),(#Thy b,#Name b))),
       Term.compare)
    val waiting = ref (List.foldl
      (fn (source,index) =>
        let val key = content_key source
        in
          Binarymap.insert (index,key,source ::
            Option.getOpt (Binarymap.peek (index,key),[]))
        end)
      (Binarymap.mkDict key_compare) (rev removed))
    fun take source =
      let val key = content_key source
      in
        case Binarymap.peek (!waiting,key) of
            NONE => NONE
          | SOME candidates =>
              case Lib.total (Lib.pluck
                     (fn old => same_hypotheses (source,old)))
                     candidates of
                  NONE => NONE
                | SOME (old,rest) =>
                    (waiting := Binarymap.insert (!waiting,key,rest);
                     SOME old)
      end
    val (unpaired,moved) = List.foldr
      (fn (source,(unpaired,moved)) =>
        case take source of
            NONE => (source::unpaired,moved)
          | SOME old => (unpaired,(source,old)::moved))
      ([],[]) added
    val paired = List.foldl
      (fn ((_,old),set) => HOLset.add (set,old)) no_sources moved
  in
    (unpaired,
     List.filter (fn source => not (HOLset.member (paired,source))) removed,
     moved)
  end

(* The sources of [kept] left out of a longest run whose positions in
   [old_sources] increase. *)
fun longest_run_complement old_sources kept =
  let
    val (_,positions) = List.foldl
      (fn (source,(n,map)) => (n + 1,Binarymap.insert (map,source,n)))
      (0,Binarymap.mkDict source_compare) old_sources
    val items = Vector.fromList (List.mapPartial
      (fn (source,old) =>
         Option.map (fn n => (source,n)) (Binarymap.peek (positions,old)))
      kept)
    val count = Vector.length items
    fun position i = #2 (Vector.sub (items,i))
    val tails = Array.array (count,0)
    val previous = Array.array (count,~1)
    fun place (i,length) =
      let
        fun search (low,high) =
          if low = high then low
          else
            let val middle = (low + high) div 2
            in
              if position (Array.sub (tails,middle)) < position i
              then search (middle + 1,high)
              else search (low,middle)
            end
        val t = search (0,length)
      in
        if t > 0 then Array.update (previous,i,Array.sub (tails,t - 1))
        else ();
        Array.update (tails,t,i);
        if t = length then length + 1 else length
      end
    val length = List.foldl place 0 (List.tabulate (count,fn i => i))
    val in_run = Array.array (count,false)
    fun mark i = if i < 0 then ()
                 else (Array.update (in_run,i,true);
                       mark (Array.sub (previous,i)))
    val _ = if length > 0 then mark (Array.sub (tails,length - 1)) else ()
  in
    Vector.foldri
      (fn (i,(source,_),found) =>
         if Array.sub (in_run,i) then found else source::found)
      [] items
  end

(* The sources of the new inventory [sources] that keep an entry of the
   predecessor's [old_sources] ([counterpart] gives the old source whose
   entry a source keeps) but not their order.  Where two rewrites that
   changed places both apply, a derivation may use the other one now;
   the longest run in order leaves out one of each such pair, whose key
   then reaches that term.  Kept sources are mostly in order, which one
   walk over the old inventory confirms. *)
fun reordered_sources old_sources sources counterpart =
  let
    fun same (a,b) = source_compare (a,b) = EQUAL
    fun in_order [] _ = true
      | in_order (source::rest) olds =
          case counterpart source of
              NONE => in_order rest olds
            | SOME old =>
                let
                  fun find [] = NONE
                    | find (candidate::later) =
                        if same (old,candidate) then SOME later
                        else find later
                in
                  case find olds of
                      NONE => false
                    | SOME later => in_order rest later
                end
  in
    if in_order sources old_sources then []
    else
      longest_run_complement old_sources
        (List.mapPartial
           (fn source => Option.map (fn old => (source,old))
                           (counterpart source))
           sources)
  end

(* What a compiled rewrite applies to: the instances of its left-hand
   side, with the variables of its hypotheses fixed. *)
fun rewrite_key theorem =
  (free_varsl (hyp theorem),
   boolSyntax.lhs (#2 (boolSyntax.strip_imp_only (concl theorem))))

fun same_statement (theorem,other) =
  Portable.pointer_eq (theorem,other) orelse
  (aconv (concl theorem) (concl other) andalso
   HOLset.equal (hypset theorem,hypset other))

val same_theorems = Lib.list_eq (Lib.curry Portable.pointer_eq)

fun arithmetic_data ctxt : arithmetic_data =
  {facts = linarithData.arith_facts_of ctxt,
   splits = linarithData.arith_split_thms_of ctxt,
   generation = linarithData.generation ()}

fun same_arithmetic (left : arithmetic_data) (right : arithmetic_data) =
  #generation left = #generation right andalso
  same_theorems (#facts left) (#facts right) andalso
  same_theorems (#splits left) (#splits right)

(* The terms that rewrites added to a simpset may change the simplification
   of: those the rewrites apply to and those that the procedures with these
   [reads] answer anew.  NONE when that may be any
   term: a procedure declares no reads, or a rewrite may be a fact to the
   linear-arithmetic procedure, which [reads] leave out and which takes from
   the context no statement without a relation it reads, and none over free
   variables without hypotheses. *)
fun rewrites_reach NONE _ = NONE
  | rewrites_reach (SOME (reads : context_reads)) theorems =
      let
        fun fact theorem =
          (not (null (hyp theorem)) orelse
           null (free_vars (concl theorem))) andalso
          Lib.can (HolKernel.find_term linarithDecomp.is_relevant)
            (concl theorem)
        val rewrites = map Drule.SPEC_ALL theorems
      in
        if List.exists fact rewrites then NONE
        else
          SOME (map (Matching o rewrite_key) rewrites @
                List.concat (map reads theorems))
      end

(* The transports kept with a table, for a call that adds rewrites with
   this reach to its simpset; NONE if they reach every term.  [find]
   gives what is kept for a rule that they do not reach.  [keep] keeps a
   conversion of the call where they reach nothing it was offered, so that
   it is the one the table's own simpset gives. *)
fun kept_transports _ _ NONE = {find=fn _ => NONE,keep=NONE}
  | kept_transports (LHSViewTable {transports,base,...}) data
      (SOME reaches) =
      let
        val ordered = Susp.force (#ordered (Susp.force base))
        val start =
          case !transports of
              SOME table =>
                if same_arithmetic (#data table) data then table
                else no_transports data
            | NONE => no_transports data
        val reached =
          reached_origins no_numbers (#dependencies start) reaches
        val touched = reaches_footprint ordered reaches
        fun find (theorem,exemption) =
          case reached of
              NONE => NONE
            | SOME reached =>
                List.find
                  (fn (kept : kept_transport) =>
                    #exemption kept = exemption andalso
                    same_statement (#theorem kept,theorem) andalso
                    not (HOLset.member (reached,#number kept)))
                  (Termtab.lookup_list (#views start) (concl theorem))
        val table = ref start
        fun keep footprint (theorem,exemption) {view,spent,cut,omitted} =
          if touched footprint then ()
          else
            let
              (* A trial with different omissions has settled too. If it
                 confirmed the cached conversion and price, remember this
                 combination, not a new entry for every group tried. *)
              fun agrees (NONE,NONE) = true
                | agrees (SOME a,SOME b) = same_statement (a,b)
                | agrees _ = false
              fun reuse (old : kept_transport) =
                if #spent old = spent andalso #cut old = cut andalso
                   agrees (#view old,view) then
                  (#omitted old := omitted; true)
                else false
              fun add () =
                let
                  val {data,count,views,dependencies} = !table
                  val kept = {number=count,theorem=theorem,
                              exemption=exemption,view=view,spent=spent,
                              cut=cut,omitted=ref omitted}
                  val next = {data=data,count=count+1,
                              views=Termtab.cons_list (concl theorem,kept)
                                      views,
                              dependencies=add_dependencies ordered count
                                footprint dependencies}
                in table := next; transports := SOME next end
            in
              case find (theorem,exemption) of
                  SOME old => if reuse old then () else add ()
                | NONE => add ()
            end
      in
        {find=find,keep=if Option.isSome reached then SOME keep else NONE}
      end

(* The entry of an index for a source, if the source is the same. *)
fun retained index source =
  case Binarymap.peek (index,source) of
      NONE => NONE
    | SOME (entry : lhs_view_entry) =>
        if simpLib.same_rewrite_source (source,#origin entry)
        then SOME entry else NONE

(* What changed among the rewrites since a table was made: the new
   sources that keep the entry of one the table lost
   ([pair_moved_sources]), and the others. *)
fun changed_rewrites sources (LHSViewTable old) =
  let
    val index = Susp.force (#index old)
    (* Append-mostly inventories share their unchanged suffix. *)
    fun additions remaining added =
      if Portable.pointer_eq (remaining,#sources old) then
        SOME (rev added)
      else case remaining of
               [] => NONE
             | source::rest => additions rest (source::added)
    val shared_additions = additions sources []
    val shared = Option.isSome shared_additions
    val (added,removed,moved) =
      (fn (added,removed) => pair_moved_sources added removed)
      (case shared_additions of
          SOME added =>
            (* A shared suffix still has the last entry at
               each old origin, including repeated origins. *)
            (added, if Binarymap.numItems index =
                       length (#sources old)
                    then []
                    else List.filter
                      (not o Option.isSome o retained index)
                      (#sources old))
        | NONE =>
            let
              val new_index = List.foldl
                (fn (source,index) =>
                  Binarymap.insert (index,source,source))
                (Binarymap.mkDict source_compare) sources
              val added = List.filter
                (not o Option.isSome o retained index) sources
              val removed = List.filter
                (fn source =>
                  case Binarymap.peek (new_index,source) of
                      NONE => true
                    | SOME current =>
                        not (simpLib.same_rewrite_source
                          (source,current)))
                (#sources old)
            in (added,removed) end)
    (* An inventory sharing the old one as its suffix keeps
       the order of every retained source. *)
    val reordered =
      if shared andalso null moved then []
      else
        let
          val unpaired = HOLset.addList (no_sources,added)
          val pairs = List.foldl
            (fn ((source,old),map) =>
               Binarymap.insert (map,source,old))
            (Binarymap.mkDict source_compare) moved
          fun counterpart source =
            if HOLset.member (unpaired,source) then NONE
            else if null moved then SOME source
            else SOME (Option.getOpt
                   (Binarymap.peek (pairs,source),source))
        in
          reordered_sources (#sources old) sources counterpart
        end
    val moved =
      if null reordered then moved
      else
        let
          val set = HOLset.addList (no_sources,reordered)
        in
          List.filter
            (fn (source,_) => not (HOLset.member (set,source)))
            moved
        end
  in
    {moved = moved, changed = added @ removed @ reordered}
  end

(* The keys that the changed rewrites have themselves and through what the
   procedures of the table's base and of [base] read of them, and whether
   these leave no entry of use ([all_stale]), as a key without a head
   does, for it reaches every term. *)
fun reach_of_changes base (LHSViewTable old) {moved, changed} =
  let
    val rewrites = map (#2 o simpLib.source_rewrite) changed
    val keys = map (Matching o rewrite_key) rewrites
  in
    case either_reads (Susp.force (#base old),Susp.force base) of
        NONE =>
          {moved = moved, keys = keys,
           all_stale = not (null changed andalso null moved)}
      | SOME reads =>
          let
            val keys = keys @ List.concat (map reads rewrites)
          in
            {moved = moved, keys = keys,
             all_stale = List.exists reaches_every keys}
          end
  end

(* A table as another's predecessor. *)
fun predecessor base sources table =
  (table,Susp.delay (fn () =>
     reach_of_changes base table (changed_rewrites sources table)))

(* A table for [ss] that reuses [previous]'s entries for the sources whose
   footprint no changed rewrite key reaches: a key reaches a footprint
   term the simplifier's net would try it on.  A new source paired with
   one the predecessor lost keeps that source's entry and is no change.
   An entry that consulted an abstraction position which only one of the
   two tables has is derived anew.  A table is rederived whole when its
   base changed otherwise ([view_base_changes]).  The
   bases are compared last: that may build a simpset for each, which is
   no use where every entry is stale already. *)
fun update_lhs_view_table_with_positions previous base ss positions =
  let
    val sources = simpLib.rewrite_source_handles ss
    val (old_index,dirty,moved) =
      case previous of
          NONE => (Binarymap.mkDict source_compare,NONE,[])
        | SOME (LHSViewTable old,changes) =>
            let
              val {moved,keys,all_stale} = Susp.force changes
              fun reached () =
                let
                  val bases = (Susp.force (#base old),Susp.force base)
                  val {keys=conversions,rebuild} = view_base_changes bases
                in
                  if rebuild then NONE
                  else if null keys andalso null conversions then
                    SOME no_sources
                  else if Option.isSome (either_reads bases)
                  then
                    reached_origins no_sources
                      (Susp.force (#dependencies old))
                      (keys @ map Matching conversions)
                  else NONE
                end
              val selected =
                if all_stale then NONE else reached ()
            in
              (Susp.force (#index old),selected,moved)
            end
    val moved_from = List.foldl
      (fn ((source,old),map) => Binarymap.insert (map,source,old))
      (Binarymap.mkDict source_compare) moved
    val repositioned = case previous of
        NONE => no_positions
      | SOME (LHSViewTable old,_) =>
          HOLset.union (HOLset.difference (#positions old,positions),
                        HOLset.difference (positions,#positions old))
    fun undisturbed (entry : lhs_view_entry) =
      HOLset.isEmpty
        (HOLset.intersection (#consulted entry,repositioned))
    fun reusable source =
      case dirty of
          NONE => NONE
        | SOME found =>
            let
              val origin = Option.getOpt
                (Binarymap.peek (moved_from,source),source)
            in
              if HOLset.member (found,origin) then NONE
              else
                Option.mapPartial (Option.filter undisturbed)
                  (retained old_index origin)
            end
    val derive = Susp.delay (fn () =>
      prepare_lhs_view_derivation_with_positions (fn () => ())
        (Susp.force (#derivation (Susp.force base))) positions)
    fun obtain source =
      case reusable source of
          NONE => Susp.force derive source
        | SOME old =>
          {origin=source,view= #view old,footprint= #footprint old,
           consulted= #consulted old,normalization= #normalization old}
    val entries = map obtain sources
    (* Only predecessor reuse needs these indices. *)
    val index = Susp.delay (fn () => table_source_index entries)
    val dependencies =
      Susp.delay (fn () =>
        table_dependency_index
          (Susp.force (#ordered (Susp.force base))) entries)
  in
    LHSViewTable
      {simpset=ss,base=base,sources=sources,entries=entries,index=index,
       dependencies=dependencies,positions=positions,
       generation=next_view_generation (),
       transports=ref NONE,exclusions=ref NONE}
  end

fun update_lhs_view_table previous base ss =
  update_lhs_view_table_with_positions previous base ss
    (positions_of_sources (#1 (simpLib.rewrite_sources ss [])))

(* The three most recent tables, keyed by simpset identity.  A new
   table's predecessor is a kept table whose source list is a suffix of
   the new one's, else the one with most reusable entries; ties go to
   one with entries still of use, and then to the fewest context
   changes.  A table holds views of every rewrite of
   its simpset, several megabytes; the predecessor chosen has been among
   the three most recent, and a hit has come from the two most recent,
   in the corpus and in runs of one goal's rules on other goals. *)
fun make_lhs_view_cache_of_base () =
  let
    val tables = ref ([] : lhs_view_table list)
    fun base_of (LHSViewTable data) = Susp.force (#base data)
    fun previous [] _ _ = NONE
      | previous prior base sources =
      let
        (* Several tables can share the same native inventory while their
           conversions or decision procedures differ. Break that tie by
           actual context changes before choosing a predecessor. *)
        fun context_rank (table,changes) =
          if #all_stale (Susp.force changes) then (2,0)
          else
            let val {keys,rebuild} =
                  view_base_changes (base_of table,Susp.force base)
            in (if rebuild then 1 else 0,length keys) end
        val rank_compare = Lib.pair_compare (Int.compare,Int.compare)
        (* Only ties need context inspection, and one table can win many. *)
        val ranked = map
          (fn table =>
             let val old = predecessor base sources table
             in (old, Susp.delay (fn () => context_rank old)) end)
          prior
        fun prefer (candidate as (_, rank), old as (_, old_rank)) =
          if rank_compare (Susp.force rank, Susp.force old_rank) = LESS
          then candidate else old
        fun matching remaining = List.filter
          (fn ((LHSViewTable data, _), _) =>
            Portable.pointer_eq (remaining,#sources data)) ranked
        fun suffix remaining =
          case matching remaining of
              first::rest => SOME (List.foldl prefer first rest)
            | [] => case remaining of [] => NONE | _::rest => suffix rest
        fun score (candidate as ((LHSViewTable data, _), _),(best,count)) =
          let
            val index = Susp.force (#index data)
            val reused = List.foldl
              (fn (source,n) =>
                case Binarymap.peek (index,source) of
                    NONE => n
                  | SOME entry =>
                      if simpLib.same_rewrite_source (source,#origin entry)
                      then n+1 else n) 0 sources
          in
            if reused > count then (SOME candidate,reused)
            else if reused = count then
              (SOME (case best of NONE => candidate
                                 | SOME old => prefer (candidate,old)),count)
            else (best,count)
          end
      in
        Option.map #1
          (case suffix sources of SOME candidate => SOME candidate
           | NONE => #1 (List.foldl score (NONE,~1) ranked))
      end
    fun get base ss =
      case List.find
        (fn LHSViewTable data => Portable.pointer_eq (#simpset data,ss))
        (!tables) of
          SOME table => table
        | NONE =>
            let
              val table = update_lhs_view_table
                (previous (!tables) base (simpLib.rewrite_source_handles ss))
                base ss
              val kept = List.take (!tables,Int.min (2,length (!tables)))
            in tables := table::kept; table end
  in get end

fun marker_skip theorem =
  Option.isSome (clasetLib.marker_of theorem) orelse
  (case markerLib.dest_directive theorem of
       NONE => false
     | SOME (markerLib.DBounded (body,_)) =>
         marker_skip body
     | SOME _ => true)

(* A conditional rule whose right-hand side has variables only its
   conditions bind: [x IN A ==> F A = G x].  Isabelle keeps it as a
   rewrite ([rewrite_rule_extra_vars] counts the conditions' variables
   as bound, src/Pure/raw_simplifier.ML) beside its eq_True variant
   [x IN A ==> (F A = G x) = True] ([rrule_eq_True]), and its solver
   instantiates [x] while discharging the condition, by resolving it
   with an assumption.  HOL4's rule maker instead closes [x] in the
   condition and makes the equation, in both orientations, a rewrite to
   T, so the rule never rewrites [F A].  The reducer below serves both
   of Isabelle's rules in place of HOL4's, the equation in both
   orientations as HOL4 does: on an instance of a left-hand side it
   matches the conditions naming the remaining variables against the
   context, and discharges the instantiated conditions with the context
   theorem they are, or else with the simplifier's solver. *)
type witnessed_rule =
  {theorem : thm, conditions : term list, left : term,
   match : term -> (term, term) subst * (hol_type, hol_type) subst,
   witnessed : term list, open_types : hol_type list, regrowth : regrowth,
   fact : bool}

(* The statement's shape decides before any inference is spent: a
   right-hand side with a variable the left-hand side lacks. *)
fun may_be_witnessed theorem =
  let
    fun statement term =
      let val body = snd (boolSyntax.strip_forall term)
      in
        if boolSyntax.is_imp_only body then
          statement (snd (boolSyntax.dest_imp body))
        else body
      end
  in
    case Lib.total boolSyntax.dest_eq (statement (Thm.concl theorem)) of
        NONE => false
      | SOME (left, right) =>
          not (is_var left) andalso
          let val bound = Term.FVL [left] Term.empty_tmset
          in
            List.exists (fn v => not (HOLset.member (bound, v)))
              (Term.free_vars right)
          end
  end

(* How a term holds an [instance]. *)
fun regrowth_in instance =
  let
    fun both (Outright, _) = Outright
      | both (_, Outright) = Outright
      | both (Never, Never) = Never
      | both _ = Guarded
    fun guarded Outright = Guarded
      | guarded found = found
    fun within term =
      if instance term then Outright
      else if boolSyntax.is_conj term orelse boolSyntax.is_disj term orelse
              boolSyntax.is_imp_only term
      then guarded (parts term)
      else
        case Lib.total TypeBase.dest_case term of
            SOME (_, scrutinee, branches) =>
              List.foldl
                (fn ((_, branch), found) =>
                   both (guarded (within branch), found))
                (within scrutinee) branches
          | NONE => parts term
    and parts term =
      if is_comb term then both (within (rator term), within (rand term))
      else if is_abs term then within (#2 (dest_abs term))
      else Never
  in within end

(* The rewrite and its eq_True variant, or nothing.  If the conditions
   say nothing of the left-hand side, the rewrite holds for every
   instance of that side once the context names the rest, those that its
   own right-hand side makes among them: that is its [regrowth]. *)
fun witnessed_rules theorem : witnessed_rule list =
  if not (may_be_witnessed theorem) then [] else
  let
    fun canon theorem conditions =
      let val theorem = Drule.SPEC_ALL theorem
      in
        if boolSyntax.is_imp_only (Thm.concl theorem) then
          canon (Drule.UNDISCH theorem)
            (conditions @ [fst (boolSyntax.dest_imp (Thm.concl theorem))])
        else (theorem, conditions)
      end
    fun types_of terms =
      Lib.op_mk_set (Lib.curry (op =))
        (List.concat (map Term.type_vars_in_term terms))
    (* Only the original hypotheses fix names. The conditions that
       [canon] undischarges can still name schematic variables. *)
    val fixed_types = types_of (Thm.hyp theorem)
    val (stated, conditions) = canon theorem []
    val fresh_types =
      map (fn ty => ty |-> Type.gen_tyvar ())
        (Lib.set_diff (types_of (Thm.concl stated :: conditions)) fixed_types)
    val stated = Thm.INST_TYPE fresh_types stated
    val conditions = map (Term.inst fresh_types) conditions
    fun open_types left =
      Lib.set_diff (map #residue fresh_types) (Term.type_vars_in_term left)
    val fixed = Term.FVL (Thm.hyp theorem) Term.empty_tmset
    val match = Term.match_terml fixed_types fixed
    val variables =
      HOLset.listItems
        (HOLset.difference
           (Term.FVL (Thm.concl stated :: conditions) Term.empty_tmset,
            fixed))
    val fresh = map (fn v => v |-> Term.genvar (type_of v)) variables
    val renamed = Thm.INST fresh stated
    val conditions = map (Term.subst fresh) conditions
    val schematic = map #residue fresh
    fun open_in terms =
      let val bound = Term.FVL terms Term.empty_tmset
      in
        List.filter
          (fn v => not (HOLset.member (bound, v)) andalso
                   List.exists (fn v' => Term.aconv v v') schematic)
          (HOLset.listItems
             (Term.FVL (Thm.concl renamed :: conditions) Term.empty_tmset))
      end
  in
    case Lib.total boolSyntax.dest_eq (Thm.concl renamed) of
        NONE => []
      | SOME (left, right) =>
        let
          fun fact theorem =
            {theorem = theorem, conditions = conditions,
             left = Thm.concl theorem, match = match (Thm.concl theorem),
             witnessed = open_in [Thm.concl theorem],
             open_types = open_types (Thm.concl theorem),
             regrowth = Never, fact = true}
          val bound = Term.FVL [left] Term.empty_tmset
          val in_right =
            List.filter
              (fn v => not (HOLset.member (bound, v)) andalso
                       List.exists (fn v' => Term.aconv v v') schematic)
              (Term.free_vars right)
        in
          if null in_right orelse is_var left orelse
             List.exists
               (fn v => not (List.exists (free_in_any [v]) conditions))
               in_right
          then []
          else
            [{theorem = renamed, conditions = conditions, left = left,
              match = match left, witnessed = open_in [left],
              open_types = open_types left,
              regrowth =
                if HOLset.isEmpty
                     (HOLset.intersection
                        (HOLset.difference (bound, fixed),
                         Term.FVL conditions Term.empty_tmset))
                then regrowth_in (Lib.can (match left)) right
                else Never,
              fact = false},
             fact renamed, fact (Thm.SYM renamed)]
        end
  end
  handle HOL_ERR _ => []

(* The contexts of the procedures that rewrite with rules of their own, which
   are not among the simpset's rewrites, hold these rules, for
   [conjuncts_in_turn] to find: those of [ho_rewrite_reducer], and those of
   [witnessed_reducer] with the theorems [given] by the traversal. *)
exception bottom_up_context of thm list
exception witnessed_context of
  {rules : witnessed_rule list, given : thm list}

fun context_conjuncts theorems =
  List.concat (map
    (fn theorem =>
       if boolSyntax.is_conj (Thm.concl theorem) then
         theorem :: Drule.CONJUNCTS theorem
       else [theorem]) theorems)

(* A condition named in full is discharged as Isabelle's solver does
   it: by reflexivity, by a context theorem it is, or one it
   instantiates, or conjunct by conjunct. *)
fun reflexive condition =
  let
    val (left, right) = boolSyntax.dest_eq condition
    fun applied term =
      if Term.is_abs (fst (boolSyntax.strip_comb term)) then
        Drule.LIST_BETA_CONV term
      else Thm.REFL term
  in
    if Term.aconv left right then Thm.ALPHA left right
    else
      Thm.TRANS (applied left) (Thm.SYM (applied right))
      handle HOL_ERR _ => raise ERR "reflexive" "the sides differ"
  end

fun discharge_from scan context condition =
  if Term.aconv condition boolSyntax.T then SOME boolTheory.TRUTH
  else if Lib.can reflexive condition then SOME (reflexive condition)
  else
    case List.find (fn fact =>
           (scan (); Term.aconv (Thm.concl fact) condition)) context of
        SOME fact => SOME fact
      | NONE =>
          case Lib.total boolSyntax.dest_conj condition of
              SOME (left, right) =>
                (case (discharge_from scan context left,
                       discharge_from scan context right) of
                     (SOME left, SOME right) => SOME (Thm.CONJ left right)
                   | _ => NONE)
            | NONE =>
                Lib.get_first
                  (fn fact =>
                     (scan ();
                      if boolSyntax.is_forall (Thm.concl fact) then
                        Lib.total (Drule.PART_MATCH Lib.I fact) condition
                      else NONE))
                  context

(* Types supplied by a redex are fixed. A type left open by the rule
   must be named by the context or disappear in the resulting rewrite. *)
fun open_witness_types (rule : witnessed_rule) term =
  if null (#open_types rule) then []
  else Lib.set_diff (#open_types rule) (Term.type_vars_in_term term)

(* The conditions' conjuncts name the open variables one by one from the
   context, each named conjunct being discharged at once, so that a
   wrong name is dropped as soon as it shows.  A conjunct the context
   does not discharge, or no context theorem has the shape of, is
   simplified once, its variables still open, and the search goes on
   with what that leaves.  Where the context names nothing, a conjunct
   [x = t] names [x] as [t], and [g 0 = f 0] names [g] as [f], as
   Isabelle's solver does by reflexivity.
   The left-hand side rule fires only when one
   result survives: with several witnesses it cannot tell which the
   goal wants, and the eq_True variant, which matches the whole
   equation, chooses there.  Where the context names nothing for a
   variable that the equation does not have, the conditions may still
   hold for some value, as [?x. x IN {a; b}] does.  With the theorem
   come the variables in it that the conditions say nothing of.

   Without a prover this is a single pass for a proof: take the first
   name and do not enter the simplifier to find one. *)
fun witnessed_rewrite scan (rule : witnessed_rule) prover context term =
  let
    val (instantiation, types) = #match rule term
    val instantiate = Term.subst instantiation o Term.inst types
    val variables = map instantiate (#witnessed rule)
    val stated_conditions = map instantiate (#conditions rule)
    fun fixed variables conjunct =
      HOLset.difference (Term.FVL [conjunct] Term.empty_tmset,
                         HOLset.fromList Term.compare variables)
    fun specialise (subst, tysubst) = Thm.INST subst o Thm.INST_TYPE tysubst
    val open_types = open_witness_types rule term
    fun matching variables pattern =
      Term.match_terml
        (Lib.set_diff (Term.type_vars_in_term pattern) open_types)
        (fixed variables pattern) pattern
    (* A general context theorem may instantiate to any conjunct. *)
    val general = List.exists
      (fn th => (scan (); boolSyntax.is_forall (Thm.concl th))) context
    fun from_context conjunct =
      if not (free_in_any variables conjunct) then
        Option.isSome (discharge_from scan context conjunct)
      else
        let val fits = Lib.can (matching variables conjunct) o Thm.concl
        in List.exists (fn th => (scan (); fits th)) context end
    fun possible conjunct =
      general andalso free_in_any variables conjunct orelse
      from_context conjunct
    (* The names that make the two sides of an equation the same, as in
       [x = c] or [g 0 = f 0]; in [g 0 = c], [g] is constant. *)
    fun own_name variables conjunct =
      let
        val (left, right) = boolSyntax.dest_eq conjunct
        fun constant pattern term =
          let val (function, arguments) = boolSyntax.strip_comb pattern
          in
            if boolSyntax.tmem function variables then
              SOME ([function |->
                     boolSyntax.list_mk_abs
                       (map (Term.genvar o type_of) arguments, term)], [])
            else NONE
          end
        fun names pattern term =
          case List.filter (fn v => Term.free_in v pattern) variables of
              [] => NONE
            | named =>
              if free_in_any named term then NONE
              else
                SOME (matching variables pattern term)
                handle HOL_ERR _ => constant pattern term
      in
        case names left right of
            SOME instantiation => instantiation
          | NONE =>
            case names right left of
                SOME instantiation => instantiation
              | NONE => raise ERR "own_name" "the sides stay different"
      end
    fun has_own_name conjunct = Lib.can (own_name variables) conjunct
    (* [!m. m < n ==> (f m = g m)] holds for [f] as [g], which says
       nothing of [f]: the rewrite would only unfold it, and hide it from
       the equation around it. *)
    fun says_nothing (stated, condition) =
      let
        fun sides term =
          let val body = snd (boolSyntax.strip_forall term)
          in
            if boolSyntax.is_imp_only body then
              sides (snd (boolSyntax.dest_imp body))
            else boolSyntax.dest_eq body
          end
        fun one (stated, conjunct) =
          let
            val (left, right) = sides stated
            val (left', right') = sides conjunct
          in
            Term.aconv left' right' andalso
            not (is_var left) andalso not (is_var right)
          end
          handle HOL_ERR _ => false
      in
        ListPair.exists one
          (boolSyntax.strip_conj stated, boolSyntax.strip_conj condition)
      end
    exception Impossible
    fun simplified conjunct =
      case prover of
          NONE => NONE
        | SOME {simplify, stack, limit} =>
            SOME (asking
                    {limit = limit, stack = stack, context = context,
                     is_open = free_in_any variables conjunct}
                    conjunct (fn () => simplify stack conjunct))
            handle HOL_ERR _ => NONE
                 | Conv.UNCHANGED => NONE
    val conjuncts =
      map (fn conjunct =>
             (conjunct,
              Portable.HOLSusp.delay (fn () => simplified conjunct)))
        (List.concat (map boolSyntax.strip_conj stated_conditions))
    fun parts reduction =
      boolSyntax.strip_conj (boolSyntax.rhs (Thm.concl reduction))
    fun when_all usable reduction =
      if List.all usable (parts reduction) then reduction
      else raise Impossible
    fun reduce (conjunct, simplified) =
      if possible conjunct then Thm.REFL conjunct
      else
        case Portable.HOLSusp.force simplified of
            SOME reduction => when_all possible reduction
          | NONE => raise Impossible
    fun reduce_to_names (conjunct, simplified) =
      if from_context conjunct then Thm.REFL conjunct
      else
        when_all (fn part => possible part orelse has_own_name part)
          (Option.getOpt
             (Portable.HOLSusp.force simplified, Thm.REFL conjunct))
    val wanted = if #fact rule orelse not (isSome prover) then 1 else 2
    (* Naming one variable can specialise the types of the others.
       Keep the variables at their final types for [settled]. *)
    val found = ref ([] : (thm * term list) list)
    exception Enough
    fun record variables theorem =
      if List.exists
           (fn (other, _) => Term.aconv (Thm.concl other) (Thm.concl theorem))
           (!found)
      then ()
      else (found := (theorem, variables) :: !found;
            if length (!found) >= wanted then raise Enough else ())
    fun prove facts condition =
      case discharge_from scan facts condition of
          SOME proof => proof
        | NONE => raise ERR "witnessed_rewrite" "undischarged"
    fun finish theorem conditions reductions variables =
      if not (#fact rule) andalso
         ListPair.exists says_nothing (stated_conditions, conditions)
      then ()
      else
        let
          val proofs =
            map (fn reduction =>
                   Thm.EQ_MP (Thm.SYM reduction)
                     (prove context (boolSyntax.rhs (Thm.concl reduction))))
              reductions
        in
          record variables
            (List.foldl
               (fn (condition, theorem) =>
                  Drule.PROVE_HYP (prove (proofs @ context) condition)
                    theorem)
               theorem conditions)
        end
        handle HOL_ERR _ => ()
    fun search _ theorem conditions reductions variables [] =
          finish theorem conditions reductions variables
      | search own theorem conditions reductions variables
          (conjunct :: rest) =
          if not (free_in_any variables conjunct) then
            if Option.isSome (discharge_from scan context conjunct) then
              search own theorem conditions reductions variables rest
            else ()
          else
            let
              val pattern = matching variables conjunct
              fun named (subst, tysubst) =
                let
                  val step = Term.subst subst o Term.inst tysubst
                  val instance = specialise (subst, tysubst)
                in
                  search own (instance theorem) (map step conditions)
                    (map instance reductions)
                    (List.filter
                       (fn v => not (List.exists
                          (fn {redex, ...} => Term.aconv redex v) subst))
                       (map (Term.inst tysubst) variables))
                    (map step rest)
                end
                handle HOL_ERR _ => ()
              fun name assumption =
                (scan ();
                 case Lib.total pattern (Thm.concl assumption) of
                     NONE => ()
                   | SOME instantiation => named instantiation)
            in
              List.app name context;
              if own andalso null (!found) then
                case Lib.total (own_name variables) conjunct of
                    SOME instantiation => named instantiation
                  | NONE => ()
              else ()
            end
    fun attempt own reduce =
      let
        val reductions = map reduce conjuncts
        val conjuncts = List.concat (map parts reductions)
      in
        if own andalso not (List.exists has_own_name conjuncts) then ()
        else
          search own (specialise (instantiation, types) (#theorem rule))
            stated_conditions reductions variables conjuncts
      end
      handle Enough => ()
           | Impossible => ()
    val _ = attempt false reduce
    val _ = if null (!found) then attempt true reduce_to_names else ()
    (* [possible] keeps an open condition as it stands in the presence
       of any universal. Where that found no name, simplifying it may
       expose one: [x IN A] reads as [A x] beside [!z. P (f z)]. *)
    val _ =
      if isSome prover andalso general andalso null (!found) andalso
         not (#fact rule) andalso may_choose () then
        attempt false reduce_to_names
      else ()
    fun closed_holds (conjunct, simplified) =
      free_in_any variables conjunct orelse
      from_context conjunct orelse
      (case Portable.HOLSusp.force simplified of
           SOME reduction => List.all from_context (parts reduction)
         | NONE => false)
    (* The conditions hold for some value of the variables, by
       simplification or by one that the context names and
       simplification proves the rest at.  Those without a variable
       have to hold by themselves, which is known by now. *)
    fun for_some_value {simplify, stack, limit} =
      let
        val conditions = boolSyntax.list_mk_conj stated_conditions
        val statement = boolSyntax.list_mk_exists (variables, conditions)
        fun simplified term =
          simplify stack term
          handle Conv.UNCHANGED => Thm.REFL term
        fun prove_closed term =
          Lib.total (Drule.EQT_ELIM o simplified) term
        val _ =
          if List.all closed_holds conjuncts then ()
          else raise ERR "witnessed_rewrite" "a condition does not hold"
        val reduction =
          asking {limit = limit, stack = stack, context = context,
                  is_open = true}
            statement (fn () => simplified statement)
        val reduced = boolSyntax.rhs (Thm.concl reduction)
        val proof =
          if Term.aconv reduced boolSyntax.T then boolTheory.TRUTH
          else
            case contextual_witness (fn _ => ())
                   (SOME {provable = K true, prove = prove_closed}) context
                   reduced of
                SOME theorem => theorem
              | NONE => raise ERR "witnessed_rewrite" "no witness"
        fun choose [] =
              List.foldl (fn (proof, theorem) => Drule.PROVE_HYP proof theorem)
                (specialise (instantiation, types) (#theorem rule))
                (Drule.CONJ_LIST (length stated_conditions)
                   (Thm.ASSUME conditions))
          | choose (variable :: rest) =
              Thm.CHOOSE
                (variable,
                 Thm.ASSUME
                   (boolSyntax.list_mk_exists (variable :: rest, conditions)))
                (choose rest)
      in
        Drule.PROVE_HYP (Thm.EQ_MP (Thm.SYM reduction) proof)
          (choose variables)
      end
  in
    case (!found, prover) of
        ((theorem, remaining) :: others, _) =>
          if null others orelse may_choose () then
            (theorem, List.filter
               (fn v => free_in_any [v] (Thm.concl theorem)) remaining)
          else raise ERR "witnessed_rewrite" "several witnesses"
      | ([], SOME steps) =>
          if #fact rule andalso not (null variables) then
            (for_some_value steps, [])
          else raise ERR "witnessed_rewrite" "no witness"
      | ([], NONE) => raise ERR "witnessed_rewrite" "no witness"
  end

val no_witnessed_rule = ERR "witnessed_reducer" "no rule"

(* A rewrite that another rule undoes would be made again without end:
   with [!f. ONE_ONE f ==> [] = MAP f []] and [ONE_ONE f] in the context,
   [[]] becomes [MAP f []], which the simplifier turns back.  So the
   right-hand side is simplified at once, and the rewrite is made, with
   that result, only where the left-hand side is not in it.  Meanwhile
   the left-hand side is on trial, and is not rewritten again: that would
   only try all its rules once more.  The rule may leave a larger
   instance of that side, and would leave a larger one still of that:
   with [QUOTIENT R abs rep] in the context, [INL a] becomes
   [INL (abs (rep a))].  Such an instance counts as the left-hand side
   itself where the rule grows without end (see [grows_for_ever]).  The
   variables in [unnamed] may stand for anything, so the result must not
   have them. Erasing a variable need not erase its fresh type. *)
fun settled defer counters may_be_ended simplify (rule : witnessed_rule)
      (theorem, unnamed) =
  let
    val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
    val open_types = open_witness_types rule left
    fun untyped rhs =
      not (null open_types) andalso
      List.exists (fn ty => Lib.mem ty open_types) (Term.type_vars_in_term rhs)
    fun trial hold =
      let
        val result =
          Thm.TRANS theorem (trying left hold (fn () => simplify right))
          handle HOL_ERR _ => theorem
               | Conv.UNCHANGED => theorem
        val rhs = boolSyntax.rhs (Thm.concl result)
      in
        if Term.free_in left rhs orelse
           #regrowth rule <> Never andalso
           (case Lib.total (find_term (holds_arguments left)) rhs of
                NONE => false
              | SOME larger =>
                  grows_for_ever may_be_ended (#regrowth rule) (left, larger))
        then raise ERR "settled" "the rewrite is undone"
        else if free_in_any unnamed rhs then NONE
        else if untyped rhs then (defer result; NONE)
        else SOME result
      end
    fun unnamed_error () = raise ERR "settled" "a variable has no name"
  in
    case trial true of
        SOME result => result
      | NONE =>
          (* A counted rewrite may erase the remaining variable. Unlike
             an ordinary right-hand side this one cannot be passed back
             to the traversal to rewrite later. Commit the uses only if
             the entire rewrite succeeds, never inside another trial. *)
          if outside_trial () andalso List.exists (fn r => !r > 0) counters
          then
            let val uses = map (fn r => (r, !r)) counters
            in
              (case trial false of
                   SOME result => result
                 | NONE => unnamed_error ())
              handle e => (app (fn (r, n) => r := n) uses; raise e)
            end
          else unnamed_error ()
  end

(* A trial that fails would spend the uses of a cited rewrite with a bound
   (Once, Ntimes).  The simplifier counts a use once the conditions are
   proved, so beside a witnessed rule such a rewrite is conditional on
   [OffTrial], which holds outside trials or when [settled] saves the
   counts. What an ordinary trial leaves is simplified again after it,
   and may then use the rewrite. *)
local
  val definition = clasetMarkerTheory.OffTrial_def
  val off_trial = boolSyntax.lhs (Thm.concl definition)
  val guarded_statement =
    prove (``!p. p <=> (^off_trial ==> p)``, Rewrite.REWRITE_TAC [definition])
  fun guard term =
    if boolSyntax.is_forall term then Conv.BINDER_CONV guard term
    else if boolSyntax.is_conj term then Conv.BINOP_CONV guard term
    else if boolSyntax.is_imp_only term then Conv.RAND_CONV guard term
    else Thm.SPEC term guarded_statement
in
  val refuse_on_trial = Conv.CONV_RULE guard

  val off_trial_ss =
    simpLib.std_conv_ss
      {name = "off trial", pats = [off_trial],
       conv = fn _ =>
         if is_off_trial () then definition
         else raise ERR "off_trial" "a rewrite is on trial"}
end

(* What the rules make of a term, if anything, is kept for the contexts
   most recently asked about, by term and by the side conditions it is met
   under.  A left-hand side inside another is met again in the conditions
   of the outer one's rules and in their right-hand sides, and were it
   rewritten afresh each time, the work would be multiplied at every level
   of nesting. *)
fun remembered_rewrites () =
  let
    val tables =
      memoUtil.answer_tables 8
        (fn (ss, predicates, context) =>
           fn (ss', predicates', context') =>
             Portable.pointer_eq (ss, ss') andalso
             Lib.list_eq Term.aconv predicates predicates' andalso
             memoUtil.same_statements context context')
    fun usable _ NONE = true
      | usable context (SOME theorem) =
          memoUtil.within_hypotheses context theorem
  in
    fn context => fn stack => fn term => fn find =>
      case goal_simpset () of
          NONE => with_own_log find
        | SOME ss =>
            let
              val table = tables (ss, goal_predicates (), context)
              fun recorded () =
                Option.getOpt (Termtab.lookup (!table) term, [])
              fun same_stack (conditions, _) =
                Lib.list_eq Term.aconv stack conditions
              fun keep answer =
                table :=
                  Termtab.update (term, (stack, answer) :: recorded ())
                    (!table)
            in
              answered
                {usable = usable context, reuse = Lib.I, keep = keep}
                (map #2 (List.filter same_stack (recorded ()))) find
            end
  end

(* The term that a rewrite rewrites, and under what conditions. *)
fun rewrite_subject statement =
  let
    val (conditions, body) =
      boolSyntax.strip_imp_only (#2 (boolSyntax.strip_forall statement))
    val left =
      case Lib.total boolSyntax.dest_eq body of
          SOME (left, _) => left
        | NONE => Option.getOpt (Lib.total boolSyntax.dest_neg body, body)
  in
    (left, conditions)
  end

val rewritten_term = #1 o rewrite_subject

type rewritten_terms = (term * term HOLset.set * term list) clasetNet.net

fun add_rewritten theorem ((term, conditions), terms : rewritten_terms) =
  let
    val schematic =
      HOLset.difference
        (Term.FVL [term] Term.empty_tmset,
         Term.FVL (Thm.hyp theorem) Term.empty_tmset)
  in
    clasetNet.insert
      ({pat = term, patvars = schematic}, (term, schematic, conditions)) terms
  end

val rewritten_terms_of_sources =
  memoized_source_fold
    (fn (theorem, terms) =>
       List.foldl (add_rewritten theorem) terms
         (map rewrite_subject
            (boolSyntax.strip_conj
               (#2 (boolSyntax.strip_forall (Thm.concl theorem))))))
    clasetNet.empty

(* A context's equation may be used from right to left. *)
fun add_context_theorem (theorem, terms) =
  let
    val left = rewrite_subject (Thm.concl theorem)
    val statement =
      #2 (boolSyntax.strip_imp_only
            (#2 (boolSyntax.strip_forall (Thm.concl theorem))))
  in
    List.foldl (add_rewritten theorem) terms
      (left ::
       (case Lib.total boolSyntax.rhs statement of
            SOME right => [(right, [])]
          | NONE => []))
  end

(* The redexes at which a bounded rule may still have work to do. *)
fun bounded_redex theorems =
  let
    fun left_sides statement =
      if boolSyntax.is_forall statement then
        left_sides (#2 (boolSyntax.strip_forall statement))
      else if boolSyntax.is_imp_only statement then
        left_sides (rand statement)
      else if boolSyntax.is_conj statement then
        List.concat (map left_sides (boolSyntax.strip_conj statement))
      else if boolSyntax.is_eq statement then [boolSyntax.lhs statement]
      else if boolSyntax.is_neg statement then [rand statement]
      else [statement]
    val patterns =
      List.concat
        (map (left_sides o concl o #1 o BoundedRewrites.dest_tagged_rewrite)
           theorems)
  in
    fn tm => List.exists (fn p => can (Term.match_term p) tm) patterns
  end

(* The simplifier makes one condition of all the premises of a rule, their
   conjunction, and simplifies the whole of it before it finds that one of
   them does not hold.  Isabelle's solver answers the premises in turn, and
   the first that fails ends the attempt.  It matters where the left-hand
   side of a rule is a variable's application, as that of an induction
   theorem is:
     P {} /\ (!s. FINITE s /\ P s ==> !e. e NOTIN s ==> P (e INSERT s)) /\
     FINITE s ==> P s
   rewrites every statement about a set, those in its own induction step
   among them.  Each of these has the condition simplified again, with
   another step in it, although [P {}] is false for most [P], so the work
   is multiplied at every level down to the simplifier's conditional depth.

   So the conjuncts of a condition are simplified in turn, the smallest
   first, and the first that cannot hold ends it.  The simplifier reads the
   conjuncts before their conjunction, so there too it meets the conjunction
   of what they simplify to.  Each part of that stays a conjunct until a
   step at a conjunction takes it away, and the condition holds only if a
   step takes every part but those that hold.  So a conjunct ends the attempt
   if one of its parts can be taken by nothing, and has the condition
   simplified whole otherwise.  What may take a part is

   - a rewrite whose left-hand side is a conjunction with an operand that
     matches the part and that the right-hand side does not keep, or whose
     left-hand side matches a conjunction without being one.  It may be the
     simpset's, the context's, which holds the call's facts too, or a
     procedure's own;
   - a conversion for such terms;
   - a congruence for conjunctions, which gives a conjunct the others for
     its context, a solver that is not the arithmetic one, and a procedure
     or a conversion that does not tell what terms it is for.  Where the
     simpset has one, no condition is taken apart.

   The arithmetic solver refuses a conjunction, or proves it from a context
   that is contradictory whatever it states.  So it can still prove one
   arithmetic conjunct if all the others hold, and that one is left to it.
   A condition with a witness to name is left to [subgoaler], as conjuncts
   may name it for each other. *)
local
  (* [operands] matches the parts of a conjunction that a step may take. *)
  type conjunctions =
    {taken_whole : bool, operands : unit Ho_Net.net Susp.susp}

  (* The types of a conjunction and of the operator applied to less. *)
  val conjunction_types =
    [Type.bool, Type.bool --> Type.bool, type_of boolSyntax.conjunction]

  (* Whether [left], which is not a conjunction, may match one or a part of
     its application, the variables of [given] being fixed.  A variable
     applied to fixed terms matches any term; otherwise its last arguments
     match the operands. *)
  fun may_be_conjunction given left =
    let
      val (operator, arguments) = boolSyntax.strip_comb left
      fun is_given v = List.exists (free_in_any [v]) given
      fun may_have term ty = Lib.can (Type.match_type (type_of term)) ty
      fun applied count arguments =
        List.all is_given (Term.free_varsl arguments) orelse
        count > 0 andalso
        let val (others, last) = Lib.front_last arguments
        in
          may_have last Type.bool andalso applied (count - 1) others
        end
    in
      if is_var operator then
        not (is_given operator) andalso
        List.exists (may_have left) conjunction_types andalso
        applied 2 arguments
      else
        Term.same_const operator boolSyntax.conjunction andalso
        length arguments < 2
    end

  (* The simplifier's filters make rules of a rule with a membership or a
     builder in it read, and with a numeral for a successor (see
     [predicate_membership_ss] and [numeral_successor_ss]).  So a variable
     stands for each of these inside an operand; an operand that is a
     membership itself is looked for in both readings, see [readings]. *)
  fun any_reading operand =
    let
      fun within term =
        if pred_setSyntax.is_in term orelse numSyntax.is_suc term orelse
           Option.isSome (dest_builder term)
        then Term.genvar (type_of term)
        else if is_comb term then
          mk_comb (within (rator term), within (rand term))
        else if is_abs term then
          let val (v, body) = dest_abs term in mk_abs (v, within body) end
        else term
      val (operator, arguments) = boolSyntax.strip_comb operand
    in
      Term.list_mk_comb (operator, map within arguments)
    end

  fun readings part =
    if is_comb part andalso is_var (rator part) then
      [part, pred_setSyntax.mk_in (rand part, rator part)]
    else [part]

  (* The parts that the rewrite of [left] to [right] may take.  A conjunction
     that it makes F does not hold. *)
  fun add_rewrite given ((left, right), operands) =
    let
      fun add (operand, operands) =
        Ho_Net.enter (Term.free_varsl given, any_reading operand, ()) operands
      fun is_kept operand =
        List.exists (Term.aconv operand) (boolSyntax.strip_conj right)
    in
      if Term.aconv right boolSyntax.F then operands
      else if boolSyntax.is_conj left then
        List.foldl add operands
          (List.filter (not o is_kept) (boolSyntax.strip_conj left))
      else if may_be_conjunction given left then
        add (Term.genvar Type.bool, operands)
      else operands
    end

  (* The equations that a theorem states, one with T for a statement that is
     none.  Their variables are not those of the theorem's hypotheses. *)
  fun equations (statement, found) =
    if boolSyntax.is_forall statement then
      let
        val (variables, body) = boolSyntax.strip_forall statement
        fun fresh v = v |-> Term.genvar (type_of v)
      in
        equations (Term.subst (map fresh variables) body, found)
      end
    else if boolSyntax.is_imp_only statement then
      equations (rand statement, found)
    else if boolSyntax.is_conj statement then
      List.foldl equations found (boolSyntax.strip_conj statement)
    else if markerSyntax.is_abbrev statement then
      equations (rand statement, found)
    else
      case Lib.total boolSyntax.dest_eq statement of
          SOME sides => sides :: found
        | NONE => (statement, boolSyntax.T) :: found

  (* The equation of an assumption may be used from right to left, see
     [assumption_orientation_ss], but not to rewrite every term. *)
  fun add_theorem (theorem, operands) =
    let
      val stated = equations (Thm.concl theorem, [])
      val sides =
        if null (Thm.hyp theorem) then stated
        else
          stated @
          List.filter (not o is_var o #1)
            (map (fn (left, right) => (right, left)) stated)
    in
      List.foldl (add_rewrite (Thm.hyp theorem)) operands sides
    end

  val operands_of_sources = memoized_source_fold add_theorem Ho_Net.empty

  type conversion = {thypart : string option, cd : simpLib.convdata}
  fun has_pattern ({cd = {key, ...}, ...} : conversion) = Option.isSome key
  fun add_conversion ({cd = {key, ...}, ...} : conversion, operands) =
    case key of
        SOME (fixed, pattern) =>
          add_rewrite fixed ((pattern, boolSyntax.T), operands)
      | NONE => operands

  (* A procedure's own rules are in its context.  Those named here decide
     literals, or rewrite a term that is no conjunction. *)
  fun is_known fragment reducer =
    let val {name, initial, ...} = Traverse.dest_reducer reducer
    in
      case initial of
          bottom_up_context _ => true
        | witnessed_context _ => true
        | bounded_membership_context => true
        | _ =>
            Lib.mem (fragment,name)
              [(SOME linarithLib.linarith_fragment_name,SOME "LINARITH_DP"),
               (SOME "ORDER",SOME "ORDER_DP"),
               (SOME read_statements_name,SOME "read statements"),
               (SOME "patternMatchesSimp",SOME "PMATCH_SIMP_REDUCER")]
    end
  fun add_reducer (reducer, operands) =
    case #initial (Traverse.dest_reducer reducer) of
        bottom_up_context rewrites =>
          List.foldl add_theorem operands rewrites
      | witnessed_context {rules, ...} =>
          List.foldl (add_rewrite []) operands
            (map (fn rule => (#left rule, boolSyntax.T)) rules)
      | _ => operands

  fun is_conjunction_cong congruence =
    let
      val (_, relation) =
        boolSyntax.strip_imp_only
          (#2 (boolSyntax.strip_forall (Thm.concl congruence)))
      val left = rand (rator relation)
    in
      boolSyntax.is_conj left orelse
      may_be_conjunction (Thm.hyp congruence) left
    end
    handle HOL_ERR _ => true

  (* [rewrite_sources] includes the compiled views too. A filter may
     make further rewrites of a context theorem when it becomes an
     assumption. Leave unknown filters the whole condition. *)
  val simpset_conjunctions : simpLib.simpset -> conjunctions =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (fn ss =>
           let
             val {history,limit,...} = simpLib.dest_simpset ss
             val parts = simpLib.ssfrags_of ss
             val fragments = List.mapPartial known_filter parts
             val {solvers, ...} = simpLib.traverseconfig_for_ss ss
             val congruences =
               List.concat
                 (map (fn {congs, threaded_congs, ...} =>
                         congs @ threaded_congs) fragments)
             fun is_linarith ({name, ...} : Traverse.ssolver) =
               name = linarithLib.linarith_solver_name
           in
             {taken_whole =
                not (visible_maker history) orelse Option.isSome limit orelse
                length fragments <> length parts orelse
                not (List.all is_linarith solvers) orelse
                List.exists is_conjunction_cong congruences orelse
                List.exists
                  (fn {name, convs, dprocs, ...} =>
                     not (List.all has_pattern convs andalso
                          List.all (is_known name) dprocs)) fragments,
              operands =
                Susp.delay (fn () =>
                  List.foldl
                    (fn ({convs, dprocs, ...}, operands) =>
                       List.foldl add_reducer
                         (List.foldl add_conversion operands convs) dprocs)
                    (operands_of_sources
                       (#1 (simpLib.rewrite_sources ss []))) fragments)}
           end))

  (* What the arithmetic solver may prove. *)
  fun is_arithmetic term =
    linarithLib.arithmetic_alternatives term orelse
    linarithDecomp.is_relevant term orelse
    (case Lib.total boolSyntax.dest_neg term of
         SOME body => linarithDecomp.is_relevant body
       | NONE => false)

  fun smallest_first conjuncts =
    let
      fun sized (place, conjunct) =
        ((Term.term_size conjunct, place), conjunct)
      val compare = Lib.pair_compare (Int.compare, Int.compare)
    in
      map #2
        (Listsort.sort (fn ((this, _), (that, _)) => compare (this, that))
           (map sized (Lib.enumerate 0 conjuncts)))
    end

  val true_first = prove (``!t. T /\ t <=> t``, Rewrite.REWRITE_TAC [])
  val true_second = prove (``!t. t /\ T <=> t``, Rewrite.REWRITE_TAC [])
  val twice = prove (``!t. t /\ t <=> t``, Rewrite.REWRITE_TAC [])

  val simplified_to = boolSyntax.rhs o Thm.concl
  fun holds reduction = Term.aconv (simplified_to reduction) boolSyntax.T

  (* The equation for a conjunction, from those for its conjuncts, of which
     at most one is not simplified to T. *)
  fun conjoined reductions term =
    case Lib.total boolSyntax.dest_conj term of
        NONE =>
          #2 (valOf
                (List.find (fn (conjunct, _) => Term.aconv conjunct term)
                   reductions))
      | SOME (left, right) =>
          let
            val first = conjoined reductions left
            val second = conjoined reductions right
            val law =
              if holds first then Thm.SPEC (simplified_to second) true_first
              else
                Thm.SPEC (simplified_to first)
                  (if holds second then true_second else twice)
          in
            Thm.TRANS
              (Thm.MK_COMB
                 (Thm.AP_TERM boolSyntax.conjunction first, second)) law
          end

  (* A condition like [R (f (f p))] on a rule for [f p] can send the
     traversal back to the same rule with a larger argument every time.
     But where nothing rewrites [R] or [R _], no amount of rewriting
     its argument can turn it into T. Keep the condition as it is for
     the solvers. This test is for rigid predicates on functions, not
     for arithmetic literals or conditions with witnesses. *)
  fun add_head (term, (unknown, heads)) =
    let val (operator, _) = strip_comb term in
      if is_const operator then
        (unknown, HOLset.add (heads, #Name (Term.dest_thy_constid operator)))
      else
        let val ty = type_of term in
          (unknown orelse is_var operator andalso
             (is_vartype ty orelse ty = Type.bool orelse can Type.dom_rng ty),
           heads)
        end
    end
  fun add_left (th, seen) = add_head (rewritten_term (concl th), seen)
  val heads_of_sources =
    memoized_source_fold add_left (false, HOLset.empty KernelSig.id_compare)
  fun add_fragment (fragment, seen) =
    let
      val {convs,dprocs,congs,threaded_congs,...} =
        simpLib.dest_ssfrag fragment
      fun scan ({cd={key,...},...} : conversion, seen as (_, heads)) =
        case key of
            NONE => (true, heads)
          | SOME (_, pat) => add_head (pat, seen)
      fun procedure (reducer, seen) =
        case #initial (Traverse.dest_reducer reducer) of
            bottom_up_context rules => List.foldl add_left seen rules
          | witnessed_context {rules,...} =>
              List.foldl (fn (r,hs) => add_head (#left r,hs)) seen rules
          | _ => seen
      val start = List.foldl procedure seen dprocs
      val with_congs = List.foldl add_left start (congs @ threaded_congs)
    in
      if Portable.pointer_eq (fragment, boolSimps.ETA_ss) then with_congs
      else List.foldl scan with_congs convs
    end
  val accepts =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (fn ss =>
           let
             val seen = heads_of_sources (#1 (simpLib.rewrite_sources ss []))
             val (any,heads) =
               List.foldl add_fragment seen (simpLib.ssfrags_of ss)
           in
             fn head => any orelse
               HOLset.member (heads, #Name (Term.dest_thy_constid head))
           end))
  fun may_address head th =
    let
      fun at tm =
        let
          val part = Option.getOpt (Lib.total boolSyntax.dest_neg tm, tm)
          val h = #1 (strip_comb part)
        in
          same_const h head orelse
          is_var h andalso not (HOLset.member (Thm.hyp_frees th,h))
        end
    in
      List.exists (fn (l,r) => at l orelse at r) (equations (concl th,[]))
    end

  (* Inspect the base before adding the invocation's own order and
     arithmetic procedures. A user solver may need the reduced argument.
     A cleared simpset can retain a rewrite maker with no fragment. *)
  val transparent =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (fn stripped =>
           let
             val {solvers,...} = simpLib.traverseconfig_for_ss stripped
             val {history,...} = simpLib.dest_simpset stripped
             fun known (simpLib.WEAKENER _) = false
               | known (simpLib.FRAGMENT {fragment,...}) =
                   let
                     fun familiar red =
                       case #initial (Traverse.dest_reducer red) of
                           bottom_up_context _ => true
                         | bounded_membership_context => true
                         | _ => Portable.pointer_eq
                                  (fragment,patternMatchesLib.PMATCH_SIMP_ss)
                     val {relsimps,dprocs,...} = simpLib.dest_ssfrag fragment
                   in
                     (null relsimps orelse
                      Portable.pointer_eq (fragment,numSimps.MOD_ss)) andalso
                     List.all familiar dprocs
                   end
               | known _ = true
           in
             null solvers andalso unbounded_rewrites stripped andalso
             visible_maker history andalso List.all known history
           end))

  (* A condition on the same predicate as the guarded rule can only
     pass the question on. In the absence of a base case, simplifying
     its argument, even to an entirely different term, cannot give a
     finite proof. Follow renamings; any other rule or procedure that
     might rewrite the head or its application counts as an exit. *)
  fun predicate t =
    is_comb t andalso is_const (rator t) andalso type_of t = Type.bool
    andalso can Type.dom_rng (type_of (rand t))
  fun passes_on th =
    let
      val (ps,body) = boolSyntax.strip_imp_only
                        (snd (boolSyntax.strip_forall (concl th)))
      val (l,r) = if boolSyntax.is_eq body then boolSyntax.dest_eq body
                  else (body,boolSyntax.T)
      fun recursive p = predicate p andalso aconv (rator l) (rator p)
                        andalso aconv r boolSyntax.T
    in
      if not (predicate l) then NONE
      else if null ps andalso predicate r andalso is_var (rand l) andalso
              aconv (rand l) (rand r) then SOME (rator l, rator r)
      else if (case ps of [p] => recursive p
                 | [g,p] => is_read_at g andalso recursive p
                 | _ => false) then SOME (rator l, rator l)
      else NONE
    end
  fun head_id h = #Name (Term.dest_thy_constid h)
  fun link (a,b) edges =
    if same_const a b then edges
    else
      let val key = head_id a
      in
        Binarymap.insert (edges,key,
          b :: getOpt (Binarymap.peek (edges,key),[]))
      end
  val no_heads = HOLset.empty KernelSig.id_compare
  val exits_of = memoized_source_fold
    (fn (th,(edges,other)) =>
       case passes_on th of
           NONE => (edges,add_left (th,other))
         | SOME e => (link e edges,other))
    (Binarymap.mkDict KernelSig.id_compare,(false,no_heads))
  val exits =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (fn ss => exits_of (#1 (simpLib.rewrite_sources ss []))))

  fun no_base stripped ss context (root,nested) head =
    let
      val (rules,(unknown,other)) = exits ss
      (* A context equation can be oriented in either direction. A
         complex fact can give rise to further rules; do not guess. *)
      fun closed edges =
        let
          fun walk seen [] = HOLset.member (seen,head_id root)
            | walk seen (h::rest) =
                let val key = head_id h in
                  if HOLset.member (seen,key) then walk seen rest
                  else not (HOLset.member (Susp.force nested,key)) andalso
                       not (HOLset.member (other,key)) andalso
                       not (accepts stripped h) andalso
                       not (same_const h boolSyntax.existential) andalso
                       not (same_const h boolSyntax.universal) andalso
                       walk (HOLset.add (seen,key))
                         (getOpt (Binarymap.peek (edges,key),[]) @ rest)
                end
        in walk no_heads [head] end
      fun inspect [] edges = closed edges
        | inspect (th::ths) edges =
            if is_const (concl th) andalso not (aconv (concl th) boolSyntax.F)
            then inspect ths edges
            else case passes_on th of
                     SOME (a,b) => inspect ths (link (a,b) (link (b,a) edges))
                   | NONE => false
    in not unknown andalso inspect context rules end
in
  val transparent_base = transparent
  val recursive_predicate = passes_on
  val predicate_atom = predicate
  fun private_predicate ss h = transparent ss andalso not (accepts ss h)
  (* A reading inside the argument of a question can have the same
     head and condition stack. Do not shorten such a nested reading.
     Check the original citations too: a fact temporarily absent from
     the context can supply a base in a later reading. *)
  fun predicate_root (t,theorems) =
    if not (predicate t) orelse
       not (List.all (fn th => isSome (passes_on
              (getOpt (clasetLib.destSimp th,th)))) theorems) then NONE
    else
      let
        fun nested () =
          let
            val found = ref no_heads
            fun note _ c =
              if is_const c then found := HOLset.add (!found,head_id c)
              else ()
            val _ = raw_fold
              {atom=note, bv=K (K ()), comb=K (K I), abs=K (K I)} 0 (rand t)
          in !found end
      in SOME (rator t,Susp.delay nested) end

  fun rigid_conditions root blocked pure stripped
        (subgoaler : Traverse.subgoaler) : Traverse.subgoaler =
    let
      val supported = Susp.delay (fn () => transparent stripped)
      fun inspect ss (prover : Traverse.simp_prover_ctxt) term =
        let
          val ths = #context_thms prover
          val reading = pure orelse List.exists is_read_at (#stack prover)
          fun assumed th =
            aconv (concl th) term andalso List.exists (aconv term) (hyp th)
          val fact = List.find assumed ths
          fun recursive (SOME h) [guard,condition] =
                is_read_at guard andalso aconv condition term andalso
                (case Lib.total pairSyntax.dest_pair (rand guard) of
                     SOME (left,_) => predicate left andalso
                                      aconv (rator left) (rator term)
                   | NONE => false) andalso
                Susp.force supported andalso
                no_base stripped ss ths h (rator term)
            | recursive _ _ = false
        in
          if recursive root (#stack prover) then Thm.REFL term
          else if not (reading orelse Option.isSome fact) orelse
             not (Susp.force supported) orelse accepts ss (rator term) orelse
             blocked term then
            subgoaler prover term
          else
            case fact of
                SOME th => Drule.EQT_INTRO th
              | NONE =>
                  if List.exists (may_address (rator term)) ths then
                    subgoaler prover term
                  else Thm.REFL term
        end
    in
      fn prover => fn term =>
        if is_comb term andalso is_const (rator term) andalso
           can Type.dom_rng (type_of (rand term)) andalso
           not (same_const (rator term) boolSyntax.existential orelse
                is_walked term orelse is_arithmetic term) then
          case (if pure then SOME stripped else goal_simpset ()) of
              NONE => subgoaler prover term
            | SOME ss => inspect ss prover term
        else subgoaler prover term
    end

fun conjuncts_in_turn (subgoaler : Traverse.subgoaler) : Traverse.subgoaler =
  let
    val context_operands =
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (List.foldl add_theorem Ho_Net.empty)
    fun in_turn operands (prover : Traverse.simp_prover_ctxt) term =
      let
        fun may_be_taken part =
          let
            fun matches operands =
              List.exists
                (fn reading => not (null (Ho_Net.lookup reading operands)))
                (readings part)
          in
            matches (Susp.force operands) orelse
            matches (context_operands (#context_thms prover))
          end
        (* [left] is whether a conjunct is left to the arithmetic solver. *)
        fun simplify _ reductions [] = conjoined reductions term
          | simplify left reductions (conjunct :: others) =
              let
                val reduction = subgoaler prover conjunct
                val reduced = simplified_to reduction
                fun go_on left =
                  simplify left ((conjunct, reduction) :: reductions) others
              in
                if holds reduction then go_on left
                else if has_witness_quantifier reduced orelse
                        List.all may_be_taken (boolSyntax.strip_conj reduced)
                then subgoaler prover term
                else if is_arithmetic reduced then
                  if left then subgoaler prover term else go_on true
                else Thm.REFL term
              end
      in
        simplify false []
          (smallest_first
             (Lib.op_mk_set Term.aconv (boolSyntax.strip_conj term)))
      end
  in
    fn prover => fn term =>
      if not (boolSyntax.is_conj term) orelse has_witness_quantifier term then
        subgoaler prover term
      else
        (* The simpset is known while a goal is simplified. *)
        case Option.map simpset_conjunctions (goal_simpset ()) of
            SOME {taken_whole = false, operands} =>
              in_turn operands prover term
          | _ => subgoaler prover term
  end
end

(* The steps by which a [rule] may have led from [side] to [term], a
   larger instance of its left-hand side, each as the two terms it goes
   between and the variables that stand for anything in them: what [term]
   has beyond [side], since arguments are simplified on the way, and what
   the rule itself states. *)
fun growing_steps (rule : witnessed_rule) (side, term) =
  let
    val (operator, arguments) = boolSyntax.strip_comb side
    val variables = map (Term.genvar o type_of) arguments
    fun grown (larger, (argument, v)) = Term.subst [argument |-> v] larger
    val added =
      {variables = variables,
       from = Term.list_mk_comb (operator, variables),
       to =
         Term.list_mk_comb
           (operator,
            ListPair.map grown
              (#2 (boolSyntax.strip_comb term),
               ListPair.zip (arguments, variables)))}
    val (left, right) = boolSyntax.dest_eq (Thm.concl (#theorem rule))
    fun stated instance =
      let
        val (names, types) = Term.match_term instance term
        val left = Term.inst types left
        val variables = Term.free_vars left
        val witnesses =
          List.filter
            (fn {redex, ...} => not (boolSyntax.tmem redex variables)) names
      in
        {variables = variables, from = left,
         to = Term.subst witnesses (Term.inst types instance)}
      end
  in
    added ::
    List.mapPartial (Lib.total stated)
      (find_terms (Lib.can (Term.match_term left)) right)
  end

(* Whether another rewrite may end the growth of a [rule] that has led from
   [side] to [term].  Such a rewrite applies to what a step leaves for some
   terms in the place of its variables, but not for all: a rewrite that
   always applies has not ended the growth so far.  Unification finds the
   terms from which one more step comes to where it applies, from them
   the terms from which two do, and so on, until [term] is one or there
   are none left.  A step takes from a pattern what it adds to a term, so
   this ends where a pattern comes back, or only grows by variables that it
   has twice. *)
fun may_be_ended (terms : rewritten_terms) budget facts rule side term =
  let
    val in_term = Term.FVL [term] Term.empty_tmset
    fun unknown v = Term.is_genvar v andalso not (HOLset.member (in_term, v))
    val fixed = List.filter (not o unknown) o free_varsl
    fun is_instance pattern instance =
      Lib.can
        (Term.match_terml (Term.type_vars_in_term pattern)
           (HOLset.fromList Term.compare (fixed [pattern])) pattern)
        instance
    fun unify left right =
      Lib.total
        (Unify.simp_unify_terms (fixed [left, right]) left) right
    fun fresh variables =
      Term.subst (map (fn v => v |-> Term.genvar (type_of v)) variables)
    fun ended_by {variables, from, to} =
      let
        (* The terms that a step leads from to instances of [pattern], as
           [part] of its result. *)
        fun led_from part pattern =
          let val renamed = fresh variables
          in
            Option.map (fn env => Term.subst env (renamed from))
              (unify (renamed part) pattern)
          end
        fun reached earlier pattern =
          is_instance pattern term orelse
          not (List.exists (fn other => is_instance other pattern) earlier)
          andalso
          case led_from to pattern of
              NONE => false
            | SOME previous =>
                (Term.term_size previous < Term.term_size pattern orelse
                 Term.term_size previous <= Term.term_size term) andalso
                reached (pattern :: earlier) previous
        (* A guard may single out an endpoint even though the subject
           matches every step. Require it to fix the entire subject.
           Work backwards from that exact instance, taking off at least
           one constructor per step. A fixed side argument alone must
           not license a chain that can keep growing without bound. *)
        fun endpoint budget guard names pattern =
          let
            fun scan () = searchBudget.charge budget searchBudget.Candidate
            val _ = scan ()
            val pinned = Term.FVL [guard] Term.empty_tmset
            val free = HOLset.fromList Term.compare names
            val args = HOLset.fromList Term.compare variables
            val match = Term.match_terml (type_vars_in_term guard)
                          (HOLset.difference (pinned, free)) guard
            val rigid = HOLset.difference (Term.FVL [to] Term.empty_tmset,
                                           args)
            val back = Term.match_terml (type_vars_in_term to) rigid to
            fun nearer t =
              let
                val _ = scan ()
                val (env,_) = back t
                val previous = Term.subst env from
              in
                Term.term_size previous < Term.term_size t andalso
                (aconv previous term orelse nearer previous)
              end
            fun at th =
              (scan (); nearer (Term.subst (#1 (match (concl th))) pattern))
              handle HOL_ERR _ => false
          in
            HOLset.isSubset (free,pinned) andalso
            HOLset.isSubset (args,Term.FVL [to] Term.empty_tmset) andalso
            List.exists at facts
          end
        fun ends part (rewritten, schematic, conditions) =
          let
            fun head term = #1 (boolSyntax.strip_comb term)
            val instantiate =
              Term.inst
                (Type.match_type (type_of (head rewritten))
                   (type_of (head part)))
            val names = map instantiate (HOLset.listItems schematic)
            val rename = fresh names
            val pattern = rename (instantiate rewritten)
          in
            if is_instance pattern part then
              case (budget,conditions) of
                  (SOME b,[guard]) =>
                    Portable.pointer_eq (part,to) andalso
                    endpoint b (rename (instantiate guard))
                      (map rename names) pattern
                | _ => false
            else case led_from part pattern of
                NONE => false
              | SOME previous => reached [] previous
          end
          handle HOL_ERR _ => false
        val schematic = HOLset.fromList Term.compare variables
        fun in_part part =
          not (is_var part) andalso free_in_any variables part andalso
          (List.exists (ends part)
             (clasetNet.unify {q = part, qvars = schematic} terms) orelse
           (if is_comb part then
              in_part (rator part) orelse in_part (rand part)
            else in_part (#2 (dest_abs part))))
      in
        in_part to
      end
  in
    List.exists ended_by (growing_steps rule (side, term))
  end

(* Keep the original and viewed identity answers for a private
   commutation. Otherwise the binding can keep a closed equation which lost its
   witness, but not its type. Observe the immediate parent without
   rewriting either term: an ancestor may need the original operand. *)
datatype pending_rewrite =
    Disabled | Watching
  | Spelling of (bool * goal * goal list * Feedback.hol_error option) list
  | Operand of simpLib.simpset * term * thm
  | Parent of simpLib.simpset * term * thm

(* The context is split into conjuncts only where a rule applies. *)
fun witnessed_reducer budget pending counters ss
      (rules : witnessed_rule list) =
  let
    val rewritten =
      Susp.delay (fn () =>
        List.foldl (fn (rule, terms) =>
                      add_rewritten (#theorem rule) ((#left rule, []), terms))
          (rewritten_terms_of_sources (#1 (simpLib.rewrite_sources ss [])))
          rules)
    val net =
      List.foldl
        (fn (rule, net) =>
           Ho_Net.enter ([], #left rule, rule) net)
        Ho_Net.empty rules
    val remembered = remembered_rewrites ()
    (* Piggyback on the next paid visit. Do not search for an operand,
       or even compare terms structurally, during ordinary search. *)
    fun observe stack term =
      case !pending of
          Operand (ss,left,th) =>
            (case goal_simpset () of
                 SOME working =>
                   pending :=
                     (if Portable.pointer_eq (working,ss) andalso null stack
                         andalso observing_parent () andalso is_comb term
                         andalso Portable.pointer_eq (left,rand term)
                      then Parent (ss,term,th) else Watching)
               | NONE => pending := Watching)
        | _ => ()
  in
    Traverse.CONTEXT_REDUCER
      {name = SOME "witnessed rewrites",
       initial = witnessed_context {rules = rules, given = []},
       addcontext = fn (witnessed_context {rules, given}, added) =>
                         witnessed_context
                           {rules = rules, given = given @ added}
                     | (context, _) => context,
       apply = fn {conv, context, stack, cond_depth, ...} => fn term =>
         case (observe stack term; Ho_Net.lookup term net) of
             [] => raise no_witnessed_rule
           | candidates =>
             let
               val given =
                 case context of
                     witnessed_context {given, ...} => given
                   | _ => []
               (* What the rules need read is read at once, and is their
                  own: the terms that wait around [term] still wait. *)
               fun rewrite () =
                 rewriting_at term (fn () => with_own_refusals try_rules)
               and try_rules () =
                 let
                   val tried = is_on_trial term
                   val theorems = context_conjuncts given
                   val others =
                     Susp.delay (fn () =>
                       List.foldl add_context_theorem (Susp.force rewritten)
                         theorems)
                   fun may_end rule side term =
                     may_be_ended (Susp.force others) budget theorems rule
                       side term
                   val held = ref NONE
                   fun defer th =
                     case !pending of
                         Watching =>
                           if outside_trial () andalso null stack andalso
                              HOLset.isEmpty (Thm.hypset th) then
                             held := Option.map (fn ss => Operand (ss,term,th))
                                       (goal_simpset ())
                           else ()
                       | _ => ()
                   fun attempt (rule : witnessed_rule) =
                     if missed () orelse not (#fact rule) andalso
                        (tried orelse
                         regrows_on_trial (may_end rule) (#regrowth rule)
                           term)
                     then NONE
                     else
                       let
                         val rewrite =
                           witnessed_rewrite (K ()) rule
                             (SOME {simplify = conv, stack = stack,
                                    limit = cond_depth})
                             theorems term
                       in
                         if witnesses_left_out () then NONE else
                         SOME (if #fact rule then
                                 Drule.EQT_INTRO (fst rewrite)
                               else
                                 settled defer counters (may_end rule)
                                   (conv stack) rule rewrite)
                       end
                       handle HOL_ERR _ => NONE
                 in
                   case (Lib.get_first attempt candidates,!held) of
                       (NONE,SOME x) =>
                         (if keeps_answers () then pending := x else (); NONE)
                     | (result,_) => result
                 end
             in
               case with_witness_check (fn () =>
                      if null counters then remembered given stack term rewrite
                      else keeping_answers_unless (K true) rewrite) of
                   SOME theorem => theorem
                 | NONE => raise no_witnessed_rule
             end}
  end

(* A subgoaler may delegate to the traversal, which would ask for
   [Walked (Walked t)] while simplifying [Walked t]. Handle that private
   premise here unless the stock handler already does. Without a subgoaler
   the traversal simplifies conditions itself: omit the congruence. *)
val witnessed_fragment = "WITNESSED"

fun with_witnessed_rewrites _ _ _ ss [] = ss
  | with_witnessed_rewrites budget pending counters ss rules =
      let
        fun install congruences = simpLib.++
          (ss, simpLib.named_merge_ss witnessed_fragment
                 [simpLib.dproc_ss
                    (witnessed_reducer budget pending counters ss rules),
                  off_trial_ss,
                  simpLib.SSFRAG
                    {name = NONE, ac = [], convs = [], dprocs = [],
                     filter = NONE, rewrs = [], congs = congruences}])
      in
        case #subgoaler (simpLib.traverseconfig_for_ss ss) of
            NONE => install []
          | SOME sub =>
              let
                val base = install [walked_congruence]
                fun protect prover term =
                  if is_walked term then walked prover term
                  else sub prover term
              in
                (* An excluded fragment leaves [ss] itself. *)
                if Portable.pointer_eq (base, ss) orelse
                   Portable.pointer_eq (sub, witness_subgoaler) then base
                else simpLib.set_subgoaler protect base
              end
      end

(* Whether one of these theorems states what the given one does. *)
fun stated_by theorems =
  let
    val index = List.foldl
      (fn (theorem,index) =>
        Termtab.cons_list (concl theorem,theorem) index)
      Termtab.empty theorems
  in
    fn theorem => List.exists (Lib.curry same_statement theorem)
      (Termtab.lookup_list index (concl theorem))
  end

(* [bundle] installs [pieces], the later ones in precedence; [rules] are
   the rewrites they compiled, in the order the call gives them.  [counters]
   hold the remaining uses of those with a bound. *)
datatype supplied_rule_binding = SuppliedRuleBinding of
  {bundle : simpLib.rewrite_bundle,pieces : simpLib.rewrite_bundle list,
   rules : (thm * simpLib.rewrite_source list) list,
   controls : thm list,originals : thm list,counters : int ref list,
   positions : abstraction_position HOLset.set,
   witnessed : witnessed_rule list,pending : pending_rewrite ref}

(* [ss], and the counters of the bounded rewrites made with it so far. *)
fun with_noted_counters ss =
  let
    val counters = ref ([] : int ref list)
    fun note (rewrite as (_,BoundedRewrites.BOUNDED counter)) =
          (counters := counter :: !counters; [rewrite])
      | note rewrite = [rewrite]
    val noting = simpLib.SSFRAG
      {name=NONE,convs=[],rewrs=[],ac=[],filter=SOME note,dprocs=[],congs=[]}
  in (simpLib.++ (ss,noting),fn () => !counters) end

(* Bind before any first pass; deferred views must retain these origins.
   A rule that states one of the call's facts is a piece of its own, so
   that the facts can be left out with no rule compiled again, which
   would also grant it a fresh quota. *)
fun prepare_supplied_rules ss facts arguments =
  let
    val (controls,originals) = List.partition marker_skip arguments
    val is_fact = stated_by facts
    fun group (theorem,groups) =
      if is_fact theorem then (true,[theorem]) :: groups
      else
        case groups of
            (false,theorems) :: rest => (false,theorem :: theorems) :: rest
          | _ => (false,[theorem]) :: groups
    val groups = List.foldr group [] originals
    val (ss,counters) =
      if List.exists is_bounded originals then with_noted_counters ss
      else (ss,K [])
    val compiled = map (simpLib.prepare_rewrite_bundle ss o #2) groups
    val rules = List.concat (map simpLib.rewrite_bundle_rules compiled)
    val pieces = List.rev compiled
    val positions = List.foldl
      (fn ((_,sources),found) => List.foldl
        (fn (source,found) => rule_abstraction_positions
          (#2 (simpLib.source_rewrite source)) found) found sources)
      no_positions rules
  in SuppliedRuleBinding
       {bundle=simpLib.combine_rewrite_bundles pieces,pieces=pieces,
        rules=rules,controls=controls,originals=originals,
        counters=counters (),positions=positions,witnessed=[],
        pending=ref Disabled}
  end

fun supplied_rules_empty (SuppliedRuleBinding data) =
  null (#originals data) andalso null (#witnessed data)

(* The binding without the rules that state these facts.  Their
   abstraction positions stay. *)
fun supplied_rules_without facts
      (SuppliedRuleBinding {pieces,rules,controls,originals,counters,
                            positions,witnessed,pending,...}) =
  let
    val left_out = stated_by facts
    val pieces = List.filter
      (not o List.exists (left_out o #1) o simpLib.rewrite_bundle_rules)
      pieces
  in SuppliedRuleBinding
       {bundle=simpLib.combine_rewrite_bundles pieces,pieces=pieces,
        rules=List.filter (not o left_out o #1) rules,controls=controls,
        originals=List.filter (not o left_out) originals,
        counters=counters,positions=positions,witnessed=witnessed,
        pending=pending}
  end

fun install_supplied_rules budget
      (SuppliedRuleBinding {bundle,rules,witnessed,counters,pending,...}) ss =
  let
    fun rewrites (_,sources) = map (#2 o simpLib.source_rewrite) sources
  in
    with_witnessed_rewrites budget pending counters
      (cited_orientation (List.concat (map rewrites rules))
         (simpLib.install_rewrite_bundle bundle [] ss))
      witnessed
  end

datatype supplied_view_binding = SuppliedViewBinding of
  {entries : lhs_view_entry list,table : lhs_view_table,
   suspended : simpLib.rewrite_source list}

fun supplied_view_table (SuppliedViewBinding data) = #table data

(* Attach to surviving originals, including an already exhausted quota. *)
fun add_supplied_views (SuppliedViewBinding {entries,suspended,...}) ss =
  let val working = simpLib.suspend_rewrite_sources suspended ss
  in
    case supplied_view_associations entries of
        [] => working
      | views => simpLib.++ (working,simpLib.name_ss "SUPPLIED_REWRITE_VIEWS"
                                (simpLib.rewrite_views views))
  end

fun trace_suspended_converses level sources = List.app
  (fn source => traceUtil.trace level 1 (fn () =>
    "suspending ambient converse " ^
    (case simpLib.source_rewrite source of
         (SOME {Thy,Name},_) => Thy ^ "." ^ Name
       | (NONE,theorem) => Parse.thm_to_string theorem))) sources

(* What binding a supplied theorem's sources produced: the converses
   they suspend, with the units their detection charged, or their
   views. *)
type 'a supplied_memo =
  {generation : int,theorem : thm,
   positions : abstraction_position HOLset.set,
   sources : (simpLib.thname option * thm) list,
   result : 'a}

fun converse_sources caller_charge patterns sources =
  let
    val callback_failure = ref (NONE : exn option)
    fun charge () = caller_charge ()
      handle e => (callback_failure := SOME e; raise e)
    fun check_callback () =
      case !callback_failure of NONE => () | SOME e => raise e
    (* Cache both root matches and their union over the RHS subtree.
       Descend only where the origin can match; attempt a rewrite only
       at a possible root. The actual conversion still establishes the
       one parallel rewrite predicate, without normalizing either side. *)
    val subtrees = ref (Binarymap.mkDict Term.compare)
    fun candidates tm =
      (charge ();
       case Binarymap.peek (!subtrees,tm) of
           SOME found => found
         | NONE =>
             let
               fun add ((rewriter,pattern_type),found) =
                 let
                   val _ = charge ()
                 in
                   if Lib.can (Type.match_type pattern_type)
                        (type_of tm) then HOLset.add (found,rewriter)
                   else found
                 end
               val own =
                 List.foldl add no_converse_rewriters (Net.match tm patterns)
               val found = if is_comb tm then
                   HOLset.union (own,HOLset.union
                     (#2 (candidates (rator tm)),#2 (candidates (rand tm))))
                 else if is_abs tm then
                   HOLset.union (own,#2 (candidates (#2 (dest_abs tm))))
                 else own
               val result = (own,found)
               val _ = subtrees := Binarymap.insert (!subtrees,tm,result)
             in result end)
    fun once rewriter rewrite tm =
      let val (own,below) = candidates tm
      in
        if not (HOLset.member (below,rewriter)) then raise Conv.UNCHANGED
        else if HOLset.member (own,rewriter) then Conv.TRY_CONV
          (Conv.ORELSEC
            (fn target => (charge (); rewrite target),
             Conv.SUB_CONV (once rewriter rewrite))) tm
        else Conv.SUB_CONV (once rewriter rewrite) tm
      end
    fun converse source found =
      let
        val supplied = Drule.SPEC_ALL (#2 (simpLib.source_rewrite source))
        val (left,right) = boolSyntax.dest_eq
          (#2 (boolSyntax.strip_imp_only (concl supplied)))
        fun consider (rewriter as (origin,prepared),found) =
          case prepared of
              NONE => found
            | SOME matcher =>
                let
                  val _ = charge ()
                  val rewrite = Susp.force matcher
                  val result = Conv.QCONV (once rewriter rewrite) right
                  val _ = check_callback ()
                in
                  if aconv (boolSyntax.rhs (concl result)) left then
                    HOLset.add (found,origin) else found
                end
      in
        List.foldl consider found (HOLset.listItems (#2 (candidates right)))
      end
      handle HOL_ERR _ => (check_callback (); found)
  in
    List.foldl (fn (source,found) => converse source found) no_sources sources
  end

fun compatible_supplied_source (source,(old_name,old_theorem)) =
  let val (name,theorem) = simpLib.source_rewrite source
  in name = old_name andalso same_statement (theorem,old_theorem) end

(* Derivation can invoke callers, which may themselves use the cache. *)
fun store_supplied_memo memo scanned previous matches entry =
  let
    val current = !memo
    val others =
      if Option.isSome previous orelse
         not (Portable.pointer_eq (current,scanned)) then
        List.filter (not o matches) current
      else current
    val kept = List.take (others,Int.min (255,length others))
  in
    memo := entry::kept
  end

(* [working] is the ambient simpset, or where the rules suspend converses,
   what is left without those and without the decision procedures;
   [decisions] is the decision base of the ambient simpset without the
   converses. *)
datatype supplied_converse_binding = SuppliedConverseBinding of
  {rules : supplied_rule_binding,
   working : simpLib.simpset,decisions : decision_base Susp.susp,
   positions : abstraction_position HOLset.set,
   suspended : simpLib.rewrite_source list,charge : unit -> unit}

(* [index] names the patterns, which depend on the rewrites alone;
   [generation] names the simpset, whose other parts a suspension
   keeps. *)
type converse_inventory =
  {simpset : simpLib.simpset,generation : int,index : int,
   positions : abstraction_position HOLset.set,
   patterns : rewrite_pattern_index}

(* A separately derived layer may have the same equations under
   different handles. Only an installation that carries the original
   handles can answer a suspension without replaying the history. *)
fun carries_sources wanted ss =
  let
    fun all missing [] = HOLset.isEmpty missing
      | all missing (h::hs) =
          case HOLset.peek (missing,h) of
              SOME source =>
                simpLib.same_rewrite_source (source,h) andalso
                (HOLset.numItems missing = 1 orelse
                 all (HOLset.delete (missing,h)) hs)
            | NONE => all missing hs
  in all wanted (simpLib.rewrite_source_handles ss) end

fun make_supplied_converse_cache decision_base_of =
  let
    val inventories = ref ([] : converse_inventory list)
    val generation = ref 0
    val memo =
      ref ([] : (simpLib.rewrite_source list * int) supplied_memo list)
    (* The five most recent suspensions.  Each holds a simpset rebuilt
       without the suspended rewrites, megabytes of nets; a run of one
       goal's rules on other goals has found its suspension up to fourth
       from the front. *)
    val masked = ref ([] : (int * source_set * decision_base) list)
    (* The last index built and the rewrites it indexes, which the
       next simpset's index starts from. *)
    val last_index = ref (NONE :
      (simpLib.rewrite_source list * int * rewrite_pattern_index) option)
    fun index_of ss =
      let
        val handles = simpLib.rewrite_source_handles ss
        val positions =
          positions_of_sources (#1 (simpLib.rewrite_sources ss []))
        val (index,patterns) =
          case !last_index of
              SOME (previous,index,patterns) =>
                if Portable.pointer_eq (previous,handles) then
                  (index,patterns)
                else
                  (generation := !generation + 1;
                   (!generation,
                    updated_pattern_index previous patterns handles))
            | NONE =>
                (generation := !generation + 1;
                 (!generation,rewrite_pattern_index handles))
        val _ = last_index := SOME (handles,index,patterns)
      in (index,positions,patterns) end
    fun inventory ss =
      case List.find (fn (data : converse_inventory) =>
        Portable.pointer_eq (#simpset data,ss)) (!inventories) of
          SOME data => data
        | NONE =>
            let
              val (index,positions,patterns) = index_of ss
              val _ = generation := !generation + 1
              val data = {simpset=ss,generation= !generation,index=index,
                          patterns=patterns,positions=positions}
              val kept = List.take
                (!inventories,Int.min (7,length (!inventories)))
            in inventories := data::kept; data end
    fun masked_base (data : converse_inventory) suspended =
      case List.find
        (fn (generation,previous,_) => generation = #generation data andalso
          HOLset.equal (previous,suspended)) (!masked) of
          SOME (_,_,base) => base
        | NONE =>
            let
              val plain = decision_base_of (#simpset data)
              val {stripped,order,linarith,reads,solver} =
                if carries_sources suspended (#stripped plain) then plain
                else replayed_decision_base (#simpset data)
              val base =
                {stripped = simpLib.suspend_rewrite_sources
                   (HOLset.listItems suspended) stripped,
                 order = order,linarith = linarith,reads = reads,
                 solver = solver}
              val kept = List.take (!masked,Int.min (4,length (!masked)))
            in masked := (#generation data,suspended,base)::kept; base end
    fun working ambient NONE _ = unsuspended ambient
      | working ambient (SOME data) suspended =
          if HOLset.isEmpty suspended then unsuspended ambient
          else
            let val base = masked_base data suspended
            in (#stripped base,Susp.delay (fn () => base)) end
    and unsuspended ambient =
      (ambient,Susp.delay (fn () => decision_base_of ambient))
    fun bind caller_charge ambient
          (binding as SuppliedRuleBinding {rules,positions,...}) =
      let
        val has_sources = List.exists (not o null o #2) rules
        val input = if has_sources then SOME (inventory ambient) else NONE
        val initial_positions = joined_positions (positions,
          case input of SOME data => #positions data
            | NONE => positions_of_sources
                (#1 (simpLib.rewrite_sources ambient [])))
        val charged = ref 0
        fun charge () = (caller_charge (); charged := !charged + 1)
        fun detect (data : converse_inventory) (theorem,sources) =
          let
            fun matches
                  (entry : (simpLib.rewrite_source list * int) supplied_memo) =
              #generation entry = #index data andalso
              Portable.pointer_eq (#theorem entry,theorem) andalso
              (Portable.pointer_eq (#positions entry,initial_positions)
               orelse HOLset.equal (#positions entry,initial_positions))
              andalso
              ListPair.allEq compatible_supplied_source
                (sources,#sources entry)
            val scanned = !memo
            val previous = List.find matches scanned
          in
            case Option.map #result previous of
                SOME (suspended,units) =>
                  (replay_normalization charge units; suspended)
              | NONE =>
                  let
                    val start = !charged
                    val suspended = HOLset.listItems (converse_sources charge
                      (#patterns data) sources)
                    val entry =
                      {generation= #index data,theorem=theorem,
                       positions=initial_positions,
                       sources=map simpLib.source_rewrite sources,
                       result=(suspended,!charged-start)}
                    val _ =
                      store_supplied_memo memo scanned previous matches entry
                  in suspended end
          end
        val suspended = case input of NONE => no_sources
          | SOME data => HOLset.addList
              (no_sources,List.concat (map (detect data) rules))
        val (working,decisions) = working ambient input suspended
        val effective_positions =
          if HOLset.isEmpty suspended then initial_positions
          else joined_positions (positions,positions_of_sources
            (#1 (simpLib.rewrite_sources working [])))
      in SuppliedConverseBinding
           {rules=binding,working=working,decisions=decisions,
            positions=effective_positions,charge=caller_charge,
            suspended=HOLset.listItems suspended}
      end
  in bind end

fun supplied_converse_rules (SuppliedConverseBinding data) = #rules data
fun supplied_converse_working (SuppliedConverseBinding data) = #working data
fun supplied_converse_decisions (SuppliedConverseBinding data) =
  Susp.force (#decisions data)
fun supplied_converse_policy (SuppliedConverseBinding data) =
  position_policy (#charge data) (#positions data)
fun supplied_converse_suspended (SuppliedConverseBinding data) =
  #suspended data

(* The binding without the rules that state these facts.  The ambient
   rewrites the facts suspended stay so. *)
fun supplied_converse_without facts
      (SuppliedConverseBinding
         {rules,working,decisions,positions,charge,suspended}) =
  SuppliedConverseBinding
    {rules=supplied_rules_without facts rules,working=working,
     decisions=decisions,
     positions=positions,charge=charge,suspended=suspended}

fun make_supplied_view_cache_after () =
  let
    val memo = ref ([] : lhs_view_entry list supplied_memo list)
    (* The two most recent adjusted tables.  Each is a view table of its
       own over a suspended simpset, the largest entry of these caches; a
       repeated call with the same rules finds its table first or
       second. *)
    val adjusted = ref
      ([] : (int * source_set * abstraction_position HOLset.set *
             lhs_view_table) list)
    (* Supplied rules affect policy, never the ambient reducer inventory. *)
    fun working_table (ambient as LHSViewTable table) suspended supplied ss =
      let
        val already_masked = Portable.pointer_eq (ss,#simpset table)
        val effective_suspension = if already_masked then no_sources
          else suspended
      in
      if HOLset.isEmpty effective_suspension andalso
         HOLset.isSubset (supplied,#positions table) then ambient
      else
        case List.find
          (fn (generation,previous,positions,_) =>
            generation = #generation table andalso
            HOLset.equal (previous,suspended) andalso
            HOLset.equal (positions,supplied)) (!adjusted) of
            SOME (_,_,_,table) => table
          | NONE =>
              let
                val positions = if HOLset.isEmpty effective_suspension then
                    #positions table
                  else positions_of_sources
                    (#1 (simpLib.rewrite_sources ss []))
                val base =
                  if Portable.pointer_eq (ss,#simpset table) then #base table
                  else Susp.delay (fn () =>
                    let
                      val {core,derivation,procedures,reads,ordered} =
                        Susp.force (#base table)
                      fun suspend full = Susp.delay (fn () =>
                        if Portable.pointer_eq
                             (Susp.force full,#simpset table)
                           andalso not (carries_decisions (Susp.force full))
                        then ss
                        else simpLib.suspend_rewrite_sources
                          (HOLset.listItems suspended) (Susp.force full))
                    in
                      if HOLset.isEmpty suspended orelse
                         carries_sources suspended (Susp.force derivation)
                      then
                        {core = suspend core,derivation = suspend derivation,
                         procedures = procedures, reads = reads,
                         ordered = ordered}
                      else strip_view_procedures
                        (simpLib.suspend_rewrite_sources
                           (HOLset.listItems suspended) (#simpset table))
                    end)
                val next = update_lhs_view_table_with_positions
                  (SOME (ambient,Susp.delay (fn () =>
                     reach_of_changes base ambient
                       {moved = [],
                        changed = HOLset.listItems effective_suspension})))
                  base ss
                  (HOLset.union (positions,supplied))
                val kept = List.take
                  (!adjusted,Int.min (1,length (!adjusted)))
              in
                adjusted := (#generation table,suspended,supplied,next)::kept;
                next
              end
      end
    fun matching generation positions theorem sources
          (entry : lhs_view_entry list supplied_memo) =
      #generation entry = generation andalso
      Portable.pointer_eq (#theorem entry,theorem) andalso
      HOLset.equal (#positions entry,positions) andalso
      ListPair.allEq compatible_supplied_source
        (sources,#sources entry)
    fun rebind (source,old : lhs_view_entry) : lhs_view_entry =
      {origin=source,view= #view old,footprint= #footprint old,
       consulted= #consulted old,normalization= #normalization old}
    fun bind (SuppliedConverseBinding data) ambient =
      let
        val SuppliedRuleBinding {rules,positions=supplied_positions,...} =
          #rules data
        val charge = #charge data
        val suspended = HOLset.addList (no_sources,#suspended data)
        val effective as LHSViewTable working =
          working_table ambient suspended supplied_positions (#working data)
        val positions = #positions working
        val derive = Susp.delay (fn () =>
          prepare_lhs_view_derivation_with_positions charge
            (Susp.force (#derivation (Susp.force (#base working))))
            positions)
        fun one (theorem,sources) =
          let
            val matches = matching (#generation working) positions
              theorem sources
            val scanned = !memo
            val previous = List.find matches scanned
          in
            case Option.map #result previous of
                SOME old_entries =>
                  let
                    val entries = ListPair.mapEq rebind (sources,old_entries)
                    val _ = List.app
                      (fn (entry : lhs_view_entry) =>
                        replay_normalization charge (#normalization entry))
                      entries
                  in entries end
              | NONE =>
                  let
                    val entries = map (Susp.force derive) sources
                    val entry =
                      {generation= #generation working,theorem=theorem,
                       positions=positions,
                       sources=map simpLib.source_rewrite sources,
                       result=entries}
                    val _ =
                      store_supplied_memo memo scanned previous matches entry
                  in entries end
          end
        val entries = List.concat (map one rules)
      in
        SuppliedViewBinding
          {entries=entries,table=effective,
           suspended=HOLset.listItems suspended}
      end
  in
    fn table => fn early => bind early table
  end

(* The left-hand sides of the rules' equations that are abstractions,
   sets or functions written out, conjunct by conjunct and under their
   conditions: the translation writes Isabelle's [ran] so, and
   [ran_distinct] states [ran (map_of xs) = set (map snd xs)] of it. *)
fun abstraction_sides rules =
  let
    fun readings statement =
      map (#2 o boolSyntax.strip_imp_only o #2 o boolSyntax.strip_forall)
        (boolSyntax.strip_conj (#2 (boolSyntax.strip_forall statement)))
    fun side reading =
      if boolSyntax.is_eq reading andalso
         Term.is_abs (boolSyntax.lhs reading)
      then SOME (boolSyntax.lhs reading)
      else NONE
  in
    List.mapPartial side (List.concat (map (readings o Thm.concl) rules))
  end

(* A side of the equation with its head beta-redexes reduced. *)
fun reduced_sides term =
  let
    fun reduced side =
      if Term.is_comb side andalso Term.is_abs (Term.rator side)
      then reduced (Term.beta_conv side)
      else side
    val (left, right) = boolSyntax.dest_eq term
  in
    [reduced left, reduced right]
  end

(* Whether a side of the equation, once its head beta-redexes are
   reduced, is an instance of one of the sides. *)
fun states_a_side [] _ = false
  | states_a_side sides term =
      boolSyntax.is_eq term andalso
      let val stated = reduced_sides term
      in
        List.exists
          (fn side => List.exists (Lib.can (Term.match_term side)) stated)
          sides
      end

(* Such a supplied rule meets an equation at the function level, where a
   side is an instance of its left-hand side as stated or in the
   simpset's normal form: simplification rewrites inside the goal's
   abstraction as it rewrites inside the rule's.  A step that takes the
   equation apart before that -- the extensional pre-pass, the pointwise
   step after simplification, a safe introduction -- leaves the rule
   nothing to meet.  [supplied_written_out ss rules] recognises such an
   equation, where there are such rules; [ss] is the simpset without
   them.  Only an abstraction is an instance of an abstraction, and only
   a term of a type a side's type matches is an instance of the side, so
   the normal forms, kept where they are abstractions still, are derived
   only for an equation the stated sides miss that has an abstraction of
   such a type for a side. *)
fun supplied_written_out ss (SuppliedRuleBinding {originals,...}) =
  case abstraction_sides originals of
      [] => NONE
    | stated =>
        let
          fun normal side =
            let
              val normalized =
                boolSyntax.rhs
                  (Thm.concl (Conv.QCONV (simpLib.SIMP_CONV ss []) side))
            in
              if Term.is_abs normalized andalso
                 not (Term.aconv normalized side)
              then SOME normalized
              else NONE
            end
          val normalized = Susp.delay (fn () => List.mapPartial normal stated)
          val types = map Term.type_of stated
          fun candidate side =
            Term.is_abs side andalso
            List.exists
              (fn ty => Lib.can (Type.match_type ty) (Term.type_of side))
              types
        in
          SOME (fn term =>
            states_a_side stated term orelse
            (boolSyntax.is_eq term andalso
             List.exists candidate (reduced_sides term) andalso
             states_a_side (Susp.force normalized) term))
        end

(* A step before the search leaves [UNCURRY f (a, b)], [FST (a, b)] and
   [SND (a, b)] as the goal has them.  The simplifier would reduce the
   assumptions that hold one one after the other, and read all the others
   again after each, so they are reduced before it starts
   ([redexes_reduced]).

   A rewrite may be stated about such a term as it stands: [UNCURRY R z]
   is rewritten at [z = (a, b)], and [R a b] is not.  Each rewrite is asked
   once.  One that states no more than the reduction, once the pairs it
   reads are written out, is no reason to keep the term; what the left
   sides of the others read goes into a net, and a term that may meet one
   of them is kept.  So is a term that the simpset has no rewrite to
   reduce. *)
datatype pair_role =
  NeedsFunction | NeedsPair | NeedsFirst | NeedsSecond | Pair | OtherRole

(* Whether a term reads a pair, and whether it reads one written out.  The
   fold reads the term as it is stored. *)
val pair_readings =
  let
    fun role constant =
      if same_const constant pairSyntax.uncurry_tm then NeedsFunction
      else if clasetNet.reads_pairs constant then NeedsPair
      else if same_const constant pairSyntax.comma_tm then NeedsFirst
      else OtherRole
    fun applied NeedsFunction = NeedsPair
      | applied NeedsFirst = NeedsSecond
      | applied NeedsSecond = Pair
      | applied _ = OtherRole
    fun atom _ tm =
      let val role = if is_const tm then role tm else OtherRole
      in
        (role, {reads = role = NeedsPair orelse role = NeedsFunction,
                written_out = false})
      end
    fun comb _ (function, {reads, written_out})
          (argument, {reads = reads', written_out = written_out'}) =
      (applied function,
       {reads = reads orelse reads',
        written_out =
          written_out orelse written_out' orelse
          function = NeedsPair andalso argument = Pair})
  in
    #2 o
    raw_fold
      {atom = atom,
       bv = fn _ => fn _ =>
              (OtherRole, {reads = false, written_out = false}),
       comb = comb,
       abs = fn _ => fn _ => fn (_, readings) => (OtherRole, readings)} 0
  end

(* [reduced] holds left sides that the reduction alone rewrites, [kept] the
   terms that other rewrites are stated about. *)
type pair_rewrites = {reduced : term list, kept : unit Ho_Net.net}

val pair_variable = #1 o boolSyntax.strip_comb

(* The subterms that read a pair written out, or what may be one in an
   instance. *)
val pair_readers =
  find_terms
    (fn tm =>
       case clasetNet.read_pair tm of
           SOME pair =>
             is_var (pair_variable pair) orelse pairSyntax.is_pair pair
         | NONE => false)

fun keep_readers fixed readers kept =
  List.foldl (fn (tm, net) => Ho_Net.enter (fixed, tm, ()) net) kept readers

fun add_pair_rewrite ((conditional, left, right),
                      rewrites as {reduced, kept} : pair_rewrites) =
  case pair_readers left of
      [] => rewrites
    | readers =>
        let
          fun written_out pair =
            if is_var pair then
              let
                val (first, second) = pairSyntax.dest_prod (type_of pair)
              in
                SOME
                  (pair |-> pairSyntax.mk_pair (genvar first, genvar second))
              end
            else NONE
          val theta =
            List.mapPartial written_out
              (op_mk_set aconv
                 (List.mapPartial clasetNet.read_pair readers))
          val left = Term.subst theta left
          fun reduct tm =
            boolSyntax.rhs (Thm.concl (Conv.QCONV clasetRules.paired_conv tm))
        in
          if not (aconv (reduct left) (reduct (Term.subst theta right))) then
            {reduced = reduced, kept = keep_readers [] readers kept}
          else if conditional then rewrites
          else {reduced = left :: reduced, kept = kept}
        end

(* What a theorem rewrites: its equations, and its other statements to a
   truth value. *)
fun pair_statements conditional tm =
  let
    val body = #2 (boolSyntax.strip_forall tm)
  in
    if boolSyntax.is_conj body then
      List.concat
        (map (pair_statements conditional) (boolSyntax.strip_conj body))
    else if boolSyntax.is_imp_only body then
      pair_statements true (#2 (boolSyntax.dest_imp_only body))
    else if boolSyntax.is_eq body then
      [(conditional, boolSyntax.lhs body, boolSyntax.rhs body)]
    else [(conditional, body, boolSyntax.T)]
  end

fun add_pair_rewrites theorems rewrites =
  let
    fun add (theorem, rewrites) =
      if #reads (pair_readings (Thm.concl theorem)) then
        List.foldl add_pair_rewrite rewrites
          (pair_statements false (Thm.concl theorem))
      else rewrites
  in
    List.foldl add rewrites theorems
  end

val no_pair_rewrites = {reduced = [], kept = Ho_Net.empty}

(* A formula of the goal is a rewrite at the variables it binds, now or
   after a step. *)
fun keep_stated (formula, kept) =
  if #reads (pair_readings formula) then
    let
      val fixed = free_vars formula
      fun reads_bound reader =
        case clasetNet.read_pair reader of
            SOME pair =>
              is_var (pair_variable pair) andalso
              not (boolSyntax.tmem (pair_variable pair) fixed)
          | NONE => false
    in
      keep_readers fixed (List.filter reads_bound (pair_readers formula))
        kept
    end
  else kept

fun pair_reduction ({reduced, kept} : pair_rewrites) (assumptions, w) =
  let
    val kept = List.foldl keep_stated kept (w :: assumptions)
  in
    clasetRules.paired_conv_where
      (fn tm =>
         List.exists (fn left => Lib.can (match_term left) tm) reduced
         andalso null (Ho_Net.lookup tm kept))
  end

(* What a call's simpset with views has besides the table's simpset and
   its views: rewrites, and rules a procedure of its own applies to these
   left-hand sides. *)
type call_additions =
  {table : lhs_view_table,rewrites : thm list,served : term list}

(* Keep the traversal's history for branch reconstruction. Reading the
   simpset again would also enumerate every excluded fragment name. *)
fun bound_flags initial viewed =
  let
    val raw = Susp.delay (fn () => traversal_flags initial)
    val later = Susp.delay (fn () => traversal_flags (Susp.force viewed))
  in fn use_views => Susp.force (if use_views then later else raw) end

(* AUTO can hold its first root conversion for the original sequent.
   The beta scan certifies its size during ordinary simplification. *)
type root_turn = {input : goal, paid : bool ref, scanned : bool ref}

datatype bound_simplification = BoundSimplification of
  {rules : supplied_rule_binding,policy : Traverse.child_first_policy,
   own_budget : bool,budget : searchBudget.budget,
   checkpoint : checkpoint option, root : root_turn option ref,
   familiar : bool, plain_runtime : bool,
   installed : (simpLib.thname option * thm) list,
   flags : bool -> {limited : bool, beta : bool, excluded : string list,
                    history : simpLib.history_entry list},
   initial : simpLib.simpset,viewed : simpLib.simpset Susp.susp,
   filtered : bool -> thm list -> simpLib.simpset option,
   written_out : (term -> bool) option,
   pairs : {initial : pair_rewrites Susp.susp,
            viewed : pair_rewrites Susp.susp},
   additions : call_additions Susp.susp,
   without_facts : thm list -> bound_simplification}

val bound_supplied_views =
  memoUtil.per_thread_function (fn () =>
    make_supplied_view_cache_after ())

fun simpset_rewrites ss =
  List.concat (map simpLib.frag_rewrites (simpLib.ssfrags_of ss))

(* Transport omits the very rewrites whose statements it is deriving.
   Keep the filtered ambient history, not the procedures of a particular
   invocation or any rewrite with a counter. The predicate of the history
   filter uses theorem identity, so the cache must do the same. *)
fun retained_rewrite excluded th =
  not (List.exists (fn other => Portable.pointer_eq (th, other)) excluded)

val filtered_ambient =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8
      (fn (ss, ths) => fn (ss', ths') =>
         Portable.pointer_eq (ss, ss') andalso
         ListPair.allEq Portable.pointer_eq (ths, ths'))
      (fn (ss, excluded) =>
         simpLib.filter_rewrites_preserving_controls
           (retained_rewrite excluded o #2) ss))

(* [#without_facts state facts] is [state] prepared without the rewrites
   of these facts of the call, the policy as it was.  Taking them out of
   the finished simpset would replay the whole of its history, so the
   other supplied rules are installed again instead.  The views of an
   invocation's facts and its second reading ask for the same state,
   which is kept. *)
fun bound_simplification_in budgeting runtime provide_table early =
  let
    val (prepared, filter_base) = runtime
    val {own_budget,budget,checkpoint,familiar,plain_runtime,root,
         installed} = budgeting
    val supplied as SuppliedRuleBinding {rules,witnessed,originals,...} =
      supplied_converse_rules early
    fun without_facts facts =
      bound_simplification_in budgeting runtime provide_table
        (supplied_converse_without facts early)
    fun install base =
      if supplied_rules_empty supplied then base
      else install_supplied_rules (SOME budget) supplied base
    val initial = install prepared
    val binding =
      Susp.delay (fn () => bound_supplied_views (provide_table ()) early)
    val statements =
      map (#2 o simpLib.source_rewrite) (List.concat (map #2 rules))
    fun additions () =
      let
        val SuppliedViewBinding {entries,table,...} = Susp.force binding
      in
        {table=table,
         rewrites=map #2 (supplied_view_associations entries) @ statements,
         served=map #left witnessed}
      end
    fun attach initial =
      let
        val binding = Susp.force binding
        val ambient = supplied_view_associations
          (lhs_view_table_entries (supplied_view_table binding))
        val with_ambient = case ambient of [] => initial
          | _ => simpLib.++ (initial,simpLib.name_ss "CLASIMP_REWRITE_VIEWS"
              (simpLib.rewrite_views ambient))
        (* Ambient aliases cannot outrank the caller's installed rules. *)
        val originals = if null ambient then [] else List.concat
          (map (fn (_,sources) => map
            (fn source => (source,#2 (simpLib.source_rewrite source))) sources)
            rules)
        val ordered = case originals of [] => with_ambient
          | _ => simpLib.++
              (with_ambient,simpLib.name_ss "SUPPLIED_REWRITE_PRECEDENCE"
                (simpLib.rewrite_views originals))
      in add_supplied_views binding ordered end
    val viewed = Susp.delay (fn () => attach initial)
    (* Only replay an unchanged extension of the filtered base. A
       witnessed procedure closes over the unfiltered simpset, and
       a suspended source depends on the history it was bound in. *)
    fun filtered with_views excluded =
      if not (null witnessed) orelse
         not (null (supplied_converse_suspended early)) orelse
         not (List.all (retained_rewrite excluded) originals)
      then NONE
      else Option.map ((if with_views then attach else I) o install)
             (filter_base excluded)
    fun pairs_of ss =
      add_pair_rewrites
        (statements @ map #theorem witnessed @ simpset_rewrites ss)
        no_pair_rewrites
  in BoundSimplification
       {rules=supplied,policy=supplied_converse_policy early,
        own_budget=own_budget,budget=budget,checkpoint=checkpoint,root=root,
        familiar=familiar,plain_runtime=plain_runtime,installed=installed,
        flags=bound_flags initial viewed,initial=initial,
        viewed=viewed,filtered=filtered,
        pairs={initial=Susp.delay (fn () => pairs_of initial),
               viewed=Susp.delay (fn () => pairs_of (Susp.force viewed))},
        written_out=supplied_written_out prepared supplied,
        additions=Susp.delay additions,
        without_facts=memoUtil.keyed_memo same_theorems without_facts}
  end

fun conditional_reading source =
  case #1 (boolSyntax.strip_imp_only
             (concl (#2 (simpLib.source_rewrite source)))) of
      guard :: premise :: _ =>
        if is_read_at guard andalso pairSyntax.is_pair (rand guard) then
          SOME (guard,premise)
        else NONE
    | _ => NONE

fun has_conditional_reading rules =
  List.exists (fn (_,sources) =>
    List.exists (Option.isSome o conditional_reading) sources) rules

fun make_bound_simplification budgeting prepare_runtime provide_table early =
  let
    val decisions = supplied_converse_decisions early
    val SuppliedRuleBinding
          {controls,counters,originals,rules,witnessed,...} =
      supplied_converse_rules early
    val bounded = Susp.delay (fn () =>
      bounded_redex (List.filter is_bounded originals))
    fun blocked term =
      List.exists (fn r => !r > 0) counters andalso
      can (find_term (Susp.force bounded)) term
    fun guard target =
      if null controls andalso has_conditional_reading rules then
        rigid_conditions
          (if #own_budget budgeting andalso null counters andalso
              null witnessed andalso #familiar budgeting andalso
              isSome (#checkpoint budgeting)
           then Option.mapPartial predicate_root (target ()) else NONE)
          blocked false (#stripped decisions)
      else I
    val prepare = prepare_runtime guard decisions
    val base = #stripped decisions
    fun filtered excluded =
      if unbounded_rewrites base then
        SOME (prepare (filtered_ambient (base, excluded)))
      else NONE
  in
    bound_simplification_in budgeting (prepare base, filtered)
      provide_table early
  end

fun bound_simplification_simpset viewed (BoundSimplification data) =
  if viewed then Susp.force (#viewed data) else #initial data

fun bound_pair_rewrites viewed
      (BoundSimplification {pairs={initial,viewed=with_views},...}) =
  Susp.force (if viewed then with_views else initial)

fun bound_simplification_policy (BoundSimplification data) = #policy data
fun bound_written_out (BoundSimplification data) = #written_out data

(* The transports kept for a call with this state (see
   [kept_transports]).  Those of its simpset without views are not kept. *)
fun bound_transports viewed (BoundSimplification data) ctxt =
  let
    fun of_table () =
      let
        val {table as LHSViewTable {base,...},rewrites,served} =
          Susp.force (#additions data)
        val reaches = Option.map
          (fn reaches => map (fn tm => Matching ([],tm)) served @ reaches)
          (rewrites_reach (#reads (Susp.force base)) rewrites)
      in kept_transports table (arithmetic_data ctxt) reaches end
  in
    if viewed then of_table () else {find=fn _ => NONE,keep=NONE}
  end

(* [make false] first; its residual goals continue with [make true] under
   the same bound occurrences, normalization callback and invocation
   budget, and if that fails on any of them, or spends a budget of the
   call's own, the raw result stands.
   With a [checkpoint] of the budget and of the uses that the call's counted
   rewrites have left, [make false] is tried without growing chains, and
   what that takes is given back where it was in vain.  If
   [make false] fails, [make true] runs on the goal, and the first error
   is reported if that fails too. *)
fun raw_then_viewed mark own_budget budget checkpoint make goal ctxt =
  let
    fun raw () = make false goal ctxt
    fun first NONE = raw ()
      | first (SOME checkpoint) =
          let
            val take_back = #mark checkpoint ()
            val undo = mark ()
          in
            case without_growth checkpoint raw of
                SOME answer => answer
              | NONE => (undo (); take_back (); raw ())
          end
    val initial = (SOME (first checkpoint),NONE)
      handle error as HOL_ERR _ => (NONE,SOME error)
    fun continue answer =
      left_with own_budget budget answer (fn () =>
        Tactical.THEN
          ((fn _ => fn _ => answer),
           (fn current => fn context => make true current context)) goal ctxt)
  in
    case initial of
        (SOME ([],validate),_) => ([],validate)
      | (SOME answer,_) => continue answer
      | (_,SOME error) => (make true goal ctxt handle HOL_ERR _ => raise error)
      | _ => raise ERR "raw_then_viewed" "missing first result"
  end

(* A goal stating an equation [supplied_written_out] recognises runs
   [make true] from the start: the raw pass could take the equation apart
   before the rule's view meets it, and the goals it leaves are past the
   view's reach. *)
fun deferred_views mark
      (BoundSimplification {written_out,own_budget,budget,checkpoint,...}) make
      (goal as (_,conclusion)) ctxt =
  let
    fun stated NONE = false
      | stated (SOME equation) =
          Lib.can (HolKernel.find_term equation) conclusion
  in
    if stated written_out then make true goal ctxt
    else raw_then_viewed mark own_budget budget checkpoint make goal ctxt
  end

val deferred_view_tactic = deferred_views (K ignore)

(* The same order of views where only a proof counts: the first goal that
   [make] leaves open ends the work.  [make] takes what is to close the
   goals it leaves, which for the raw pass is the viewed one, so that a
   goal is seen by both before the next is begun. *)
fun closing_view_tactic (BoundSimplification {written_out,...}) make
      (goal as (_,conclusion)) ctxt =
  let
    val viewed = make true Tactical.NO_TAC
    fun both () =
      make false viewed goal ctxt handle HOL_ERR _ => viewed goal ctxt
  in
    case written_out of
        SOME equation =>
          if Lib.can (HolKernel.find_term equation) conclusion then
            viewed goal ctxt
          else both ()
      | NONE => both ()
  end

datatype working_simpset = WorkingSimpset of
  {original : simpLib.simpset,table : lhs_view_table Susp.susp,
   plain : decision_base Susp.susp}

fun working_original (WorkingSimpset data) = #original data
fun working_view_table (WorkingSimpset data) = Susp.force (#table data)
fun working_plain_decision_base (WorkingSimpset data) =
  Susp.force (#plain data)

(* Retain lazy working states as well as completed predecessor tables.
   Forcing plain decisions cannot trigger ambient view construction. *)
fun make_working_simpset_cache_of_base () =
  let
    val tables = make_lhs_view_cache_of_base ()
    val states = ref ([] : working_simpset list)
    fun get base ss =
      case List.find
        (fn state => Portable.pointer_eq (working_original state,ss))
        (!states) of
          SOME state => state
        | NONE =>
            let
              val table = Susp.delay (fn () => tables base ss)
              val state = WorkingSimpset
                {original=ss,table=table,
                 plain=Susp.delay (fn () => strip_decisions ss)}
              val kept = List.take (!states,Int.min (7,length (!states)))
            in states := state::kept; state end
  in get end

val cached_working_simpset =
  memoUtil.per_thread_function (fn () =>
    make_working_simpset_cache_of_base ())

(* The working state a clasimp-derived value owns, for the simpset [ss]
   whose LHS views derive from [base].  The shared bounded cache keeps
   completed tables as predecessors across srw_ss changes. *)
fun owned_working_simpset base ss = cached_working_simpset base ss

(* The bottom-up declarations are one srw_ss fragment ([bottom_up_fragment]
   below).  The simpsets this layer derives from srw_ss take it as a layer
   of their own, added after what they derive from the rest of srw_ss, so
   that a declaration, which changes that fragment alone, does not repeat
   the derivation.  [layered_srw_derivation {base, layered}] memoises
   [base] of srw_ss without the fragment, and [layered] of that and of
   the fragment on the fragment's identity: [layered derived add]
   receives the delayed [base] and [add], which adds the layer to a
   simpset (or leaves it, when srw_ss carries no declaration).

   srw_ss without the fragment is rebuilt by remove_ssfrags, once for
   each srw_ss.  Two such simpsets derive the same base when their
   fragments are the same, one by one, and simpLib.rewrite_context_changes
   and their rewrite handles report no difference between them; this
   covers deletions, limits, settings and rewrite makers.  Going back to
   a recent state -- a retraction is one, its predecessor being the
   state before the declaration -- answers what that state had. *)
fun is_bottom_up fragment =
  simpLib.frag_name fragment = SOME bottom_up_fragment_name

fun without_bottom_up srw =
  simpLib.remove_ssfrags [bottom_up_fragment_name] srw
  handle Conv.UNCHANGED => srw

fun same_derivation_source (a, b) =
  Portable.pointer_eq (a, b) orelse
  ListPair.allEq Portable.pointer_eq
    (simpLib.ssfrags_of a, simpLib.ssfrags_of b) andalso
  let val {keys, rebuild, ...} = simpLib.rewrite_context_changes (a, b)
  in
    null keys andalso not rebuild andalso
    ListPair.allEq simpLib.same_rewrite_source
      (simpLib.rewrite_source_handles a, simpLib.rewrite_source_handles b)
  end

fun same_layer (NONE, NONE) = true
  | same_layer (SOME f, SOME g) = Portable.pointer_eq (f, g)
  | same_layer _ = false

fun layered_srw_derivation {base, layered} =
  let
    fun add_layer NONE ss = ss
      | add_layer (SOME layer) ss = simpLib.++ (ss, layer)
    val by_source =
      memoUtil.bounded_memo 4 (Lib.curry same_derivation_source)
        (fn rest =>
           let val derived = Susp.delay (fn () => base rest)
           in
             memoUtil.bounded_memo 4 (Lib.curry same_layer)
               (fn layer => layered derived (add_layer layer))
           end)
    val by_srw =
      memoUtil.bounded_memo 4 (Lib.curry Portable.pointer_eq)
        (fn srw =>
           (by_source (without_bottom_up srw),
            List.find is_bottom_up (simpLib.ssfrags_of srw)))
  in
    fn srw => let val (derive, layer) = by_srw srw in derive layer end
  end

(* [clasimp_simp]: a rewrite for this layer's simpset alone.  A theory's
   [simp] declarations join srw_ss, so every plain simp of a descendant
   theory uses them too, and a rewrite that is sound strength here can
   loop there against the definition a user passes beside it -- a
   reading of a constant's own definition the other way round is the
   usual case.  Declared [clasimp_simp], the rewrite reaches AUTO,
   FORCE, CLARSIMP and every other tactic that runs on clasimp_ss, and
   srw_ss never sees it. *)
val clasimp_simp_data =
  thmTable.register
    {settype = "clasimp_simp", initial_value = Symtab.empty,
     apply_delta = thmTable.apply_delta,
     apply_to_global = thmTable.apply_delta}

fun remove_clasimp_simp name =
  thmTable.remove
    {data = clasimp_simp_data, apply_to_global = thmTable.apply_delta,
     error = ERR "remove_clasimp_simp"} name

(* The rewrites in a fragment of their own, each under the kernel name its
   table key spells ("thy$name"), so that a rewrite exclusion by name
   reaches them as it reaches srw_ss's.  One table gives one list, so
   the simpsets derived from it can be keyed on the list's identity. *)
val rewrites_of_table =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 1 (Lib.curry Portable.pointer_eq)
      (fn table =>
         Symtab.fold_rev
           (fn (key, theorem) => fn rewrites =>
              case String.fields (equal #"$") key of
                  thy :: name =>
                    ({Thy = thy, Name = String.concatWith "$" name}, theorem)
                    :: rewrites
                | [] => rewrites)
           table []))

fun clasimp_simp_rewrites_of ctxt =
  rewrites_of_table (#get_global_value_of clasimp_simp_data ctxt)

fun clasimp_simp_layer [] = Lib.I
  | clasimp_simp_layer rewrites =
      fn ss =>
        simpLib.++ (ss, simpLib.named_rewrites_with_names "clasimp_simp"
                          rewrites)

(* A [clasimp_simp] rewrite yields where the invocation's other rewrites
   undo it: where they rewrite its right side back to a term that holds
   an instance of its left side, so that with it the traversal never
   ends -- the lookup definition beside the domain reading is the
   standard case, in one rewrite or in a chain of them, supplied or in
   the context's srw_ss.  The declaration is strength this layer adds
   and the caller cannot see; the rewrites that undo it are what the
   caller asked for or the context holds.  The right side is normalised
   with the simpset less the declarations, under the allowance a rule's
   view has (view_allowance); a normalisation that spends it does not
   end, and the declaration yields to that too.  The test reads the
   declaration's equations: every conjunct of its statement, its
   conclusion under any conditions and quantifiers.

   The simpset alone decides once for each simpset.  The supplied
   rewrites are added to that normalisation only where one of them can
   start on what it meets: its left side matches a subterm of the right
   side or of the right side's normal form.  Otherwise the simpset's
   answer stands. *)
local
  fun equations tm =
    let val body = snd (boolSyntax.strip_forall tm)
    in
      if boolSyntax.is_conj body then
        let val (left, right) = boolSyntax.dest_conj body
        in equations left @ equations right end
      else
        let val conclusion = snd (boolSyntax.strip_imp body)
        in
          if boolSyntax.is_eq conclusion
          then [boolSyntax.dest_eq conclusion]
          else []
        end
    end
  fun reaches pattern tm =
    can (find_term (can (match_term pattern))) tm
  (* The normal form of [right] in [ss], or NONE where the normalisation
     spends the allowance. *)
  fun normal_form ss =
    let
      val allowance = view_allowance (K NONE) (fn () => ())
      val normalize =
        #normalize
          (simpLib.prepare_child_first
             {charge = #charge allowance, keep_abstraction = K false} ss) []
    in
      fn right =>
        (#renew allowance ();
         SOME (boolSyntax.rhs (concl (normalize right))
               handle Conv.UNCHANGED => right))
        handle e => if #exhausted allowance e then NONE else raise e
    end
  fun undoes (left, _) NONE = true
    | undoes (left, _) (SOME normal) = reaches left normal
  (* For each declaration, its equations with their normal forms in the
     simpset less the declarations. *)
  fun by_simpset (declared, ss) =
    let
      val others =
        simpLib.remove_simps (map (fn ({Name, ...}, _) => Name) declared) ss
      val normal = normal_form others
    in
      {others = others,
       declared =
         map (fn (name, theorem) =>
                (name,
                 map (fn equation => (equation, normal (#2 equation)))
                   (equations (concl theorem))))
           declared}
    end
  val simpset_decision =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 4
        (fn (declared, ss) => fn (declared', ss') =>
           Portable.pointer_eq (declared, declared') andalso
           Portable.pointer_eq (ss, ss'))
        by_simpset)
  fun starts_on met (left, _) =
    List.exists
      (can (find_term (can (ho_match_term [] empty_tmset left)))) met
  fun withheld_names arguments {others, declared} =
    let
      val supplied = List.concat (map (equations o concl) arguments)
      val with_supplied =
        Susp.delay (fn () =>
          normal_form (simpLib.++ (others, simpLib.rewrites arguments)))
      fun undone_equation (equation as (_, right), normal) =
        undoes equation normal orelse
        let val met = right :: (case normal of SOME tm => [tm] | NONE => [])
        in
          List.exists (starts_on met) supplied andalso
          undoes equation (Susp.force with_supplied right)
        end
    in
      map #1
        (List.filter (fn (_, equations) =>
                        List.exists undone_equation equations)
           declared)
    end
  val filtered =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 4
        (fn (names, ss) => fn (names', ss') =>
           names = names' andalso Portable.pointer_eq (ss, ss'))
        (fn (names, ss) =>
           simpLib.filter_rewrites
             (fn (SOME name, _) => not (List.exists (equal name) names)
               | (NONE, _) => true)
             ss))
in
  fun withhold_undone_clasimp_simps ctxt arguments ss =
    case clasimp_simp_rewrites_of ctxt of
        [] => ss
      | declared =>
          case withheld_names arguments (simpset_decision (declared, ss)) of
              [] => ss
            | names => filtered (names, ss)
end

fun same_rewrites (left, right) =
  Lib.list_eq
    (fn (left_name, left_thm) => fn (right_name, right_thm) =>
       left_name = right_name andalso
       Portable.pointer_eq (left_thm, right_thm))
    left right

(* The derived value is a function of the srw_ss, of the context's
   [clasimp_simp] rewrites and of its [arith] facts.  The core is derived
   once for srw_ss without its bottom-up layer, when first needed; the
   layer and the [clasimp_simp] rewrites go on top of it, and each fact
   list builds only the facts layer on that.  The rewrites, compared
   element-wise by name and identity, key a memo of the two most recent,
   and within each the fact lists, compared element-wise by identity, key
   a memo of the four most recent, so going back to an earlier fact list
   answers the value it had, working state and LHS views included.  The
   bounds are small because each entry keeps a full simpset with its
   working state and view tables alive.  The views derive from the strip
   of the core with the bottom-up layer and the [clasimp_simp] rewrites,
   so they follow the declarations and do not depend on arithmetic.  The
   decision base of each value is the core without its order procedure,
   under the same layers and without the facts layer, built the first
   time an invocation asks for it; an srw_ss that carries a decision
   procedure of its own leaves the base to the replay. *)
fun derive_clasimp_value core plain base facts =
  let
    val full = clasimp_with_facts (Susp.force core) facts
    val _ =
      note_decision_base full
        (Susp.delay (fn () =>
           case Susp.force plain of
               SOME stripped =>
                 {stripped = stripped, order = true, linarith = true,
                  reads = true, solver = true}
             | NONE => replayed_decision_base full))
  in {full = full,
      positions = positions_of_sources
        (#1 (simpLib.rewrite_sources full [])),
      working = owned_working_simpset base full}
  end

val clasimp_value_of_srw =
  memoUtil.per_thread_function (fn () =>
    layered_srw_derivation
      {base = fn srw =>
         let val (core, plain) = clasimp_cores srw
         in
           (core,
            if carries_decisions srw then NONE else SOME plain,
            Susp.delay (fn () => strip_view_procedures core))
         end,
       layered = fn derived => fn add_layer =>
         memoUtil.bounded_memo 2 (Lib.curry same_rewrites)
           (fn rewrites =>
              let
                val add = clasimp_simp_layer rewrites o add_layer
                val core = Susp.delay (fn () => add (#1 (Susp.force derived)))
                val plain = Susp.delay (fn () =>
                  Option.map (add o Susp.force) (#2 (Susp.force derived)))
                val base = Susp.delay (fn () =>
                  layered_view_base add (Susp.force (#3 (Susp.force derived))))
              in
                memoUtil.bounded_memo 4
                  (Lib.list_eq (Lib.curry Portable.pointer_eq))
                  (derive_clasimp_value core plain base)
              end)})

(* Kept with srw_ss, so that restoring a context restores the simpset
   itself.  Each thread derives its own: what a derivation notes about
   its simpsets is kept per thread. *)
val {get = _, get_of = clasimp_held_of} =
  BasicProvers.make_simpset_derived_value "clasimpLib.clasimp_ss"
    (fn ss => fn _ =>
       memoUtil.per_thread_held (fn () => (ss,clasimp_value_of_srw ss)))
    (fn () => (simpLib.empty_ss,fn _ => fn _ =>
       {full = simpLib.empty_ss, positions = no_positions,
        working = owned_working_simpset
                    (Susp.delay (fn () =>
                       {core = Susp.delay (fn () => simpLib.empty_ss),
                        derivation = Susp.delay (fn () => simpLib.empty_ss),
                        procedures = Susp.delay (fn () => []),
                        ordered = Susp.delay (fn () => false),
                        reads = SOME (K [])}))
                    simpLib.empty_ss}))

val selected_default =
  memoUtil.per_thread (fn () =>
    ref (NONE : (working_simpset * simpLib.simpset * thm list) option))

fun clasimp_value_of ctxt =
  let
    val (srw,derive) = clasimp_held_of ctxt ()
    val rewrites = clasimp_simp_rewrites_of ctxt
    val facts = linarithData.arith_facts_of ctxt
    val value = derive rewrites facts
  in selected_default () := SOME (#working value,srw,facts); value end

fun clasimp_ss_of ctxt = #full (clasimp_value_of ctxt)
fun clasimp_ss () = clasimp_ss_of (Context.snapshot ())

fun working_simpset_of ss =
  case !(selected_default ()) of
      SOME (state,_,_) =>
        if Portable.pointer_eq (ss,working_original state) then state
        else cached_working_simpset (stripped_view_base ss) ss
    | NONE => cached_working_simpset (stripped_view_base ss) ss

(* [record_derivation derive ss derived] records that [derived] is
   [derive ss].  Once a second simpset is derived from [ss], [ss] is
   stripped of its decision procedures once and [derive] is applied to
   that as well, so an invocation over a derived simpset finds its base
   by that, with no replay of its history.  The first derivation keeps
   the replay where stripping [ss] would itself replay: stripping and
   deriving then cost a single simpset more than replaying.  A simpset
   whose base is noted already -- clasimp_ss's, which is built rather
   than stripped -- has its derivations derive from that base from the
   first.  [derive] reaches the stripped simpset only
   when an invocation first forces the base, so one that fails there
   falls back to the replay rather than failing the invocation. *)
val derivations =
  memoUtil.per_thread (fn () => ref ([] : (simpLib.simpset * int ref) list))

fun record_derivation derive ss derived =
  let
    val count =
      case List.find (fn (source, _) => Portable.pointer_eq (source, ss))
             (!(derivations ())) of
          SOME (_, count) => count
        | NONE =>
            let val count = ref 0
            in
              derivations () :=
                (ss, count) ::
                List.take
                  (!(derivations ()),
                   Int.min (31, length (!(derivations ()))));
              count
            end
    val _ = count := !count + 1
    val linarith = linarithLib.linarith_fragment_name
    fun base () =
      let
        val {stripped, ...} =
          working_plain_decision_base (working_simpset_of ss)
      in
        case Lib.total derive stripped of
            NONE => replayed_decision_base derived
          | SOME derived_base =>
            if List.exists (frag_present derived_base)
                 ["ORDER", linarith, read_statements_name]
            then replayed_decision_base derived
            else
              let
                val present = frag_present derived
                val without_solver =
                  simpLib.remove_solver linarithLib.linarith_solver_name
                    derived
              in
                {stripped =
                   simpLib.remove_solver linarithLib.linarith_solver_name
                     derived_base,
                 order = present "ORDER", linarith = present linarith,
                 reads = present read_statements_name,
                 solver =
                   not (Portable.pointer_eq (without_solver, derived))}
              end
      end
  in
    if !count < 2 andalso not (noted_decision_base ss) then ()
    else note_decision_base derived (Susp.delay base)
  end

fun derive_simpset derive ss =
  let val derived = derive ss
  in record_derivation derive ss derived; derived end

(* Isabelle's asm_full_simp_tac simplifies premises mutually and turns the
   mksimps_pairs decomposition of premises into usable rewrites.

   strip=true       decomposes simplified conjunction, existential and
                    implication assumptions, covering that premise view;
   elimvars=false   avoids HOL4's stronger, Isabelle-incompatible
                    substitution and deletion of variable equations;
   droptrues=true   removes premises simplified to T, as implication
                    simplification does;
   oldestfirst=true visits assumptions in their original implication order.

   The extended flags supply mut_impc parity: the conclusion participates
   in the fixpoint and implication-shaped rewrites can rebuild the goal.
   The premises mut_impc is mutual over are the subgoal's, which a
   translated source result states as the antecedents of its conclusion,
   so imp_premises discharges those before the fixpoint; without it a
   goal stating its premises that way reaches the simplifier through the
   implication congruence alone, which offers a premise only the ones
   before it. *)
val asm_full_simp_base : simpLib.simptac_config =
  {strip = true, elimvars = false, droptrues = true, oldestfirst = true}

val asm_full_simp_config : simpLib.xsimptac_config =
  {base = asm_full_simp_base,
   concl_in_fixpoint = true,
   imp_rebuild = true,
   imp_premises = true}

(* Each public tactic application owns one such budget.  Nested
   simplifier passes, including those installed as search wrappers, and
   their nested arithmetic and order proofs all charge it.  FORCE_TAC
   allocates [force_budget] instead, and the _BUDGETED entry points take
   the caller's. *)
val normalization_limit = 1000000
fun normalization_budget () =
  searchBudget.create
    {candidates = NONE, applications = NONE,
     normalization = SOME normalization_limit}

(* The work of one FORCE_TAC call, and that of the search for one goal in
   a reading of AUTO_TAC's that counts only where it closes the goal.  The
   latter is to stop searches that would never end, and AUTO_TAC proves goals
   whose searches look at millions of candidates, which takes a fraction
   of a second.  FORCE_TAC's goals share one allowance, and a failing call
   is to end soon: most of those of the parity corpus spend the
   normalizations, and with 40% more of them they take ten times as
   long.  Its tableau search has an allowance of its own, so that neither
   it nor the classical searches keep the others from their proofs by what
   they spend.  The goals share that one too, in every reading of the
   call's facts, but only what is spent in vain counts: the first goal
   without a proof ends a reading, and a call may split into many goals
   that each need a part of the allowance. *)
val force_limits : searchBudget.limits =
  {candidates = SOME 100000, applications = SOME 10000,
   normalization = SOME 100000}

val tableau_limits : searchBudget.limits =
  {candidates = SOME 1000000, applications = SOME 10000,
   normalization = SOME 100000}
val closing_limits : searchBudget.limits =
  {candidates = SOME 10000000, applications = #applications force_limits,
   normalization = #normalization force_limits}

(* What the tableau may do in one AUTO_TAC call at depths greater than the
   bound AUTO_TAC gives it.  A proof can need more depth than that for the
   order of the assumptions alone: a rule applied to an assumption costs a
   level, also where it does not help, and is not taken back.
     The call earns the allowance by what it has done before, as most
   goals AUTO_TAC leaves have no proof at any depth: all of it with
   [deeper_after] normalizations, a part of it with fewer.  So a candidate
   is allowed for 0.132 normalizations.  A search is allowed the part for
   [deeper_least] normalizations also where less is left, as long as
   [deeper_pool] lasts, which the goals the call leaves open use up.
     Most calls that leave goals open make one such search, and it goes to
   its limit, so [deeper_least] is what they pay for it: 5 ms on a goal of
   a few assumptions, which makes the calls of the parity corpus that leave
   goals open 12% to 14% longer than without the deeper searches.  With 600000
   candidates in place of 220000 they take 31% longer (2026-12-25). *)
val deeper_allowance : searchBudget.usage =
  {candidates = 1000000, applications = 10000, normalization = 100000}
val deeper_after = 132000
val deeper_least = 29040
val deeper_pool : searchBudget.usage =
  {candidates = 1000000, applications = 10000, normalization = 100000}

(* A tactic that allocates the work budget it runs under, where Isabelle's
   methods run without one, fails as any tactic does when the budget is
   spent: spending it is the method failing to find a proof, and a
   caller's TRY or ORELSE goes on.  The _BUDGETED entry points charge the
   caller's budget, and its exhaustion is the caller's to see. *)
fun failing_when_spent name tactic goal ctxt =
  cutting_growth_when_spent (fn e => raise e)
    (fn guard => tactic guard goal ctxt)
  handle searchBudget.LimitReached _ =>
    raise ERR name "work budget spent without a proof"

fun charge_normalization budget () =
  searchBudget.charge budget searchBudget.Normalization

(* Replace the static decision procedures for this tactic invocation by
   copies that charge the invocation's budget and read the given
   context; the simpset itself keeps the static ones.  Without linarith's
   turn (see [then_reading]) the read statements give back what the
   simplifier charges for the terms they turn down. *)
fun budgeted_decisions ctxt budget guard
      ({order, linarith, reads, solver, ...} : decision_base) =
  let
    fun add fragment ss = simpLib.++ (ss, fragment)
    val with_order =
      if order then
        add (orderLib.ORDER_ss_budgeted linarithLib.decides_relation budget)
      else I
    val with_linarith =
      if linarith then
        let val reducer = linarithLib.LINARITH_REDUCER_BUDGETED ctxt budget
        in add (linarithLib.LINARITH_ss_by
                  (if reads then then_reading reducer else reducer)) end
      else if reads then
        add (read_statements_ss
               {last = true,
                declined = fn () =>
                  searchBudget.refund budget searchBudget.Normalization})
      else I
    val with_solver =
      if solver then
        simpLib.add_unsafe_solver
          (linarithLib.linarith_solver_budgeted ctxt budget)
      else I
    fun configure base =
      case #subgoaler (simpLib.traverseconfig_for_ss base) of
          SOME sub =>
            if Portable.pointer_eq (sub, witness_subgoaler) then
              let val use = guard (K NONE) sub in
                if Portable.pointer_eq (use,sub) then base
                else simpLib.set_subgoaler use base
              end
            else base
        | NONE => base
  in configure o with_solver o with_linarith o with_order end

val bound_converses =
  memoUtil.per_thread_function (fn () =>
    make_supplied_converse_cache
      (working_plain_decision_base o working_simpset_of))

fun strip_requirements theorem =
  let
    val theorem = Option.getOpt (markerLib.dest_Req0 theorem,theorem)
  in Option.getOpt (markerLib.dest_ReqD theorem,theorem) end

fun is_requirement theorem =
  Option.isSome (markerLib.dest_Req0 theorem) orelse
  Option.isSome (markerLib.dest_ReqD theorem)

fun is_tactic_control theorem =
  case markerLib.dest_directive theorem of
      SOME markerLib.DNoAsms => true
    | SOME (markerLib.DIgnAsm _) => true
    | SOME (markerLib.DAbbr _) => true
    | SOME (markerLib.DLabel _) => true
    | _ => false

fun is_assumption_control theorem =
  case markerLib.dest_directive theorem of
      SOME markerLib.DNoAsms => true
    | SOME (markerLib.DIgnAsm _) => true
    | _ => false

(* The directives among an invocation's arguments -- [Split] above all --
   build its simpset, a new one for each call, and the engines' caches
   are keyed by the simpset: a call that repeats the last few with the
   same simpset and the same theorems gets the simpset they got, and
   with it their LHS views, instead of preparing a new one in full.
   The cache also returns the rules to install: equal statements can
   have different dependencies and cannot stand in for one another. A
   call with other directives records its simpset as derived from the
   invocation's, so that its decision base is derived too. *)
val prepare_rewrite_arguments =
  let
    fun same (ss, theorems) (ss', theorems') =
      Portable.pointer_eq (ss, ss') andalso
      same_theorems theorems theorems'
    fun prepare (ss, theorems) =
      let
        val prepared as (ambient, _) =
          simpLib.prepare_rewrite_arguments ss theorems
      in
        if Portable.pointer_eq (ambient, ss) then ()
        else
          record_derivation
            (fn ss => #1 (simpLib.prepare_rewrite_arguments ss theorems))
            ss ambient;
        prepared
      end
  in
    Lib.curry
      (memoUtil.per_thread_function (fn () =>
         memoUtil.bounded_memo 4 same prepare))
  end

fun prepare_invocation_rules ss facts arguments =
  let
    (* A bound on a directive is not a counted rewrite. Keep the
       assumption policy separately from any requirement on it. *)
    fun separate (th,(controls,rules)) =
      let
        val plain = markerLib.strip_wrappers th
        val checks = if is_requirement th then th :: controls else controls
      in
        if is_tactic_control plain then (plain :: checks,rules)
        else (checks,strip_requirements th :: rules)
      end
    val (controls,stripped) = List.foldr separate ([],[]) arguments
    (* A rule the witnessed reducer serves is not also made into HOL4's
       rewrites to T (see [witnessed_rules]).  The reducer does not count
       the uses of a rule, so one with a bound on them stays a rewrite. *)
    fun serve theorem =
      if is_bounded theorem then [] else witnessed_rules theorem
    val served = map (fn theorem => (theorem, serve theorem)) stripped
    val witnessed = List.concat (map #2 served)
    fun rewrite theorem =
      if null witnessed orelse not (is_bounded theorem) then theorem
      else refuse_on_trial theorem
    val (ambient,originals) = prepare_rewrite_arguments
      ss (List.mapPartial
            (fn (theorem, []) => SOME (rewrite theorem) | _ => NONE) served)
    val SuppliedRuleBinding data =
      prepare_supplied_rules ambient facts originals
    val rules = SuppliedRuleBinding
      {bundle= #bundle data,pieces= #pieces data,rules= #rules data,
       controls=controls @ #controls data,
       originals= #originals data,counters= #counters data,
       positions= #positions data,witnessed=witnessed,pending= #pending data}
  in (ambient,rules) end

(* Recognise just [x IN A ==> f A = g x]. The orientation is significant:
   native compilation gives rewrites to T for BOTH orientations. Record
   the declaration in the existing inventory, not as a proof source. *)
fun member_equation th =
  let
    fun strip tm = if boolSyntax.is_forall tm then body (rand tm) else tm
    val body = strip (strip (concl th))
  in
    boolSyntax.is_imp_only body andalso
    pred_setSyntax.is_in (rand (rator body)) andalso
    let
      val (x,a) = pred_setSyntax.dest_in (rand (rator body))
      val (l,r) = boolSyntax.dest_eq (rand body)
    in
      is_var x andalso is_var a andalso
      is_const (rator l) andalso aconv a (rand l) andalso
      is_const (rator r) andalso aconv x (rand r) andalso
      not (same_const (rator l) (rator r)) andalso
      HOLset.isEmpty (Thm.hypset th)
    end
  end handle HOL_ERR _ => false

(* Whether the simpset itself has a rewrite whose uses are counted: a pass
   that is made again would find them used up. *)
val rewrite_inventory =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
      (fn ss =>
         let
           exception Counted
           fun check (item as (_,th),found) =
             if is_bounded th then raise Counted
             else if member_equation th then item::found else found
           fun inspect [] known found = (false,known,found)
             | inspect (fragment::rest) known found =
                 let val data = simpLib.dest_ssfrag fragment
                 in inspect rest
                      (known andalso familiar_filter fragment (#filter data))
                      (List.foldl check found (#rewrs data))
                 end
         in inspect (simpLib.ssfrags_of ss) true []
            handle Counted => (true,false,[]) end))

fun simpset_counts_uses ss = #1 (rewrite_inventory ss)

fun prepare_bound_rules own_budget level (plain,runtime) budget ambient
      (rules as SuppliedRuleBinding {counters,pending,...}) =
  let
    val early =
      bound_converses (charge_normalization budget) ambient rules
    val root = ref (NONE : root_turn option)
    fun mark () =
      let
        val take_back = searchBudget.checkpoint budget
        val held = Option.map (fn {paid,...} => (paid,!paid)) (!root)
        val saved = !pending
        val uses = map (fn counter => (counter,!counter)) counters
      in
        fn () =>
          (take_back ();
           Option.app (fn (paid,was) => paid := was) held;
           pending := saved;
           List.app (fn (counter,left) => counter := left) uses)
      end
    fun within_share run =
      witnessed_allowance budget witnessed_share witnessed_share run
    val (counted,familiar,declared) = rewrite_inventory ambient
    (* Extending a simpset calls addcontext even on an empty fragment.
       Do not re-prime opaque reducers, or replay a counted setting. *)
    val installed =
      if not (null declared) andalso familiar andalso
         unbounded_rewrites ambient andalso
         transparent_base (#stripped (supplied_converse_decisions early))
      then declared else []
    val checkpoint =
      if counted then NONE
      else SOME {budget = budget, mark = mark, within_share = within_share}
    val _ =
      trace_suspended_converses level (supplied_converse_suspended early)
    val working = working_simpset_of ambient
  in make_bound_simplification
       {own_budget=own_budget,budget=budget,checkpoint=checkpoint,
        familiar=familiar,root=root,plain_runtime=plain,installed=installed}
       runtime
       (fn () => working_view_table working) early end

fun prepare_bound_simplification own_budget level runtime budget ss facts
      arguments =
  let val (ambient,rules) = prepare_invocation_rules ss facts arguments
  in prepare_bound_rules own_budget level runtime budget ambient rules end

(* A generic callback can pass its simpset to a CS tactic and discard its
   theorem list. Keep compiled supplied origins and facts scoped to that
   callback application, rather than reclassifying them as ambient rules. *)
type callback_binding =
  {simpset : simpLib.simpset,ambient : simpLib.simpset,
   rules : supplied_rule_binding,environment : clasetFacts.environment,
   base_cs : clasetLib.claset,controls : thm list,
   reserved : unit -> bool,
   active : (searchBudget.budget * bound_simplification) option ref}

val callback_bindings =
  memoUtil.per_thread (fn () => ref ([] : callback_binding list))

fun callback_binding_for ss = List.find
  (fn binding => Portable.pointer_eq (ss,#simpset binding))
  (!(callback_bindings ()))

fun with_callback_binding binding action =
  let val bindings = callback_bindings ()
  in Portable.with_flag (bindings, binding :: !bindings) action () end

(* Where the two sides are sets -- functions into bool -- the pointwise
   reading is membership and not application.  Every set and list fact
   HOL4 states is headed by [IN]: [MEM x l] is [x IN set l] itself, and
   [x IN s] is an application of [IN] rather than the application [s x]
   that FUN_EQ_THM produces.  Left applied, a set equation meets only
   what unfolds on its own -- an intersection is a comprehension
   underneath and reaches the membership reading anyway, while [set l]
   is opaque and stays as it is.  Isabelle needs no such step: its
   [set_eq_iff] is the membership reading outright. *)
val membership_extensionality =
      prove
    (``!(left : 'a -> bool) right.
         (left = right) <=>
         !element. element IN left <=> element IN right``,
     Tactical.EVERY
       [Rewrite.REWRITE_TAC [boolTheory.IN_DEF, boolTheory.FUN_EQ_THM],
        Tactic.BETA_TAC,
        Rewrite.REWRITE_TAC []])

(* Whether a rewrite states a reading of an equation between functions
   (see [extensional_normalize]). *)
fun equation_reading term =
  let
    val (equation, _) = boolSyntax.dest_eq term
    val (equated, _) = boolSyntax.dest_eq equation
  in
    Lib.can Type.dom_rng (Term.type_of equated)
  end
  handle HOL_ERR _ => false

fun states_a_reading theorem =
  equation_reading (Thm.concl (Drule.SPEC_ALL theorem))
  handle HOL_ERR _ => false

fun may_state_a_reading theorem =
  let
    fun strip term =
      if boolSyntax.is_forall term then snd (boolSyntax.strip_forall term)
      else term
    fun inspect term =
      if boolSyntax.is_conj term then
        let val (left, right) = boolSyntax.dest_conj term
        in inspect left orelse inspect right end
      else equation_reading (strip term)
  in
    (* Mirror SPEC_ALL followed by CONJUNCTS. A quantifier at a leaf
       can expose an equation, but does not expose more conjuncts. *)
    inspect (strip (Thm.concl theorem))
  end

(* The rewrites that may state a reading, in the inventory's order.
   Fragment declarations omit aliases and may include rules the compiler
   discarded, so the active inventory the simplifier was given is read. *)
val reading_rewrites_of_sources =
  memoized_source_fold
    (fn (theorem, found) =>
       if may_state_a_reading theorem then theorem :: found else found)
    []

(* A rewrite states a fact about a head on the membership when its own
   left-hand side is a membership at that head: [MEM x l] is
   [x IN set l], [IN_IMAGE] and [IN_INTER] are the same shape, and
   [NOT_IN_EMPTY] is that shape negated.  The heads so collected are what
   the invocation states on the membership and nothing else is. *)
val membership_heads_of_sources =
  let
    (* Opening a binder can rename its variables but cannot change
       whether the inspected head is a constant. *)
    fun body term =
      if boolSyntax.is_forall term then #2 (boolSyntax.strip_forall term)
      else term
    fun head_of term =
      let
        val (_, set) = pred_setSyntax.dest_in term
        val (head, _) = boolSyntax.strip_comb set
      in
        if Term.is_const head then SOME (Term.dest_thy_const head) else NONE
      end
      handle HOL_ERR _ => NONE
    fun record (term, heads) =
      case head_of term of
          SOME {Thy, Name, ...} => Binaryset.add (heads, (Thy, Name))
        | NONE => heads
    fun record_reading (term, heads) =
      record (rewritten_term term, heads) handle HOL_ERR _ => heads
    fun readings term =
      boolSyntax.strip_conj (body term) handle HOL_ERR _ => [term]
    fun scan (theorem, heads) =
      let val term = Thm.concl theorem
      in
        case Lib.total boolSyntax.dest_eq term of
            SOME (left, _) => record (left, heads)
          | NONE => List.foldl record_reading heads (readings term)
      end
  in
    memoized_source_fold scan
      (Binaryset.empty (Lib.pair_compare (String.compare, String.compare)))
  end

fun extensional_inventory ss =
  let
    val readings = Susp.delay (fn () =>
      reading_rewrites_of_sources (#1 (simpLib.rewrite_sources ss [])))
    val heads = Susp.delay (fn () =>
      membership_heads_of_sources (#1 (simpLib.rewrite_sources ss [])))
  in
    {readings=readings,heads=heads}
  end

(* Which of the two readings an equation is given is decided by its
   sides.  A side headed by a constant HOL4 states facts about on the
   membership -- [set l], an image, an intersection -- is read there;
   where neither side is, there is no such fact to meet, and the applied
   reading is the one the goal's own context is in.  The source's
   [Collect_cong] is that case: it arrives with an applied premise about
   a predicate variable, and reading its conclusion as a membership puts
   the two out of each other's reach.  So is a constant-headed side that
   is a predicate short of an argument and no set -- [IS_NONE], a
   translated [source_superset] -- whose every fact is stated applied:
   read as a membership it meets none of them, and no rewrite brings the
   two readings back together. *)
fun membership_reading heads term =
  let
    fun head_constant side =
      Lib.total (Term.dest_thy_const o fst o boolSyntax.strip_comb) side
    fun stated_on_membership side =
      case head_constant side of
          SOME {Thy, Name, ...} =>
            Binaryset.member (Susp.force heads, (Thy, Name))
        | NONE => false
    fun both_sides (left, right) =
      snd (Type.dom_rng (Term.type_of left)) = Type.bool andalso
      (stated_on_membership left orelse stated_on_membership right)
  in
    Lib.can (Lib.assert both_sides o boolSyntax.dest_eq) term
  end

fun extensional_rule heads term =
  if membership_reading heads term then membership_extensionality
  else boolTheory.FUN_EQ_THM

(* Whether the engine's default takes an equation as a membership, for a
   method built from HOL4's simplifier directly -- the parity corpus
   builds its recipes that way -- to make the same decision about its own
   set-equality pass.  The closure collects the heads once, when an
   equation first needs them. *)
fun reads_as_membership ss =
  membership_reading (#heads (extensional_inventory ss))

(* An equation between two functions is decided pointwise.  The source
   states its laws at the function level -- [f ^^ 0 = id],
   [set (filter P xs) = {x : set xs. P x}] -- where HOL4 states the same
   facts applied to an argument, so a goal that has reached the function
   level cannot meet the rule that settles it: the rewrite and the goal
   are the same fact at different arities.  Isabelle needs no step for
   this, its statements being already where its goals are; where a goal
   does reach it, [ext] is an introduction rule there.

   The equation is looked for under the goal's leading quantifiers and
   implications, which is where simplification leaves it, and taking it
   pointwise strips one arrow, so the step applies finitely often. *)
fun conclusion_conv conv term =
  if boolSyntax.is_forall term then
    Conv.QUANT_CONV (conclusion_conv conv) term
  else if boolSyntax.is_imp_only term then
    Conv.RAND_CONV (conclusion_conv conv) term
  else conv term

fun pointwise_conv heads =
  conclusion_conv
    (fn term => Conv.REWR_CONV (extensional_rule heads term) term)

fun pointwise heads = Tactic.CONV_TAC (pointwise_conv heads)

fun pointwise_with charge heads goal =
  (charge (); pointwise heads goal)

(* The step is terminal: it runs on what simplification could not close,
   so no goal that already closes takes a different route.  Where
   simplification reports nothing to do the step still applies if the
   conclusion is a function equation -- that is the case it exists for
   -- and where neither applies the composite fails.

   It belongs to a method, not to a step of one.  [extensional_normalize]
   below already puts a goal that arrives as a function equation into
   pointwise form before the search tactics start; what is left to this
   one is the equation that only appears once simplification has run,
   and asking for it again at every node of the classical cascade would
   pay for a whole simplification at each.  The safe cascade does not
   take it at all: Isabelle's [ext] is an introduction rule and not a
   safe one, and a safe step that rewrote every function equation would
   change what SAFE_TAC leaves.

   [first] is the simplification that has to apply, before or after the
   first pointwise step, for the composite to apply where no pointwise
   step does; [simplify] is the one after the later steps. *)
fun extensionality_with charge heads {first, after_pointwise, simplify} =
  let
    fun pointwise_then simplification =
      Tactical.THEN (pointwise_with charge heads, simplification)
  in
    Tactical.THEN
      (Tactical.ORELSE (first, pointwise_then after_pointwise),
       Tactical.REPEAT (pointwise_then (Tactical.TRY simplify)))
  end

fun with_extensionality_with charge heads simplify =
  extensionality_with charge heads
    {first = simplify, after_pointwise = Tactical.TRY simplify,
     simplify = simplify}

fun with_extensionality ss simplify =
  with_extensionality_with (fn () => ())
    (#heads (extensional_inventory ss)) simplify

(* Isabelle reads an ordered rewrite by its schematic variables.  Stated
   with them a rule is permutative, and the simplifier applies it only in
   the direction its term order takes downwards; the same rule
   instantiated at the goal's own fixed terms has no schematic variable
   left, is not permutative, and rewrites left to right.  That is how
   [force] closes a goal whose supplied fact commutes an operation: its
   search instantiates the fact at the goal's terms, and the simplifier
   it runs before each unsafe step reads the instance as an ordinary
   rewrite.

   HOL4 has no Free/Var distinction in a term, but it has one in a
   theorem: a variable free in a theorem's hypotheses is a local constant
   to matching, which is what [HO_PART_MATCH] computes its [lconsts]
   from.  So an instance is made rigid the way Isabelle's search makes
   one: the rule's conditions are discharged from the goal's own
   assumptions, and the terms those assumptions speak of can no longer be
   matched away.  A rule with nothing to discharge yields nothing here,
   which is right -- Isabelle refuses an uninstantiated permutative rule
   just as HOL4 does, and the parity gap is only about the instance a
   condition pins down.

   What the ordering guard sees is still a permutation, so the instance
   goes in *bounded*, which is that guard's own escape: bounded once per
   occurrence of the redex, since the rewrite removes the left-hand side
   it fires on and nothing else can reach it.  Every hypothesis of an
   instance is one of the goal's assumptions, so a proof that uses it
   still answers the goal it was read from.

   Isabelle's search makes the instance in one branch, by an unsafe step
   its other branches never take, and its simplifier reads the fact
   schematically everywhere else.  An instance read off the goal reaches
   every branch alike, so a one-shot simplification takes it only where
   it closes the goal it is read from or where the commuted redex makes
   the goal meet its context (see [commuting_meets]), and otherwise
   simplifies the goal as Isabelle's leaves it: commuted in a goal that
   closes without the commutation, the redex would no longer be the one
   the rest of the context speaks of.  A search's unsafe simplification
   step offers the commuted goal where its unsafe steps run out, as
   Isabelle's search makes the instance by one of those steps, and auto,
   whose search is too shallow to reach it there, takes the instance
   where its method makes no progress without it. *)
local
  fun permutative_left statement =
    let
      val (_, equation) = boolSyntax.strip_imp statement
      val (left, right) = boolSyntax.dest_eq equation
    in
      if Cond_rewr.is_var_perm (left, right) then SOME left else NONE
    end
    handle HOL_ERR _ => NONE

  fun permutative_equation theorem =
    let val specialised = Drule.SPEC_ALL theorem
    in
      case permutative_left (Thm.concl specialised) of
          SOME left => SOME (specialised, #1 (boolSyntax.strip_comb left))
        | NONE => NONE
    end

  fun redexes head terms =
    let
      val matches_head =
        if is_const head then
          fn candidate => is_const candidate andalso same_const head candidate
        else aconv head

      (* Reuse the operator's head for every application on its spine.
         Visiting the argument first and prepending each match gives the
         reverse of find_terms' result for one term. *)
      fun visit term found =
        case dest_term term of
            COMB (operator, operand) =>
              let
                val (_, found) = visit operand found
                val (candidate, found) = visit operator found
              in
                (candidate, if matches_head candidate then term :: found
                            else found)
              end
          | LAMB (_, body) => (term, #2 (visit body found))
          | _ => (term, found)

      fun count (term, (counts, entries)) =
        case Redblackmap.peek (counts, term) of
            SOME n => (n := !n + 1; (counts, entries))
          | NONE =>
              let val n = ref 1
              in (Redblackmap.insert (counts, term, n), (term, n) :: entries)
              end
      val (_, entries) =
        (* Count in the same order as a right fold over find_terms'
           concatenated results, retaining the same representatives. *)
        List.foldr (fn (term, state) =>
          List.foldl count state (#2 (visit term [])))
          (Redblackmap.mkDict Term.compare, []) terms
    in
      map (fn (term, n) => (term, !n)) entries
    end

  fun discharge find_condition matched =
    let
      val (conditions, _) = boolSyntax.strip_imp (Thm.concl matched)
      fun step (condition, theorem) =
        case find_condition condition of
            SOME fact => Thm.MP theorem fact
          | NONE => raise ERR "permutation_instances" "condition not assumed"
    in
      List.foldl step matched conditions
    end

  fun instance find_condition specialised match_redex (redex, occurrences) =
    let
      val matched = match_redex redex
      val rewrite = discharge find_condition matched
      val (left, right) = boolSyntax.dest_eq (Thm.concl rewrite)
    in
      if HOLset.equal (Thm.hypset matched, Thm.hypset specialised) andalso
         not (aconv left right) andalso
         Cond_rewr.ac_term_ord (left, right) <> GREATER andalso
         HOLset.isSubset (FVL [left] empty_tmset, Thm.hyp_frees rewrite)
      then SOME (BoundedRewrites.Ntimes rewrite occurrences)
      else NONE
    end
    handle HOL_ERR _ => NONE
in
  fun states_permutation statement =
    Option.isSome (permutative_left (#2 (boolSyntax.strip_forall statement)))

  fun permutation_instances theorems (assumptions, conclusion) =
    let
      (* Goals with few distinct conditions need only the lookup results.
         After repeated misses, index the available proofs once. *)
      val recent_conditions = ref (Redblackmap.mkDict Term.compare)
      val condition_index = ref NONE
      fun find_condition condition =
        case !condition_index of
            SOME index => Redblackmap.peek (index, condition)
          | NONE =>
              case Redblackmap.peek (!recent_conditions, condition) of
                  SOME result => result
                | NONE =>
                    if Redblackmap.numItems (!recent_conditions) < 16 then
                      let
                        val result =
                          List.find
                            (fn fact => aconv (Thm.concl fact) condition)
                            theorems
                      in
                        recent_conditions :=
                          Redblackmap.insert
                            (!recent_conditions, condition, result);
                        result
                      end
                    else
                      let
                        (* The first proof wins when conclusions coincide. *)
                        val index =
                          List.foldr
                            (fn (fact, table) =>
                              Redblackmap.insert (table, Thm.concl fact, fact))
                            (Redblackmap.mkDict Term.compare) theorems
                      in
                        condition_index := SOME index;
                        Redblackmap.peek (index, condition)
                      end
      val redex_cache = ref (Redblackmap.mkDict Term.compare)
      val constant_redex_cache = ref (Redblackmap.mkDict KernelSig.id_compare)
      fun cached_redexes cache key head =
        case Redblackmap.peek (!cache, key) of
            SOME found => found
          | NONE =>
              let
                val found = redexes head (conclusion :: assumptions)
              in
                cache := Redblackmap.insert (!cache, key, found);
                found
              end
      fun goal_redexes head =
        (* Redex discovery uses same_const, independently of the type. *)
        if is_const head then
          cached_redexes constant_redex_cache (#Name (dest_thy_constid head))
            head
        else cached_redexes redex_cache head head
      fun instances theorem =
        case permutative_equation theorem of
            NONE => []
          | SOME (specialised, head) =>
              (case goal_redexes head of
                   [] => []
                 | redexes =>
                     (let
                        val match_redex = Drule.PART_MATCH
                          (boolSyntax.lhs o snd o boolSyntax.strip_imp)
                          specialised
                      in
                        List.mapPartial
                          (instance find_condition specialised match_redex)
                          redexes
                      end
                      handle HOL_ERR _ => []))
      (* Two facts can give the same instance; it is offered once. *)
      fun distinct [] = []
        | distinct (instance :: rest) =
            instance ::
            distinct
              (List.filter
                 (fn other => not (aconv (concl other) (concl instance)))
                 rest)
    in
      distinct (List.concat (map instances theorems))
    end
end

(* The instances are read off the goal the step is handed, before
   ambient simplification has simplified it: an assumption that states a
   permutation is its own decreasing rewrite, so the pass that reads the
   goal's own equations turns it into T and drops it. *)
datatype instance_use = ClosingInstances | CommutedInstances

(* Whether commuting the instances' redexes makes a conclusion atom of
   the goal meet its context where it did not as written: unify with an
   atom an assumption states, or with the conclusion of an implication an
   assumption states whose premises, so instantiated, unify with atoms
   assumptions state.  The variables an atom quantifies and those the
   search has yet to choose are the unknowns.  Or whether it makes an atom
   an equation of a term with itself, which settles it.  A redex two
   instances commute differently is commuted each way in turn.  This
   reads the terms only; it simplifies nothing. *)
fun commuting_meets instances (assumptions, conclusion) =
  let
    fun add (redex, commuted) [] = [(redex, [commuted])]
      | add (redex, commuted) ((group as (other, forms)) :: groups) =
          if aconv redex other then (other, commuted :: forms) :: groups
          else group :: add (redex, commuted) groups
    val commutations =
      List.foldr
        (fn (instance, groups) => add (dest_eq (concl instance)) groups)
        [] instances
    fun exists_commutation holds chosen [] = holds (Term.subst chosen)
      | exists_commutation holds chosen ((redex, forms) :: groups) =
          List.exists
            (fn form =>
               exists_commutation holds ((redex |-> form) :: chosen) groups)
            forms
    fun connected tm =
      SOME (boolSyntax.dest_conj tm)
      handle HOL_ERR _ =>
        (SOME (boolSyntax.dest_disj tm) handle HOL_ERR _ => NONE)
    (* The atoms of [tm] with the premises they are stated under. *)
    fun atoms bound premises tm =
      case Lib.total boolSyntax.dest_forall tm of
          SOME (v, body) => atoms (v :: bound) premises body
        | NONE =>
          case Lib.total boolSyntax.dest_exists tm of
              SOME (v, body) => atoms (v :: bound) premises body
            | NONE =>
              case Lib.total boolSyntax.dest_neg tm of
                  SOME body => atoms bound premises body
                | NONE =>
                  case connected tm of
                      SOME (left, right) =>
                        atoms bound premises left @
                        atoms bound premises right
                    | NONE =>
                      case Lib.total boolSyntax.dest_imp_only tm of
                          SOME (antecedent, consequent) =>
                            atoms bound
                              (boolSyntax.strip_conj antecedent @ premises)
                              consequent
                        | NONE =>
                            let
                              val fresh = map (genvar o type_of) bound
                              val rename =
                                Term.subst (ListPair.map op|-> (bound, fresh))
                              val metas =
                                List.filter clasetMeta.is_meta
                                  (free_varsl (tm :: premises))
                            in
                              [{unknowns = fresh @ metas, atom = rename tm,
                                premises = map rename premises}]
                            end
    fun unifier unknowns left right =
      SOME (Unify.simp_unify_terms
              (op_set_diff aconv (free_varsl [left, right]) unknowns)
              left right)
      handle HOL_ERR _ => NONE
    fun instantiate env tm =
      let val tm' = Term.subst env tm
      in if aconv tm tm' then tm else instantiate env tm' end
    fun meet facts commute_all goal_atom {unknowns, atom, premises} =
      let
        val {unknowns = goal_unknowns, atom = goal_term, ...} = goal_atom
        val all_unknowns = goal_unknowns @ unknowns
      in
        case unifier all_unknowns (commute_all goal_term)
               (commute_all atom) of
            NONE => false
          | SOME env =>
              List.all
                (fn premise =>
                   List.exists
                     (fn {unknowns = fact_unknowns, atom = fact, ...} =>
                        Option.isSome
                          (unifier (all_unknowns @ fact_unknowns)
                             (instantiate env (commute_all premise))
                             (commute_all fact)))
                     facts)
                premises
      end
    val goal_atoms = atoms [] [] conclusion
    val context_atoms = List.concat (map (atoms [] []) assumptions)
    val facts = List.filter (null o #premises) context_atoms
    fun settled commute {atom, ...} =
      case Lib.total boolSyntax.dest_eq (commute atom) of
          SOME (left, right) => aconv left right
        | NONE => false
    fun meets commute =
      List.exists (settled commute) (goal_atoms @ facts) orelse
      List.exists
        (fn goal_atom =>
           List.exists
             (fn context_atom =>
                meet facts commute goal_atom context_atom andalso
                not (meet facts I goal_atom context_atom))
             context_atoms)
        goal_atoms
  in
    exists_commutation meets [] commutations
  end

(* [primary]'s result, unless it leaves open a goal [alternative] closes.
   An alternative that fails closes nothing.  A spent budget is the
   caller's to see. *)
fun unless_closed_by alternative primary goal ctxt =
  let
    fun closing otherwise =
      case (SOME (alternative goal ctxt) handle HOL_ERR _ => NONE) of
          SOME (closed as ([], _)) => closed
        | _ => otherwise ()
  in
    (case primary goal ctxt of
         closed as ([], _) => closed
       | left => closing (fn () => left))
    handle e as HOL_ERR _ => closing (fn () => raise e)
  end

(* Most goals state no permutation, which their terms show without the
   theorems [ASSUM_LIST] would make. *)
fun assumed_permutations tactic (goal as (assumptions, _)) =
  if List.exists states_permutation assumptions then
    Tactical.ASSUM_LIST tactic goal
  else tactic [] goal

fun with_permutation_instances_controlled use controls step simp_args =
  (if null controls then assumed_permutations
   else markerLib.process_taclist_then {arg=controls})
    (fn theorems =>
       fn goal => fn ctxt =>
         case (use, permutation_instances theorems goal) of
             (ClosingInstances, []) => step simp_args goal ctxt
           | (CommutedInstances, []) =>
               raise ERR "with_permutation_instances" "no commuting instance"
           | (ClosingInstances, instances) =>
               let
                 fun instantiated goal ctxt =
                   let val result = step (simp_args @ instances) goal ctxt
                   in
                     if null (#1 result) then
                       traceUtil.trace (traceUtil.level_of tracer ctxt) 2
                         (fn () =>
                            "permutation instances: " ^
                            String.concatWith ", "
                              (map (Parse.term_to_string o Thm.concl)
                                 instances))
                     else ();
                     result
                   end
               in
                 if commuting_meets instances goal then
                   instantiated goal ctxt
                 else
                   unless_closed_by instantiated (step simp_args) goal ctxt
               end
           | (CommutedInstances, instances) =>
               (* The closing use has answered a goal the commuted one
                  closes. *)
               (case step (simp_args @ instances) goal ctxt of
                    ([], _) =>
                      raise ERR "with_permutation_instances"
                        "the closing simplification has taken the instances"
                  | commuted => commuted))

(* Isabelle's simplifier reduces a redex before it goes inside it
   (Raw_Simplifier's subc), where the child-first traversal reaches the
   abstraction's body first: in [(\f k. f k <> NONE) (m ++ n)] it would
   read [f k <> NONE] while [f] is bound, and no rule about [m ++ n]
   would meet the body after.  Where the simpset reduces redexes at all
   -- [bool_ss]'s BETA_CONV -- a goal reaches the traversal with its
   redexes reduced.  The fold reads the term as it is stored: whether it
   is an abstraction, and whether it holds a redex. *)
fun checks_redex visit =
  #2 o
  raw_fold
    {atom = fn p => fn _ => (visit p; (false, false)),
     bv = fn p => fn _ => (visit p; (false, false)),
     comb = fn _ => fn (operator_abstraction, in_operator) =>
              fn (_, in_operand) =>
                (false, operator_abstraction orelse in_operator orelse
                        in_operand),
     abs = fn _ => fn _ => fn (_, in_body) => (true, in_body)} 0

val holds_redex = checks_redex (fn _ => ())

(* raw_fold can force an entire suspended substitution before visiting
   its first atom. Never use a fresh fold to find out if a term fits.
   Observe only the mandatory beta pass, and require every original
   formula to have been scanned. Count expanded leaves, including
   binder names. One comparison candidate can cover two such leaves. *)
fun inspected_redexes NONE _ = holds_redex
  | inspected_redexes (SOME {input=(given,target),paid,scanned}) (asl,w) =
      if not (!paid) orelse !scanned orelse
         not (Portable.pointer_eq (w,target)) then holds_redex
      else
        let
          val pending = ref (given,asl)
          val room = ref (2 * witnessed_share)
          fun visit _ = if !room < 0 then () else room := !room - 1
          val check = checks_redex visit
          fun holds t =
            let val found = check t
            in
              (* A short-circuit in the assumption scan must not count
                 as a completed scan, even if the conclusion is shared. *)
              case !pending of
                  ([],[]) => scanned := (!room >= 0)
                | (h::hs,_::ts) =>
                    if Portable.pointer_eq (t,h) then pending := (hs,ts)
                    else room := ~1
                | _ => room := ~1;
              found
            end
        in holds end

fun formulas_reduced holds conversion (goal as (assumptions, conclusion)) =
  let
    val in_assumptions = List.exists holds assumptions
    val in_conclusion = holds conclusion
  in
    if in_assumptions orelse in_conclusion then
      let val reduce = Conv.QCONV (conversion goal)
      in
        Tactical.THEN
          (if in_assumptions then
             Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE reduce)
           else Tactical.ALL_TAC,
           if in_conclusion then Tactic.CONV_TAC reduce
           else Tactical.ALL_TAC) goal
      end
    else Tactical.ALL_TAC goal
  end

fun redexes_reduced viewed
      (state as BoundSimplification {flags,root,...}) =
  if #beta (flags viewed) then
    Tactical.THEN
      ((fn goal => formulas_reduced (inspected_redexes (!root) goal)
         (fn _ => Conv.REDEPTH_CONV Thm.BETA_CONV) goal),
       formulas_reduced (#written_out o pair_readings)
         (fn goal =>
            pair_reduction (bound_pair_rewrites viewed state) goal))
  else Tactical.ALL_TAC

fun unmentioned_in _ [] = []
  | unmentioned_in (asl, w) hypotheses =
      op_set_diff aconv (free_varsl hypotheses) (free_varsl (w :: asl))

(* Whether the step named a variable it introduced like one of those given:
   its validation then has no proof for theorems with a hypothesis about
   them. *)
fun introduces variables ((goals, validation) : goal list * validation) =
  let
    val about =
      list_mk_comb
        (genvar (boolSyntax.list_mk_fun (map type_of variables, bool)),
         variables)
    fun with_hypothesis (asl, w) =
      Thm.mk_oracle_thm "ValidityCheck" (about :: asl, w)
  in
    (ignore (validation (map with_hypothesis goals)); false)
    handle HOL_ERR _ => true
  end

(* The step's result with the given variables it introduced renamed, in all
   the goals alike.  A theorem for such a goal may have a hypothesis about a
   variable called as the introduced one was: that variable makes way until
   the validation has discharged the introduced one. *)
fun renamed taken variables ((goals, validation) : goal list * validation) =
  let
    val (_, new) =
      Lib.foldl_map
        (fn (taken, variable) =>
            let val new = variant taken variable in (new :: taken, new) end)
        (Term.all_varsl (taken @ List.concat (map (op :: o Lib.swap) goals)),
         variables)
    val apart = map (genvar o type_of) variables
    fun replacing old = map (op |->) o Lib.zip old
    val rename = Term.subst (replacing variables new)
    val restore =
      Thm.INST (replacing variables apart @ replacing new variables)
  in
    (map (fn (asl, w) => (map rename asl, rename w)) goals,
     Thm.INST (replacing apart variables) o validation o map restore)
  end

(* The tactic, with the names of the given variables avoided.  The goal
   gets an assumption that has them and says nothing: a new variable
   applied to variables so called, which the theorem has true for any
   arguments.  Their type is a new one, as a theorem may rewrite one of the
   variables themselves.  NONE where a rewrite of the goal's whole
   implication has taken the assumption in. *)
fun avoiding variables (tactic : tactic) (asl, w) ctxt =
  let
    val new_type = Type.gen_tyvar ()
    val named =
      map (fn variable => mk_var (fst (dest_var variable), new_type))
        variables
    val names = genvar (boolSyntax.list_mk_fun (map type_of named, bool))
    fun has_names asm = aconv (fst (strip_comb asm)) names
    fun without_names (asl, w) = (List.filter (not o has_names) asl, w)
    fun discharged theorem =
      let
        val says_nothing = list_mk_abs (named, boolSyntax.T)
        val true_of_them =
          Drule.EQT_ELIM
            (Drule.LIST_BETA_CONV (list_mk_comb (says_nothing, named)))
      in
        Drule.PROVE_HYP true_of_them
          (Thm.INST [names |-> says_nothing] theorem)
      end
    val (goals, validation) =
      tactic (asl @ [list_mk_comb (names, named)], w) ctxt
    val goals = map without_names goals
  in
    if List.exists (fn (asl, w) => List.exists (free_in names) (w :: asl))
         goals
    then NONE
    else SOME (goals, discharged o validation)
  end

(* The simplifier names a variable it introduces, a member of a set that is
   not empty say, apart from the goal it is given.  The hypotheses of the
   invocation's theorems may fix a variable that the goal does not mention,
   or no longer does.  Such a hypothesis would then speak of the introduced
   variable, and the step that discharges it have no proof.  The variable
   is then renamed in what the step has left.  Only where the step itself
   has used a theorem with such a hypothesis beside the variable it
   introduced is that not enough, and the step done again with the names
   avoided. *)
fun apart_from_hypotheses (tactic : tactic) (goal as (asl, w)) ctxt =
  let val result = tactic goal ctxt
  in
    case unmentioned_in goal
           (Context.Data.get clasetLib.assumed_hypotheses ctxt) of
        [] => result
      | unmentioned =>
          if introduces unmentioned result then
            let
              val clashing =
                List.filter (fn variable => introduces [variable] result)
                  unmentioned
              val apart = renamed (w :: asl @ unmentioned) clashing result
            in
              if introduces unmentioned apart then
                Option.getOpt (avoiding unmentioned tactic goal ctxt, result)
              else apart
            end
          else result
  end

(* The offset checks look for applications. Avoid asking the destructor
   about every leaf and raising a search failure there as well. *)
fun has_application test term =
  if is_comb term then
    test term orelse has_application test (rator term) orelse
    has_application test (rand term)
  else is_abs term andalso has_application test (body term)

(* The simplifier retains ignored assumptions in the residual goal.
   A closing step can use only the assumptions selected for rewriting. *)
fun from_selected [] close (goal as (asl,_)) ctxt = close asl goal ctxt
  | from_selected controls close goal ctxt =
      markerLib.process_taclist_then_bind {arg = controls}
        (fn _ => fn _ => fn given => close (map concl given)) goal ctxt

(* [SUC (SUC (SUC t))] and [t + 3] can still be the same argument
   after simplification. Compare in the simpset of just the sum laws:
   no supplied rewrite gets another use, nor can one undo the gathering.
   Keep the answer only if it closes the goal. *)
fun close_sums policy ss controls (goal as (asl, w)) ctxt =
  let
    fun shifted tm =
      if numSyntax.is_suc tm then
        let val t = rand tm
        in numSyntax.is_plus t orelse
           (numSyntax.is_suc t andalso numSyntax.is_suc (rand t))
        end
      else false
    fun has test = List.exists (has_application test) (w :: asl)
  in
    if has shifted andalso has numSyntax.is_plus andalso
       frag_present ss "SUCCESSOR" then
      let
        val normalize = Conv.QCONV
          (simpLib.SIMP_CONV_CHILD_FIRST policy combined_sums [])
        val equality = normalize w
        val target = boolSyntax.rhs (concl equality)
        fun close th =
          Tactic.ACCEPT_TAC (Thm.EQ_MP (Thm.SYM equality) th) goal ctxt
        fun matching [] = Tactical.ALL_TAC goal ctxt
          | matching (a :: rest) =
              let val th = normalize a
              in
                if aconv (boolSyntax.rhs (concl th)) target then
                  close (Thm.EQ_MP th (Thm.ASSUME a))
                else matching rest
              end
      in
        if boolSyntax.is_eq target andalso
           aconv (boolSyntax.lhs target) (boolSyntax.rhs target) then
          close (Thm.REFL (boolSyntax.lhs target))
        else from_selected controls (fn given => fn _ => fn _ =>
               matching given) goal ctxt
      end
    else Tactical.ALL_TAC goal ctxt
  end

fun in_branch charge asl tm =
  List.exists (fn h => (charge (); aconv h tm)) asl

fun local_support charge context theorem =
  let fun absent h = (charge (); not (in_branch charge context h))
  in not (isSome (HOLset.find absent (Thm.hypset theorem))) end

(* An assumption names a possible instance, not a proof. Keep the guard
   for the native solver, with its live stack, safe mode and context.
   Never guess between two different matches or search for a witness
   under a connective. *)
fun member_views budget declared sources facts =
  let
    val {candidate,normalization,...} = searchBudget.charger budget
    fun scan () = (candidate (); normalization ())
    fun first {Thy,Name} = {Thy=Thy,Name=Name ^ ".1"}
    exception Ambiguous
    fun unique guard =
      let
        fun check (fact,found) =
          (scan ();
           case SOME (Term.match_term guard fact) handle HOL_ERR _ => NONE of
               NONE => found
             | SOME subst =>
                 case found of
                     NONE => SOME (fact,subst)
                   | SOME (other,_) =>
                       if aconv fact other then found else raise Ambiguous)
      in List.foldl check NONE facts handle Ambiguous => NONE end
    fun index ((name,th),table) =
      let
        val _ = scan ()
        val statement = concl (Drule.SPEC_ALL th)
        val (guard,eq) = boolSyntax.dest_imp_only statement
      in
        case unique guard of
            NONE => table
          | SOME (fact,subst) =>
              let
                val (y,b) = pred_setSyntax.dest_in fact
                fun atom t = is_var t orelse is_const t
              in
                if atom b andalso (atom y orelse numSyntax.is_numeral y)
                then Termtab.cons_list
                  (boolSyntax.mk_imp
                     (guard,boolSyntax.mk_eq (eq,boolSyntax.T)),
                   (Option.map first name,subst)) table
                else table
              end
      end
    val table = List.foldl index Termtab.empty declared
    fun head tm = #Name (Term.dest_thy_constid (#1 (strip_comb tm)))
    (* Read active handles in native priority order. Do not jump ahead
       of an ordinary rewrite of the same head. *)
    fun read (source,(seen,views)) =
      let
        val _ = scan ()
        val (name,th) = simpLib.source_rewrite source
        val lhs = #2 (rewrite_key th)
        fun matches (n,_) = (scan (); n = name)
      in
        case List.find matches (Termtab.lookup_list table (concl th)) of
            NONE => (HOLset.add (seen,head lhs),views)
          | SOME (_,(terms,types)) =>
              if HOLset.member (seen,head (boolSyntax.lhs lhs)) orelse
                 not (HOLset.isEmpty (Thm.hypset th)) then (seen,views)
              else
                let
                  val _ = normalization ()
                  val guard = fst (boolSyntax.dest_imp_only (concl th))
                  val direct = Thm.DISCH guard
                    (Drule.EQT_ELIM (Drule.UNDISCH th))
                  val typed = Thm.INST_TYPE types direct
                  val instance = Thm.INST terms typed
                  (* A singleton names its own member. This guarded view
                     still needs the simpset's membership reductions. *)
                  val _ = normalization ()
                  val (x,a) = pred_setSyntax.dest_in (Term.inst types guard)
                  val single = Thm.INST [a |-> pred_setSyntax.mk_set [x]] typed
                in (seen,(source,single)::(source,instance)::views) end
      end handle HOL_ERR _ => (seen,views)
  in
    if Termtab.is_empty table then []
    else rev (#2 (List.foldl read
      (HOLset.empty KernelSig.id_compare,[]) sources))
  end

fun bound_global_simp config safe viewed
      (state as BoundSimplification {rules=SuppliedRuleBinding data,
                                    budget,installed,policy,checkpoint,...})
      extras =
  let
    val (required,controls) = List.partition is_requirement (#controls data)
    val ss = bound_simplification_simpset viewed state
    (* A premise about the reading's own operator puts the traversal
       back at that operator. Keep the arguments on the way back only
       when a different predicate asks for them, with no usage limits. *)
    fun returns source =
      case conditional_reading source of
          NONE => false
        | SOME (guard,premise) =>
            let
              val (instance,_) = pairSyntax.dest_pair (rand guard)
              val (head,_) = strip_comb instance
            in
              is_const head andalso
              not (same_const head (#1 (strip_comb premise))) andalso
              free_in head premise
            end
    (* A condition can spend a use even when it fails. Do not look up
       or keep answers with counted ambient rules (no checkpoint),
       counted supplied rules or temporary permutation instances. *)
    val uncounted =
      Option.isSome checkpoint andalso null (#counters data) andalso
      null extras
    val reuse =
      uncounted andalso null (#controls data) andalso
      null (#witnessed data) andalso
      List.exists (List.exists returns o #2) (#rules data)
    fun traverse working = simplifying_goal working
      (simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST_BOUND
         policy {safe=safe} config
         (if uncounted then remembering_with_reads (reuse,working)
          else working)
         (#bundle data) (controls @ extras))
    (* Give the ordinary passes first refusal. A parent rewrite or the
       native equation itself can close before its child changes. *)
    fun members (goal as (asl,w)) ctxt =
      let
        fun unchanged () = Tactical.ALL_TAC goal ctxt
        val {candidate,application,...} = searchBudget.charger budget
        (* Even if the source itself is closed, the solver can use an
           ambient theorem whose hypotheses this goal does not have. *)
        fun checked ([],validate) =
              let
                val _ = application ()
                val th = validate []
              in
                if (candidate (); aconv (concl th) w) andalso
                   local_support candidate asl th then ([],K th)
                else unchanged ()
              end
          | checked _ = unchanged ()
        fun attempt () =
          case member_views budget installed
                 (simpLib.rewrite_source_handles ss) asl of
              [] => unchanged ()
            | views =>
                checked (traverse (simpLib.++ (ss,simpLib.rewrite_views views))
                           goal ctxt)
      in
        (* Rewriting a term on only one side of an existential can lose
           the witness that matches the other side. Commit to this
           reading only when it closes the residual. *)
        case checkpoint of
            SOME saved => try_smaller saved attempt unchanged
          | NONE => unchanged ()
      end
    val step =
      if viewed andalso not (null installed) andalso uncounted andalso
         null (#pieces data) andalso null (#witnessed data) andalso
         null (#controls data) then Tactical.THEN (traverse ss,members)
      else traverse ss
    val selection = List.filter is_assumption_control controls
    val step = Tactical.THEN (step, close_sums policy ss selection)
    (* IgnAsm must match the original formulas, not their names. *)
    val step =
      if null (#witnessed data) orelse not (null (#counters data)) orelse
         not (null selection) then step
      else try_short step
    (* Their payloads already belong to the bundle. Only the requirement
       checks recur here; recompiling the payload would grant fresh quotas. *)
  in
    apart_from_hypotheses
      (Tactical.THEN
         (redexes_reduced viewed state,
          markerLib.mk_require_all_tac (fn _ => step) required))
  end

fun instance_simp_bound use viewed
      (state as BoundSimplification {rules=SuppliedRuleBinding data,...}) =
  with_permutation_instances_controlled use
    (List.filter is_assumption_control (#controls data))
    (bound_global_simp asm_full_simp_config false viewed state) []

val asm_full_simp_bound = instance_simp_bound ClosingInstances

(* The conclusion alone, by the assumptions as they stand. *)
fun conclusion_simp_bound viewed
      (state as BoundSimplification {policy,...}) =
  Tactical.ASSUM_LIST
    (simpLib.GEN_SIMP_TAC_CHILD_FIRST policy {safe=true}
      (bound_simplification_simpset viewed state))

fun safe_asm_full_simp_bound viewed state =
  bound_global_simp asm_full_simp_config true viewed state []

(* Even after the conclusion is simplified, the full fixpoint may rewrite
   an implication built from it and some of the assumptions. Which
   conclusions can such a rewrite inspect? For instance [p ==> p] needs
   the conclusion to occur in an assumption. [T ==> p] and [F ==> p]
   apply independently of the conclusion. An opaque procedure or
   conversion may inspect any conclusion. *)
local
  datatype demand = Any | Repeated | Pattern of term

  fun demand fixed conditions pattern =
    let
      fun schematic tm = is_var tm andalso not (HOLset.member (fixed,tm))
      fun flexible tm = schematic (#1 (boolSyntax.strip_comb tm))
      fun constant tm = aconv tm boolSyntax.T orelse aconv tm boolSyntax.F
      fun ending (premises,last) =
        if schematic last then
          if List.exists (free_in last) conditions then SOME Any
          else if List.exists (aconv last) premises then SOME Repeated
          else if List.all constant premises then NONE
          else SOME Any
        else if flexible last then SOME Any
        else SOME (Pattern last)
      fun boolean tm = Lib.can (Type.match_type (type_of tm)) Type.bool
    in
      if boolSyntax.is_imp_only pattern then
        ending (boolSyntax.strip_imp_only pattern)
      else if flexible pattern andalso boolean pattern andalso
              (not (is_comb pattern) orelse boolean (rand pattern)) then
        SOME Any
      else NONE
    end

  fun of_rule theorem =
    let
      fun read fixed conditions statement =
        if boolSyntax.is_forall statement then
          let
            val (v,body) = boolSyntax.dest_forall statement
            val fixed = if HOLset.member (fixed,v) then HOLset.delete (fixed,v)
                        else fixed
          in read fixed conditions body end
        else if boolSyntax.is_imp_only statement then
          read fixed (boolSyntax.lhand statement :: conditions)
            (rand statement)
        else if boolSyntax.is_eq statement then
          demand fixed conditions (boolSyntax.lhs statement)
        else NONE
    in read (Term.FVL (hyp theorem) Term.empty_tmset) [] (concl theorem) end

  fun of_sources sources =
    List.mapPartial (of_rule o #2 o simpLib.source_rewrite) sources
  val ambient =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        of_sources)
  val views =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
        (List.mapPartial (of_rule o #2) o supplied_view_associations))

  fun of_conversion ({cd={key,...},...} :
                      {thypart:string option, cd:simpLib.convdata}) =
    case key of
        NONE => SOME Any
      | SOME (fixed,pattern) =>
          demand (Term.FVL fixed Term.empty_tmset) [pattern] pattern

  fun of_fragment fragment =
    let
      val {convs,dprocs,has_extensions,...} = simpLib.dest_ssfrag fragment
      fun named names = Lib.mem (simpLib.frag_name fragment) (map SOME names)
      (* The invocation installs the procedures for order and arithmetic
         literals and read statements. The case reducer takes PMATCH. *)
      fun procedure reducer =
        case #initial (Traverse.dest_reducer reducer) of
            bottom_up_context rules => List.mapPartial of_rule rules
          | bounded_membership_context => []
          | _ =>
              if named ["ORDER",linarithLib.linarith_fragment_name,
                        read_statements_name,"patternMatchesSimp"]
              then [] else [Any]
    in
      (* An extension may carry aliases not among the source handles.
         The split looper has none; our own views are inspected below. *)
      if has_extensions andalso
         not (named ["split","CLASIMP_REWRITE_VIEWS",
                     "SUPPLIED_REWRITE_VIEWS","SUPPLIED_REWRITE_PRECEDENCE"])
      then [Any]
      else List.mapPartial of_conversion convs @
           List.concat (map procedure dprocs)
    end

  fun rebuilds ss viewed (BoundSimplification {additions,...}) assumptions =
    let
      val given = simpLib.prepare_rewrite_bundle ss
        (map Thm.ASSUME assumptions)
      val rules = simpLib.rewrite_bundle_rules given
      fun aliases () =
        let val {table,rewrites,...} = Susp.force additions
        in views (lhs_view_table_entries table) @
           List.mapPartial of_rule rewrites
        end
      val demands =
        List.concat (map (of_sources o #2) rules) @
        ambient (simpLib.rewrite_source_handles ss) @
        List.concat (map of_fragment (simpLib.ssfrags_of ss)) @
        (if viewed then aliases () else [])
      fun meets conclusion Any = true
        | meets conclusion Repeated =
            List.exists (free_in conclusion) assumptions
        | meets conclusion (Pattern pattern) =
            Lib.can (ho_match_term [] Term.empty_tmset pattern) conclusion
    in fn conclusion => List.exists (meets conclusion) demands end
in
(* Each witness may ask for a different conclusion from the very same
   assumptions. Once a full simplification has left a goal unchanged,
   only the conclusion needs another pass. Keep the assumptions in the
   goal for the solvers and loopers. A change, or a possible rewrite
   across the implication, calls for the full fixpoint again. *)
fun safe_simp_conclusions viewed
      (state as BoundSimplification
         {rules=SuppliedRuleBinding {bundle,controls,counters,witnessed,...},
          policy,...}) assumptions ctxt =
  let
    val ss = bound_simplification_simpset viewed state
    val simplify = safe_asm_full_simp_bound viewed state
    val stable = ref false
    fun ordinary share goal =
      (case simplify goal ctxt of
           ([],validation) => SOME (validation [])
         | ([same],_) =>
             (stable := (share andalso boolSyntax.goal_eq goal same); NONE)
         | _ => NONE)
      handle HOL_ERR _ => NONE
    val predicates = Susp.delay (fn () =>
      applied_predicates (assumptions,boolSyntax.T))
    val shared = Susp.delay (fn () =>
      null controls andalso null counters andalso null witnessed andalso
      not (simpset_counts_uses ss) andalso
      not (Option.isSome (#limit (simpLib.dest_simpset ss))) andalso
      not (List.exists (markerLib.is_directive o Thm.ASSUME) assumptions))
    val rebuild = Susp.delay (fn () => rebuilds ss viewed state assumptions)
    val alone = Susp.delay (fn () =>
      let
        (* The rules are installed. Supply their statements to the
           solvers, without giving the rewrites another use. *)
        val extra = map (fn (th,_) => BoundedRewrites.Ntimes th 0)
          (simpLib.rewrite_bundle_rules bundle)
      in
        simplifying_goal ss
          (simpLib.GEN_SIMP_TAC_CHILD_FIRST policy {safe=true}
             (remembering_simpset ss) extra)
      end)
    fun keeps_abstraction term =
      is_comb term andalso is_abs (rand term) andalso
      #keep_abstraction policy term
    fun try goal =
      case Susp.force alone goal ctxt of
          ([],validation) => SOME (validation [])
        | ([next],_) =>
            if boolSyntax.goal_eq goal next then
              (case close_sums policy ss [] goal ctxt of
                   ([],validation) => SOME (validation [])
                 | _ => NONE)
            else ordinary true goal
        | _ => ordinary true goal
  in
    fn conclusion =>
      let val goal = (assumptions,conclusion)
      in
        if not (Susp.force shared) orelse boolSyntax.is_imp_only conclusion
           orelse holds_redex conclusion orelse
           #written_out (pair_readings conclusion) orelse
           Lib.can (HolKernel.find_term keeps_abstraction) conclusion orelse
           not (List.all (fn p => boolSyntax.tmem p (Susp.force predicates))
                  (applied_predicates ([],conclusion))) then
          ordinary false goal
        else if not (!stable) orelse Susp.force rebuild conclusion then
          ordinary true goal
        else try goal handle HOL_ERR _ => ordinary true goal
      end
  end
end

(* Inside the classical cascade the split between assumptions and
   conclusion is the cascade's own: its negation introduction strips a
   goal [~p] to [p |- F], and an implication rebuild re-forms [p ==> F]
   as [~p].  Safe saturation repeats while any step applies, so a
   wrapper that inverts one of its steps gives the two a cycle it never
   leaves; simplification participating in the cascade therefore
   normalises in place.  Discharging the conclusion's antecedents is
   left out for the same reason and costs nothing: the cascade's own
   implication introduction moves them into the assumptions, where the
   fixpoint reads them. *)
val cascade_simp_config : simpLib.xsimptac_config =
  {base = asm_full_simp_base,
   concl_in_fixpoint = true,
   imp_rebuild = false,
   imp_premises = false}

fun cascade_safe_simp_bound viewed state =
  bound_global_simp cascade_simp_config true viewed state []

fun resolved_simp use arguments =
  markerLib.ABBRS_THEN (markerLib.LLABEL_RES_THEN use) arguments

fun simp_state own_budget ctxt budget ss resolved =
  prepare_bound_simplification own_budget (traceUtil.level_of tracer ctxt)
    (false, budgeted_decisions ctxt budget) budget ss []
    resolved

fun counters_of (BoundSimplification {rules,...}) =
  let val SuppliedRuleBinding {counters,...} = rules in counters end

(* The subterms that a bounded rewrite of the call may rewrite. *)
fun redexes_of theorems =
  let val is_redex = bounded_redex theorems
  in
    List.foldl
      (fn (tm, found) => HOLset.addList (found, find_terms is_redex tm))
      empty_tmset
  end

fun simp_with_state bound state resolved =
  clasetLib.assuming resolved
    (deferred_view_tactic state (fn viewed => bound viewed state))

(* The conclusion of the goal, proved from assumptions that name witnesses
   for its existential quantifiers, see [contextual_witness].  The
   search has the private allowance a view has (RESOURCE_BUDGETS.md):
   every unit is charged to the invocation, but a search whose units pass
   the allowance, those of [prover] included, finds no witness, and the
   invocation's budget is the caller's again. *)
fun witnessed_by_assumptions budget prover (assumptions, conclusion) =
  let
    fun used () = #normalization (searchBudget.usage budget)
    val start = used ()
    exception Spent
    fun charge kind =
      if used () - start > view_allowance_steps then raise Spent
      else searchBudget.charge budget kind
  in
    case contextual_witness charge (SOME prover)
           (map Thm.ASSUME assumptions) conclusion of
        SOME theorem => ([], fn _ => theorem)
      | NONE =>
          raise ERR "witnessed_by_assumptions"
            "the assumptions name no witness"
  end

(* [asm_full_simp] takes an assumption [?x. P x] apart, and the conclusion
   may state the same.  Isabelle's keeps the assumption whole, and it
   closes that goal.  Here the parts name the witness.  An equation
   [x = t] among them has rewritten [x] in the conclusion already, so what
   the conclusion makes of it at the witness has the same term on both
   sides. *)
fun close_by_parts_of_assumption budget given (_,w) (_ : Context.t) =
  let
    fun reflexive equation =
      let val (left, right) = boolSyntax.dest_eq equation
      in if Term.aconv left right then SOME (Thm.REFL left) else NONE end
  in
    witnessed_by_assumptions budget
      {provable = boolSyntax.is_eq, prove = reflexive} (given,w)
  end

(* A conditional rewrite may read a set builder on its left but ask
   about it as a builder again in its premise.  Each step of a chain
   then has to rediscover the reading, and a fact stated of the set
   may never meet a premise stated of the builder.  Try the predicate
   spelling throughout, on the conclusion alone.  The facts, too, are
   read that way, not themselves simplified with the growing rules.
   No residual goal in this spelling is returned. *)
fun read_throughout close charge ss rules equations (goal as (asl, w)) ctxt =
  let
    val policy = Traverse.charge_only charge
    val pure =
      case #cond_depth (simpLib.traverseconfig_for_ss ss) of
          SOME n => simpLib.set_cond_depth n pureSimps.pure_ss
        | NONE => pureSimps.pure_ss
    val apply = Conv.REWR_CONV pred_setTheory.SPECIFICATION
    val abstract = Conv.HO_REWR_CONV pred_setTheory.GSPEC_ETA
    fun shorten tm =
      if is_abs tm then Drule.ETA_CONV tm
      else if is_comb tm andalso is_abs (rator tm) then Thm.BETA_CONV tm
      else raise Conv.UNCHANGED
    fun step tm =
      (charge ();
       if pred_setSyntax.is_in tm then
         Conv.THENC (apply, Conv.TRY_CONV shorten) tm
       else if pred_setSyntax.is_set_spec tm then
         Conv.THENC (abstract, Conv.TRY_CONV shorten) tm
       else shorten tm)
    val read = Conv.QCONV (Conv.DEPTH_CONV step)
    val pure = simpLib.set_subgoaler
      (rigid_conditions NONE (K false) true pure #recurse) pure
    val normalize = #normalize (simpLib.prepare_child_first policy pure)
    val facts = map (Conv.CONV_RULE read) (map Thm.ASSUME asl @ rules)
    (* Keep the facts as stated as well as under the call's equations:
       an equation can rename the predicate the goal asks about. *)
    val facts =
      if null equations then facts
      else facts @ map (Conv.CONV_RULE (normalize equations)) facts
    val initial = read w
    val view = boolSyntax.rhs (concl initial)
    (* Keep free variables fixed, also where a premise alone mentions
       one. A quantified variable remains a parameter of the rewrite. *)
    val stated = map (Thm.ASSUME o concl) facts
    val result = Thm.TRANS initial (normalize stated view)
    val left = boolSyntax.rhs (concl result)
    (* The reading may have closed a part, e.g. one disjunct. Use a
       closing rewrite only if the simpset has it, not a new bool_ss. *)
    fun closing source =
      let
        val _ = charge ()
        val (_, rule) = simpLib.source_rewrite source
      in
        if boolSyntax.is_eq (concl rule) andalso
           aconv (boolSyntax.rhs (concl rule)) boolSyntax.T then
          Lib.total (Conv.REWR_CONV rule) left
        else NONE
      end
    val answer = Drule.EQT_ELIM
      (if not close orelse aconv left boolSyntax.T orelse aconv left view then
         result
       else case Lib.get_first closing (simpLib.rewrite_source_handles ss) of
                SOME th => Thm.TRANS result th
              | NONE => result)
    val proof = List.foldl (fn (f, th) => Drule.PROVE_HYP f th) answer facts
    val allowed = asl @ List.concat (map hyp rules)
  in
    if List.all (fn h => boolSyntax.tmem h allowed) (hyp proof) then
      Tactic.ACCEPT_TAC proof goal ctxt
    else raise ERR "read_throughout" "instantiated a hypothesis"
  end

fun specialization_scan candidate reserve =
  let
    fun type_nodes sub ty =
      (candidate ();
       if Type.is_vartype ty then
         Option.app (type_nodes []) (Lib.subst_assoc (equal ty) sub)
       else List.app (type_nodes sub) (#Args (Type.dest_thy_typeid ty)))
    (* Account for the types a specialization copies and for
       opening a prefix of binders with overlapping names. *)
    fun scan sub t =
      let
        val binders = ref 0
        fun leaf _ x = (type_nodes sub (type_of x); 1)
        val nodes = raw_fold
          {atom=leaf,bv=fn _ => fn _ => (candidate (); 1),
           comb=fn _ => fn a => fn b => (candidate (); a+b+1),
           abs=fn _ => fn _ => fn n =>
             (candidate (); binders := !binders + 1; n+1)} 0 t
      in reserve (nodes * !binders); nodes end
  in scan end

(* One prepared entry per installed piece. Other prepared fragments
   may have hidden bounds even on apparently unconditional laws. *)
fun own_pieces candidate history pieces =
  let
    fun ordinary [] pieces = null pieces
      | ordinary (entry::rest) pieces =
          (candidate ();
           case entry of
               simpLib.FRAGMENT {has_prepared_rules=true,...} =>
                 (case pieces of [] => false
                    | _::left => ordinary rest left)
             | _ => ordinary rest pieces)
  in
    case history of simpLib.FRAGMENT _ :: _ => ordinary history pieces
      | _ => false
  end

(* Respect individual deletions, not just removal of the fragment.
   Reinstalling the actual fragment installs all its conversions. *)
fun active_conversions candidate history owner conversions =
  let
    fun update (entry,rules) =
      (candidate ();
       case entry of
           simpLib.FRAGMENT {fragment,...} =>
             if Portable.pointer_eq (fragment,owner) then conversions
             else rules
         | simpLib.RULE_EXCLUSIONS xs =>
             let
               fun keep (name,_) =
                 not (List.exists (fn {pattern,...} =>
                   (candidate ();
                    simpLib.prepare_entry_name_match [pattern] NONE name)) xs)
             in List.filter keep rules end
         | _ => rules)
  in List.foldl update [] history end

(* [D (f P) ==> E {x | P x}] may need the set [s] that the goal
   names, not its body as a predicate. If a supplied fact states that
   very condition, specialize before the literal reading fixes [P].
   Use the original rule's own guarded reading as evidence that the
   parameter is schematic, and GEN to check its hypotheses. Give the
   pure pass just this instance and its base, not a growing rule. *)
fun builder_instance budget base history pieces rules target =
  let
    val {candidate,normalization,application} = searchBudget.charger budget
    val reserve = searchBudget.charge_many budget searchBudget.Candidate
    val scan = specialization_scan candidate reserve []
    fun pay () = (application (); normalization ())
    val visit = clasetNorm.visit_suspended
      {node=candidate,inference=pay,
       binder=fn ty => ignore (scan (mk_var ("f",ty)))}
    fun inspect t = (visit t; ignore (scan t))
    fun miss () = raise ERR "builder_instance" "no matching premise"
    fun need b = if b then () else miss ()
    fun check th =
      (inspect (concl th);
       HOLset.app (fn h => (candidate (); inspect h)) (hypset th))
    val _ = inspect target
    val (h,set) = dest_comb target
    fun unary t = is_const t andalso
      not (same_const t boolSyntax.universal orelse
           same_const t boolSyntax.existential)
    val _ = need (unary h andalso isSome (dest_builder set))
    val _ = need (case #subgoaler (simpLib.traverseconfig_for_ss base) of
                      SOME sub => Portable.pointer_eq (sub,witness_subgoaler)
                    | NONE => false)
    val _ = need (own_pieces candidate history pieces)
    val reads = [("GSPEC_ETA",()),("mem_Collect_eq",())]
    val _ = need (active_conversions candidate history
                    predicate_membership_ss reads = reads)
    fun offered th test source =
      let
        val _ = candidate ()
        val rule = #2 (simpLib.source_rewrite source)
        val _ = check rule
      in aconv test (concl rule) andalso HOLset.equal (hypset th,hypset rule)
      end
    fun terminal wanted (th,sources) =
      (candidate (); check th;
       aconv wanted (concl th) andalso List.exists
         (offered th (boolSyntax.mk_eq (wanted,boolSyntax.T))) sources)
    fun link (th,sources) =
      let
        val _ = candidate ()
        val _ = check th
        val (condition,result) = boolSyntax.dest_imp_only (concl th)
        val (outer,inner) = dest_comb condition
        val (f,p) = dest_comb inner
        val _ = need (is_var p andalso unary outer andalso is_const f)
        val _ = need (aconv (rator result) h)
        val (x,b) = case dest_builder (rand result) of
            SOME pair => pair | NONE => miss ()
        val _ = need (aconv b (mk_comb (p,x)))
        val read = mk_comb (h,p)
        val alias = boolSyntax.list_mk_imp
          ([read_at_guard read [p],condition],
           boolSyntax.mk_eq (read,boolSyntax.T))
        val _ = need (List.exists (offered th alias) sources)
        val wanted = mk_comb (outer,mk_comb (f,set))
        val fact = case List.find (terminal wanted) rules of
            SOME (t,_) => t | NONE => miss ()
        val _ = pay ()
        val law = Thm.GEN p th
        val _ = pay ()
        val instance = Thm.SPEC set law
        val _ = check instance
        (* Reserve the final support comparisons (two temporary
           assumptions at most), two discharges and acceptance. *)
        val n = HOLset.numItems (hypset instance) +
                HOLset.numItems (hypset fact)
        val _ = reserve ((n+2) * (n+2))
        val _ = (pay (); pay (); pay ())
      in SOME [instance,fact] end handle HOL_ERR _ => NONE
  in case Lib.get_first link rules of SOME facts => facts | NONE => miss () end

(* Only try this where the simpset actually offered a conditional
   reading. Use the same share and checkpoint as for witnessed rewrites.
   A fact's schematic view may have renamed a variable it shares with
   another fact but not with the goal. Take their literal statements. *)
fun with_read_conditions views base unwrapped
      (BoundSimplification {rules = SuppliedRuleBinding data, initial,
                            checkpoint, policy, own_budget, familiar,
                            budget, ...}) step goal ctxt =
  let
    fun trial saved history =
      let
        fun read () =
          let
            val supplied = views ()
            fun literal (th, _) =
              case List.find (fn (view : clasetFacts.view) =>
                                same_statement (th, #theorem view)) supplied of
                  SOME view => #source view
                | NONE => th
            val rules = List.filter (not o null o #2) (#rules data)
            fun equations (th, sources) =
              if boolSyntax.is_eq (snd (boolSyntax.strip_forall (concl th)))
              then List.filter (boolSyntax.is_eq o concl)
                     (map (#2 o simpLib.source_rewrite) sources)
              else []
            val attempt = read_throughout true (#charge policy) initial
          in
            attempt (map literal rules) (List.concat (map equations rules))
              goal ctxt
            handle e as HOL_ERR _ =>
              if own_budget andalso familiar andalso null supplied andalso
                 null (#witnessed data) andalso null (fst goal) andalso
                 null (!(callback_bindings ())) andalso unwrapped () andalso
                 not (in_simplification ()) andalso
                 not (isSome (clasetLib.reading_budget ctxt)) then
                read_throughout false (#charge policy) initial
                  (builder_instance budget base history (#pieces data)
                     rules (snd goal)) [] goal ctxt
              else raise e
          end
      in try_proof saved read (fn () => step goal ctxt) end
  in
    case checkpoint of
        NONE => step goal ctxt
      | SOME saved =>
          if null (#controls data) andalso null (#counters data) andalso
             has_conditional_reading (#rules data)
          then (case simpLib.dest_simpset initial of
                    {limit=NONE,history,...} => trial saved history
                  | _ => step goal ctxt)
          else step goal ctxt
  end

fun must_close name =
  Tactical.check_delta
    (ERR name "tactic did not close the goal")
    (fn (_, goals) => null goals)

(* Keep the actual fragment. A different reducer could carry the same
   initial context but produce results unrelated to the declarations. *)
val installed_bottom_up : simpLib.ssfrag option Context.Data.slot =
  Context.Data.new {name = "clasimp.bottom_up_fragment", empty = NONE,
                    pp = fn _ => "<bottom-up fragment>"}

(* The remaining question must not need the predicate through an
   ambient rewrite (even through its conditions), a context rule or a
   hypothesis. Index all constants, not just rewrite heads. Conversions
   keyed below an atom may still change its argument: do not try them
   here or depend on its normal form. Reject user strategies and any
   other unfamiliar conversion, including on an enclosing connective. *)
local
  fun same_rules (NONE,NONE) = true
    | same_rules (SOME a,SOME b) = Portable.pointer_eq (a,b)
    | same_rules _ = false
  fun same (b,c,s,r,a) (strict,cs,ss,srw,arithmetic) =
    b = strict andalso
    same_rules (c,cs) andalso Portable.pointer_eq (s,ss) andalso
    Portable.pointer_eq (r,srw) andalso same_arithmetic a arithmetic
  val tables =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 4 same
        (fn (_ : bool, _ : clasetLib.claset option, _ : simpLib.simpset,
             _ : simpLib.simpset, _) =>
           ref (NONE : KernelSig.kernelid HOLset.set option)))
  (* Range separation needs all declarations free of hypotheses and
     every conversion identified. A key, even one on membership, tells
     us nothing about which operators the result might introduce. *)
  fun inventory strict charge cs ss srw ctxt
        ({facts,splits,...} : arithmetic_data) =
    let
      val layer = if strict then Context.Data.get installed_bottom_up ctxt
                  else NONE
      fun own f = case layer of
          SOME actual => Portable.pointer_eq (actual,f)
        | NONE => false
      fun declared (instance,acc) =
        (charge ();
         case linarithData.instance_reductions instance of
             SOME fs => fs::acc
           | NONE => raise ERR "inventory" "unknown arithmetic instance")
      val reductions =
        if strict then List.foldl declared [] (linarithData.all_instances ())
        else []
      fun present f = List.exists (List.exists (fn known =>
        (charge (); Portable.pointer_eq (f,known)))) reductions
      fun argument ({key=SOME (_,pat),...} : simpLib.convdata) =
            let val h = #1 (strip_comb pat)
            in is_const h andalso
               (same_const h pred_setSyntax.gspec_tm orelse
                same_const h pred_setSyntax.in_tm) end
        | argument _ = false
      fun known (simpLib.FRAGMENT {fragment,has_prepared_rules=false}) =
            let val {has_extensions,convs,dprocs,relsimps,...} =
                      simpLib.dest_ssfrag fragment
            in
              charge ();
              not has_extensions andalso
              (not strict orelse
               (null dprocs orelse own fragment orelse
                Portable.pointer_eq
                  (fragment,patternMatchesLib.PMATCH_SIMP_ss))
               andalso (null relsimps orelse
                        Portable.pointer_eq (fragment,numSimps.MOD_ss)))
              andalso (null convs orelse
               not strict andalso List.all
                 (fn {cd,...} => (charge (); argument cd)) convs orelse
               List.exists (fn f => Portable.pointer_eq (fragment,f))
                 [boolSimps.BOOL_ss,boolSimps.UNWIND_ss,boolSimps.ABBREV_ss,
                  boolSimps.NORMEQ_ss,numSimps.REDUCE_ss,listSimps.LIST_EQ_ss]
               orelse present fragment)
            end
        | known (simpLib.RULE_EXCLUSIONS _) = (charge (); true)
        | known _ = false
      val _ = if List.all known (#history (simpLib.dest_simpset srw)) then ()
              else raise ERR "inventory" "unknown simplification strategy"
      val heads = ref (HOLset.empty KernelSig.id_compare)
      fun atom _ a =
        (charge ();
         if is_const a then
           heads := HOLset.add (!heads,#Name (Term.dest_thy_constid a))
         else ())
      val walk = raw_fold
        {atom=atom,bv=fn _ => fn _ => charge (),
         comb=fn _ => fn _ => fn _ => charge (),
         abs=fn _ => fn _ => fn _ => charge ()} 0
      fun record th =
        (charge ();
         if not (isSome cs) andalso
            not (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
         then raise ERR "inventory" "unverified rewrite"
         else if strict andalso not (HOLset.isEmpty (Thm.hypset th)) then
           raise ERR "inventory" "external hypothesis"
         else (walk (concl th); List.app walk (hyp th)))
      fun fragment f =
        let
          val _ = charge ()
          val {congs,threaded_congs,dprocs,ac,relsimps,rewrs,...} =
            simpLib.dest_ssfrag f
          fun pair (l,r) = (record l; record r)
          fun relational {refl,trans,weakenings,subsets,rewrs} =
            (record refl; record trans; List.app record weakenings;
             List.app record subsets; List.app record rewrs)
          fun rules p =
            case #initial (Traverse.dest_reducer p) of
                bottom_up_context ths => List.app record ths
              | _ => ()
        in
          (* A different maker can expose a currently hidden equation. *)
          if isSome cs then () else List.app (record o #2) rewrs;
          List.app pair ac; List.app relational relsimps;
          List.app rules dprocs; List.app record congs;
          List.app record threaded_congs
        end
      fun injection ({injection={inj,hom={le,lt,eq,add,mul},...},...}
                     : linarithData.derived_injection) =
        (charge (); walk inj; List.app record [le,lt,eq,add,mul])
      fun carrier (instance as {kit,discrete,pre_split,nnf_rules,...}
                   : linarithData.linarith_instance) =
        let val {add_mono,mult_mono,not_le,not_less,neqE,...} = kit
        in
          charge (); List.app record [not_le,not_less,neqE];
          List.app (List.app record) [add_mono,mult_mono,pre_split,nnf_rules];
          List.app record (linarithData.instance_comparisons instance);
          Option.app (List.app record o #lessD) discrete
        end
      val _ = if strict then
                (List.app injection (linarithData.derived_injections ());
                 List.app carrier (linarithData.all_instances ()))
              else ()
      val _ = List.app record facts
      val _ = List.app record splits
      val _ = List.app (record o #2) (#1 (simpLib.rewrite_sources ss []))
      val _ = List.app fragment (simpLib.ssfrags_of ss)
      val _ = Option.app (List.app (fn (_,(_,th)) => record th) o
                          clasetLib.rules_of) cs
    in !heads end
in
  fun isolated_in strict charge cs ss srw ctxt =
    let
      val arithmetic = arithmetic_data ctxt
      val table = tables (strict,cs,ss,srw,arithmetic)
      val heads = case !table of
          SOME ids => ids
        | NONE =>
            let val ids = inventory strict charge cs ss srw ctxt arithmetic
            in table := SOME ids; ids end
    in fn h => not (HOLset.member (heads,#Name (Term.dest_thy_constid h))) end
  fun isolated_heads strict charge cs ss ctxt =
    isolated_in strict charge (SOME cs) ss (BasicProvers.srw_ss_of ctxt) ctxt
end

(* A proof-only spelling retry cannot help if the available rules
   admit a countermodel. In a closed universal clause, interpret the
   predicate variable at the head of the conclusion as constantly
   false and every undeclared premise predicate as constantly true.
   A disequality at a type variable is false in a singleton instance.
   For an equivalence it suffices to refute the forward implication.
   A strict upper bound on a number or a list length leaves that
   interpretation possible: choose SUC of the lower endpoint (a list
   of that length exists by LENGTH_GENLIST). The endpoint must not
   depend on the chosen variable. This is about the original question,
   not a residual, which may have lost solutions.

   Use only the exact default and its recorded source. In particular
   never force a context's pending updates to test an explicit call. *)
fun independent_clause budget ss ([],w) ctxt =
      let
        exception Miss
        fun need true = () | need false = raise Miss
        fun check () =
          let
            val _ = need (boolSyntax.is_forall w andalso
              not (in_simplification ()) andalso
              null (!(callback_bindings ())) andalso
              not (isSome (clasetLib.reading_budget ctxt)))
            val (state,srw,facts) = case !(selected_default ()) of
                SOME source => source | NONE => raise Miss
            val _ = need (Portable.pointer_eq (ss,working_original state))
            val {candidate,...} = searchBudget.charger budget
            val scan = specialization_scan candidate
              (searchBudget.charge_many budget searchBudget.Candidate) []
            val _ = ignore (scan w)
            val _ = need (null (free_vars w))
            fun larger bound =
              let
                val (m,b) = numSyntax.dest_less bound
                val v = if is_var b then b else listSyntax.dest_length b
              in need (is_var v andalso not (free_in v m)) end
            fun false_at_one t =
              is_var (fst (strip_comb t)) orelse
              (boolSyntax.is_neg t andalso boolSyntax.is_eq (rand t) andalso
               is_vartype (type_of (boolSyntax.lhs (rand t))))
            fun walk bound heads t =
              if boolSyntax.is_forall t then
                walk bound heads (#2 (boolSyntax.dest_forall t))
              else if boolSyntax.is_imp_only t orelse boolSyntax.is_iff t then
                let val (a,b) = (rand (rator t),rand t)
                in
                  if numSyntax.is_less a then
                    (need (not bound); larger a; walk true heads b)
                  else let val (h,args) = strip_comb a
                       in need (is_const h andalso not (null args) andalso
                                List.all is_var args andalso
                                not (TypeBase.is_case_of ctxt a));
                          walk bound (h::heads) b end
                end
              else (need (false_at_one t); heads)
            val heads = walk false [] w
            val _ = need (not (null heads) andalso
              same_theorems facts (linarithData.arith_facts_of ctxt) andalso
              null (splitLib.named_split_thms_of ctxt) andalso
              unbounded_rewrites ss andalso unbounded_rewrites srw andalso
              visible_maker (#history (simpLib.dest_simpset srw)))
            val fresh = isolated_in true candidate NONE ss srw ctxt
            val {stripped,...} = working_plain_decision_base state
            fun opaque h =
              not (Lib.mem (#Thy (dest_thy_const h)) ["min","bool"]) andalso
              not (orderData.order_predicate h) andalso fresh h andalso
              private_predicate stripped h
          in List.all opaque heads end
      in check () handle HOL_ERR _ => false | Miss => false end
  | independent_clause _ _ _ _ = false

(* What reads as a successor may be a summand a rule or an unknown
   needs to match. Try sums as sums too, but only to close the original
   goal. In particular this retry belongs outside both readings of the
   facts: spending their allowance between them can lose the second
   reading's proof. Do not recompile a rewrite with a bound on its uses. *)
val keep_sums =
  memoUtil.per_thread_function (fn () =>
    memoUtil.keyed_memo (Lib.curry Portable.pointer_eq)
      (remove_present_frags ["SUCCESSOR"]))

fun sum_reading standalone own_budget budget ss arguments make goal ctxt =
  let
    fun rewritten tm =
      numSyntax.is_plus tm andalso
        (has_offset tm orelse numSyntax.is_suc (rand tm) orelse
         numSyntax.is_suc (rand (rator tm)))
    (* The kept spelling may make the conclusion identical to an
       ignored assumption. Keep it out even of the final identity step. *)
    fun selected [] = make (K false) (keep_sums ss)
      | selected controls =
          markerLib.process_taclist_then_bind {arg = controls}
            (fn _ => fn _ => fn given => fn (_, w) =>
               make (K false) (keep_sums ss) (map concl given, w))
    (* A conditional rewrite may produce an offset, e.g.
       [R x ==> f x = g (f (x + 1))]. Where neither the goal nor a
       fact or rule asks for a sum, running the whole search again for
       that alone can spend the caller's budget on an unrelated goal. *)
    fun has_sum tm = Lib.can (find_term numSyntax.is_plus) tm
    fun asks th =
      let
        val statement = #2 (boolSyntax.strip_forall (concl th))
        val (premises, body) = boolSyntax.strip_imp_only statement
      in
        if null premises orelse not (boolSyntax.is_eq body) then
          has_sum statement
        else has_sum (boolSyntax.lhs body) orelse List.exists has_sum premises
      end
    fun changes tm = Lib.can (find_term rewritten) tm
    fun other (asl, w) =
      if (List.exists changes (w :: asl) orelse
          (List.exists (changes o concl) arguments andalso
           (List.exists has_sum (w :: asl) orelse List.exists asks arguments)))
         andalso frag_present ss "SUCCESSOR" andalso
         not (simpset_counts_uses ss)
      then
        let
          val {simp_rules, iff_rules, simp_controls, rest} =
            clasetLib.classify_simp_args arguments
        in
          if List.all is_assumption_control simp_controls andalso
             not (List.exists (is_bounded o strip_requirements)
                    (simp_rules @ iff_rules @ rest))
          then if standalone andalso null arguments andalso
                  independent_clause budget ss goal ctxt then NONE
               else SOME (selected simp_controls)
          else NONE
        end
      else NONE
    (* Both spellings draw on the same deeper-search pool. Hold the
       closing search of the first until the second has had its turn. *)
    val alternative = Susp.delay (fn () => other goal)
    val held = ref NONE
    fun defer search =
      if isSome (Susp.force alternative) then (held := SOME search; true)
      else false
    fun retry _ =
      case (Susp.force alternative, !held) of
          (SOME sums, SOME search) =>
            SOME (Tactical.ORELSE
              (must_close "sum_reading" sums,
               clasetLib.assuming arguments search))
        | (sums, _) => sums
  in
    clasetLib.closing_retry
      {own_budget = if own_budget then SOME budget else NONE}
      (make defer ss) retry goal ctxt
  end

fun scan_applications candidate abstraction =
  let
    fun types ty =
      (candidate ();
       if Type.is_vartype ty then ()
       else List.app types (#Args (Type.dest_thy_typeid ty)))
    fun scan t =
      (candidate ();
       if is_comb t then (scan (rator t); scan (rand t))
       else if is_abs t then abstraction t else types (type_of t))
  in scan end

fun scan_rigid candidate =
  scan_applications candidate (fn _ => raise ERR "scan_rigid" "abstraction")

fun admitted_head candidate working whole_redex =
  let
    fun miss () = raise ERR "admitted_application" "unknown congruence"
    (* Cong directives have already been installed. Do not guess which
       operands their procedures would visit, or call them a second time.
       A schematic head might govern every application. *)
    fun head tm =
      (candidate (); if is_comb tm then head (rator tm) else tm)
    fun body tm =
      (candidate ();
       if boolSyntax.is_forall tm then body (#2 (boolSyntax.dest_forall tm))
       else if boolSyntax.is_imp_only tm then body (rand tm) else tm)
    fun block modular (th,heads) =
      let
        val relation = body (concl th)
        val left = if modular then rand (rator relation)
                   else #1 (boolSyntax.dest_eq relation)
        val h = head left
      in
        (* The stock MODEQ rules govern descent into arithmetic operands,
           not replacing the entire redex by equality. Still block the
           weakening into MODEQ, and all ordinary congruences. *)
        if modular andalso whole_redex h then heads
        else if is_const h then
          HOLset.add (heads,#Name (Term.dest_thy_constid h))
        (* Only our private, traversal-local Walked guard is schematic. *)
        else if Portable.pointer_eq (th,walked_congruence) then heads
        else miss ()
      end
    fun inspect (entry,heads) =
      (candidate ();
       case entry of
           simpLib.WEAKENER _ => miss ()
         | simpLib.FRAGMENT {fragment,...} =>
             let
               val {congs,threaded_congs,relsimps,...} =
                 simpLib.dest_ssfrag fragment
               val modular = Portable.pointer_eq (fragment,numSimps.MOD_ss)
               val heads =
                 if null relsimps then heads
                 else if modular then
                   List.foldl (fn ({weakenings,...},hs) =>
                     List.foldl (block false) hs weakenings) heads relsimps
                 else miss ()
               val heads = List.foldl (block modular) heads congs
             in List.foldl (block modular) heads threaded_congs end
         | _ => heads)
    val blocked = List.foldl inspect (HOLset.empty KernelSig.id_compare)
                    (#history (traversal_flags working))
  in
    fn tm => let val h = head tm in
      not (is_const h andalso
           HOLset.member (blocked,#Name (Term.dest_thy_constid h)))
    end
  end

fun admitted_application candidate working whole_redex =
  let val admitted = admitted_head candidate working whole_redex
  in fn tm => admitted tm andalso is_comb tm end

(* After all ordinary readings, try only a supplied, active, unconditional
   equation. No simplifier callback sees the temporary type. Prefer a
   proof, and leave an open result only if the eraser is unambiguous. *)
fun erase_witness budget rules (working,parent,child) (goal as (asl,w)) ctxt =
  let
    val {candidate,normalization,...} = searchBudget.charger budget
    fun miss () = raise ERR "erase_witness" "no enclosing equation"
    val scan = scan_rigid candidate
    val _ = List.app scan (concl child :: parent :: w :: asl)
    val admitted = admitted_application candidate working (K false)
    (* Locate permitted occurrences in the original conclusion, even when
       the observation came from an assumption. Stop at a blocked head,
       including the parent's own. Lift only along the admitted paths. *)
    fun paths tm =
      if not (admitted tm) then NONE
      else if aconv tm parent then SOME (fn eq => (normalization (); eq))
      else
        let val (f,x) = dest_comb tm in
          case (paths f,paths x) of
              (NONE,NONE) => NONE
            | (SOME l,NONE) =>
                SOME (fn eq => (candidate (); Thm.AP_THM (l eq) x))
            | (NONE,SOME r) =>
                SOME (fn eq => (candidate (); Thm.AP_TERM f (r eq)))
            | (SOME l,SOME r) =>
                SOME (fn eq => (candidate (); Thm.MK_COMB (l eq,r eq)))
        end
    val lift = case paths w of SOME lift => lift | NONE => miss ()
    val _ = normalization ()
    val lifted = Thm.AP_TERM (rator parent) child
    val redex = boolSyntax.rhs (concl lifted)
    val progress = ref NONE
    val ambiguous = ref false
    fun use eq =
      let
        val step = Tactical.CONV_TAC (fn _ => lift eq)
        fun close (g as (_,t)) c =
          if boolSyntax.tmem t asl then Tactic.ACCEPT_TAC (Thm.ASSUME t) g c
          else Tactic.REFL_TAC g c
      in
        case Tactical.THEN (step,Tactical.TRY close) goal ctxt of
            proof as ([],_) => SOME proof
          | result => (if isSome (!progress) then ambiguous := true
                       else progress := SOME result; NONE)
      end
    fun match source =
      let
        val _ = candidate ()
        val (name,th) = simpLib.source_rewrite source
        fun active s = (candidate (); simpLib.same_rewrite_source (s,source))
        val _ = if HOLset.isEmpty (Thm.hypset th) andalso
                   boolSyntax.is_eq (concl th) then () else miss ()
        val _ = scan (concl th)
        val _ = if Cond_rewr.is_var_perm (boolSyntax.dest_eq (concl th))
                   orelse not (List.exists active
                                 (simpLib.rewrite_source_handles working))
                then miss () else ()
        val nm = "rewrite:" ^
                 Option.getOpt (Option.map #Name name,"<anonymous>")
        val _ = normalization ()
        val eq = Cond_rewr.COND_REWR_CONV (nm,th) false
                   (fn _ => fn _ => miss ()) [] redex
        val rhs = boolSyntax.rhs (concl eq)
        val _ = scan rhs
      in
        if Term.term_size rhs < Term.term_size parent andalso
           HOLset.isSubset (FVL [rhs] empty_tmset,FVL [parent] empty_tmset)
           andalso null (Lib.set_diff (type_vars_in_term rhs)
                           (type_vars_in_term parent))
        then (normalization (); use (Thm.TRANS lifted eq)) else NONE
      end handle HOL_ERR _ => NONE
    fun matches (_,sources) = (candidate (); Lib.get_first match sources)
  in
    case Lib.get_first matches rules of
        SOME proof => proof
      | NONE =>
          (case !progress of
               SOME result => if !ambiguous then miss () else result
             | NONE => miss ())
  end

(* Record a primary answer before the progress check rejects it. Only
   the very rejection of the first unchanged answer permits a new one. *)
fun requiring_change viewed pending tac goal ctxt =
  case !pending of
      Spelling seen =>
        let val answer as (gs,_) = tac goal ctxt in
          Tactical.CHANGED_TAC (K (K answer)) goal ctxt
          handle error as HOL_ERR reason =>
            (pending := Spelling ((viewed,goal,gs,SOME reason)::seen);
             raise error)
        end
    | _ => Tactical.CHANGED_TAC tac goal ctxt

(* A separate one-step answer, not a reconstruction of any simplifier
   step. Discard both identity validations. The one private use belongs
   to the chosen answer; never restore, recompile or run a conversion
   against the spent control. Deliberately only binary commutations. *)
fun spell_once budget ss working arg original source readings rejection
      (goal as (_,w)) ctxt =
  let
    val {candidate,normalization,application} = searchBudget.charger budget
    fun miss () = raise ERR "spell_once" "no isolated commutation"
    fun require b = if b then () else miss ()
    val scan = scan_rigid candidate
    val _ = scan w
    fun identity ([],t) = (scan t; require (aconv t w))
      | identity _ = miss ()
    val _ = case readings of
        [(true,g,[r],later),(false,h,[s],first)] =>
          (case (rejection,first,later) of
               (NONE,NONE,NONE) => ()
             | (SOME e,SOME saved,SOME _) =>
                 require (Portable.pointer_eq (e,saved))
             | _ => miss ();
           List.app identity [g,r,h,s])
      | _ => miss ()
    (* The binding checked the filters. Also exclude a retained maker
       or prepared bundle whose counter may belong to another call. *)
    val {history,limited,...} = traversal_flags ss
    fun clean entry =
      (candidate ();
       case entry of
           simpLib.FRAGMENT {has_prepared_rules,...} => not has_prepared_rules
         | _ => true)
    val _ = require (not limited andalso
                     not (#limited (traversal_flags working)) andalso
                     visible_maker history andalso List.all clean history)
    fun active h = (candidate (); simpLib.same_rewrite_source (h,source))
    val _ = require (List.exists active
                       (simpLib.rewrite_source_handles working))
    val _ = normalization ()
    val (law,n) = BoundedRewrites.DEST_BOUNDED arg
    val _ = require (n = 1 andalso HOLset.isEmpty (Thm.hypset law))
    fun binary t = (rator (rator t),rand (rator t),rand t)
    val (x,t) = boolSyntax.dest_forall (concl law)
    val (y,e) = boolSyntax.dest_forall t
    val native = #2 (simpLib.source_rewrite source)
    val _ = List.app scan [e,concl native]
    val _ = require (same_statement (original,arg) andalso
                     HOLset.isEmpty (Thm.hypset native) andalso
                     aconv e (concl native))
    val (l,r) = boolSyntax.dest_eq e
    val (oper,a,b) = binary l
    val (other,c,d) = binary r
    val _ = require (is_const oper andalso null (type_vars_in_term oper)
                     andalso aconv oper other andalso not (aconv x y)
                     andalso aconv a x andalso aconv b y andalso
                     aconv c y andalso aconv d x)
    val admitted = admitted_application candidate working (aconv oper)
    val found = ref NONE
    (* Count even hidden occurrences against uniqueness. Never lift
       through a blocked ancestor, or through a matched node. *)
    fun visit path tm =
      (candidate ();
       if not (is_comb tm) then ()
       else let val (f,z) = dest_comb tm in
         if is_comb f andalso aconv (rator f) oper then
           (case path of
                SOME lift =>
                  (require (not (isSome (!found)) andalso admitted tm);
                   found := SOME (lift,rand f,z);
                   visit NONE (rand f); visit NONE z)
              | NONE => miss ())
         else case path of
             SOME lift =>
               if admitted tm then
                 (visit (SOME (fn eq =>
                    (candidate (); lift (Thm.AP_THM eq z)))) f;
                  visit (SOME (fn eq =>
                    (candidate (); lift (Thm.AP_TERM f eq)))) z)
               else (visit NONE f; visit NONE z)
           | NONE => (visit NONE f; visit NONE z)
       end)
    val _ = visit (SOME I) w
    val (lift,u,v) = case !found of SOME one => one | _ => miss ()
    val _ = require (not (aconv u v))
    val _ = (application (); normalization ())
    val eq = lift (Thm.SPEC v (Thm.SPEC u law))
  in Tactical.CONV_TAC (K eq) goal ctxt end

fun isolated_argument allowed ([],_) [arg] =
      if is_bounded arg andalso allowed () then SOME arg else NONE
  | isolated_argument _ _ _ = NONE

fun with_final_rewrite spell close budget ss goal ctxt run =
  let
    (* Later readings can have equal statements but different handles.
       Never swap the binding that owns the observation. *)
    val first = ref NONE
    val spelling = ref NONE
    val multiple = ref false
    val refused = searchBudget.refused_since budget
    fun observe (BoundSimplification
          {checkpoint,own_budget,familiar,initial,
           rules=SuppliedRuleBinding data,...}) =
      if isSome (!spelling) then multiple := true
      else if not (isSome (!first)) andalso
         own_budget andalso familiar andalso isSome checkpoint andalso
         null (#controls data) andalso null (!(callback_bindings ())) andalso
         not (isSome (clasetLib.reading_budget ctxt)) then
        case (#witnessed data,#counters data) of
            (_::_,[]) => (#pending data := Watching; first := SOME data)
          | ([],[counter]) =>
              (case (spell,#rules data,#originals data) of
                   (SOME arg,[(original,[source])],[_]) =>
                     if !counter = 1 then
                       (#pending data := Spelling [];
                        spelling := SOME (counter,#pending data,initial,
                                          arg,original,source))
                     else ()
                 | _ => ())
          | _ => ()
      else ()
    val ordinary = Returned (run observe) handle e as HOL_ERR _ => Raised e
    fun original () = answer_of ordinary
    fun present rejection =
      case !spelling of
          SOME (counter,pending,working,arg,rule,source) =>
            (case !pending of
                 Spelling readings =>
                   if !multiple orelse !counter <> 0 orelse
                      isSome (refused ()) orelse cutting_growth ()
                   then original ()
                   else
                     let fun attempt () = witnessed_allowance budget
                           witnessed_share witnessed_share
                           (fn () => spell_once budget ss working arg rule
                              source readings rejection goal ctxt)
                     in
                       case outcome budget attempt of
                           Returned result => result
                         | _ => original ()
                     end
               | _ => original ())
        | _ => original ()
    fun unchanged () = case ordinary of
        Returned (gs,_) => boolSyntax.goals_eq gs [goal]
      | _ => false
  in
    case Option.map (fn data => (!(#pending data),#rules data)) (!first) of
        SOME (Parent seen,rules) =>
          if proved ordinary orelse not (unbounded_rewrites ss)
          then original ()
          else
            (case outcome budget (fn () => witnessed_allowance budget
                    witnessed_share witnessed_share
                    (fn () => erase_witness budget rules seen goal ctxt)) of
                 Returned (result as (gs,_)) =>
                   if null gs orelse not close andalso unchanged ()
                   then result else original ()
               | _ => original ())
      | _ =>
          if not (isSome (!spelling)) then original ()
          else case ordinary of
              Raised (HOL_ERR reason) => present (SOME reason)
            | Returned _ => if not close andalso unchanged ()
                            then present NONE else original ()
            | _ => original ()
  end

fun standalone_simp private_call name bound ss arguments =
  private_simplification (failing_when_spent name
    (fn guard => fn goal => fn ctxt =>
    let
      val budget = normalization_budget ()
      fun make observe resolved _ base current ctxt =
        let
          val state as BoundSimplification
                {rules = SuppliedRuleBinding data, ...} =
            simp_state true ctxt budget base resolved
          val _ = observe state
          fun step viewed state =
            let
              val pass = bound budget viewed state
              fun record g env =
                let val answer as (gs,_) = pass g env in
                  (case !(#pending data) of
                       Spelling seen => #pending data :=
                         Spelling ((viewed,g,gs,NONE)::seen)
                     | _ => ());
                  answer
                end
              val normal = case !(#pending data) of
                  Spelling _ => record
                | _ => pass
            in
              if viewed orelse null (#witnessed data) orelse
                 not (null (#controls data)) orelse
                 not (null (#counters data)) orelse
                 #limited (traversal_flags base) then normal
              else inspecting_witnesses budget normal
            end
        in
          with_read_conditions (fn () => []) base (K private_call) state
            (simp_with_state step state resolved) current ctxt
        end
    in
      guard budget (fn () =>
        resolved_simp
          (fn resolved => fn current => fn ctxt =>
            with_final_rewrite (isolated_argument (K true) current arguments)
              false budget ss current ctxt
              (fn observe => sum_reading private_call true budget ss resolved
                                (make observe resolved) current ctxt))
          arguments goal ctxt)
    end))

fun full_simp private_call =
  standalone_simp private_call "asm_full_simp"
    (fn budget => fn viewed => fn state =>
      let
        val BoundSimplification {rules=SuppliedRuleBinding data,...} = state
        val selection = List.filter is_assumption_control (#controls data)
      in
        Tactical.THEN
          (asm_full_simp_bound viewed state,
           Tactical.TRY (from_selected selection
             (close_by_parts_of_assumption budget)))
      end)
val asm_full_simp = full_simp true
val safe_asm_full_simp =
  standalone_simp false "safe_asm_full_simp" (K safe_asm_full_simp_bound)

(* This wrapper passes the arguments on unprepared. A named fragment
   can install counted rewrites too. *)
fun cascade_safe_simp policy ss arguments =
  let
    fun may_count th =
      case markerLib.dest_directive (strip_requirements th) of
          SOME (markerLib.DBounded _) => true
        | SOME (markerLib.DFRAG _) => true
        | _ => false
    val base = if simpset_counts_uses ss orelse List.exists may_count arguments
               then ss else remembering_simpset ss
  in
    simplifying_goal ss
      (simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST
         policy {safe = true} cascade_simp_config base arguments)
  end

(* A search simplifies the same goal at many of its nodes: every branch
   that the same rule leaves with the same premises meets it again, and a
   failed contradiction leaves [F] under the same assumptions over and
   over.  The simplifier answers a goal the same way each time, so the
   wrapper of one invocation keeps each goal's answer, and a failure as
   well as a result. *)
datatype simplified = Simplified of goal list * validation | Unchanged of exn

fun simplified simplify goal ctxt =
  Simplified (simplify goal ctxt)
  handle e as HOL_ERR _ => Unchanged e

fun result_of (Simplified result) = result
  | result_of (Unchanged e) = raise e

fun same_simplified (Simplified (goals, _), Simplified (goals', _)) =
      boolSyntax.goals_eq goals goals'
  | same_simplified (Unchanged _, Unchanged _) = true
  | same_simplified _ = false

fun goal_compare ((asl, w), (asl', w')) =
  Lib.list_compare Term.compare (w :: asl, w' :: asl')

fun remembered_simplification simplify =
  let
    val answers = ref (Redblackmap.mkDict goal_compare)
    val answer = simplified simplify
  in
    fn goal => fn ctxt =>
      let
        val outcome =
          case Redblackmap.peek (!answers, goal) of
              SOME (context, outcome) =>
                if Portable.pointer_eq (context, ctxt) then outcome
                else answer goal ctxt
            | NONE => answer goal ctxt
        val _ = answers := Redblackmap.insert (!answers, goal, (ctxt, outcome))
      in
        result_of outcome
      end
  end

(* The simplification of the goals of one search that has no work budget of
   its own.  It is prepared once, so that what it finds out about a side
   condition serves the goals to come. With [anew] even a goal that
   continues a rewrite chain gets fresh counts for the theorem arguments.
   Rebuilding the state does not renew a bounded rewrite in the incoming
   simpset: that count belongs to its installation.

   An assumption that sends the simplifier astray would use up a whole
   normalization budget at each goal that has it.  So [simplify] gives a
   goal a small allowance, more than nearly every simplification that ends
   takes, and [whole] gives a whole budget to one that this was too little
   for, where the search comes to that.  If the plain allowance is too
   little for the first goal, it has a whole budget at once where the goals
   that the search splits it into, its [pieces], would repeat the work.
   They do if what they share is long, and if one of them is split again:
   it is simplified before each split.

   The [left] of a call's [whole_budgets] is what the simplifications that
   are cut off, or end and leave their goal as it was, may still use in
   all.  Once it is spent no goal can have its long simplification, and the
   allowance is smaller.  So a call ends without charging the budget of a
   second reading, which would count twice what a long simplification takes.

   Where it rewrites nothing, a simplification still takes [reading_units]
   for each atom and abstraction of the goal.  A goal may use twice that
   where that is more than the allowance, or twice what a simplification of
   this search took for each that needed more than the allowance and
   changed its goal.  One that needed less says nothing about larger goals:
   what it took need not come from the size of its goal.  With
   [~(?x. x IN s UNION t /\ x < n) ==> (g n = 0)] cited, goals of 11 to 29
   atoms would raise the allowance of each other, and the budget would be
   spent before the search reaches the proof.

   A goal that is cut off stays as it was, and so its parts come back in
   the goals of the search.  One made of nothing else has the small
   allowance alone, or each remainder of a long conjunction would use as
   much in vain as the conjunction did.  One that still has them all waits
   for its long simplification.  Where a whole budget was too little, or
   none is left, it gets none, and has the small allowance as well: what it
   has beside those parts may contradict one of them.  [given_up] holds the
   parts of the goals for which a whole budget was too little.

   A simplification that takes a goal apart does not normalise it, so a
   search makes it a step of its own: [apart] holds of those goals.  It does
   so only where the goals are smaller in all than the goal was.  Eight
   disjunctions among the assumptions give 256 goals, and where the search
   can do without the cases that would be a poor step.  The work was then
   in vain, as it is where a goal stays as it was.  [in_vain] holds the
   parts of those goals: a first goal that has them all, a cited fact
   beside them say, has its whole budget only when the search comes to
   it.  A goal made only of such parts has the small allowance, as those of
   a goal that was cut off have. *)
fun goal_parts (asl, w) =
  let
    fun add (tm, parts) =
      if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm orelse
         boolSyntax.is_imp_only tm
      then add (rand tm, add (boolSyntax.lhand tm, parts))
      else if boolSyntax.is_neg tm then add (rand tm, parts)
      else if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm then
        let val (_, body) = dest_abs (rand tm) in add (body, parts) end
        handle HOL_ERR _ => HOLset.add (parts, tm)
      else HOLset.add (parts, tm)
  in List.foldl add empty_tmset (w :: asl) end

fun size_of goals =
  List.foldl (fn (goal, n) => clasetGoal.goal_size goal + n) 0 goals

fun counts_uses ss arguments =
  List.exists is_bounded arguments orelse simpset_counts_uses ss

val goal_allowance = 10000
val reading_units = 22
val spent_allowance = 3000
type whole_budgets =
  {left : int ref, given_up : term HOLset.set list ref,
   in_vain : term HOLset.set list ref, original : root_turn option}
fun allowances original : whole_budgets =
  {left = ref 1000000, given_up = ref [], in_vain = ref [],
   original = original}
fun whole_budgets () = allowances NONE

(* Observe the existing beta pass. Only it can tell us that a later
   scan of both existential bodies will fit, even on a suspended term.
   The closing attempt pays for the scan from the remaining allowance. *)
fun witness_budgets (goal as (asl,w)) =
  if null asl orelse not (boolSyntax.is_exists w) then whole_budgets ()
  else allowances (SOME {input=goal,paid=ref true,scanned=ref false})

(* A search that comes after others of its call may find the total spent.  It
   has this much of it all the same: with eight disjunctions among the
   assumptions, simplifications into 256 goals spend the total, and the
   search that follows proves the goal with eight that close theirs. *)
val search_reserve = 125000

fun begin_search ({left, ...} : whole_budgets) =
  left := Int.max (!left, search_reserve)

fun search_simp
      {cascade, anew, pieces, spent,
       budgets = {left, given_up, in_vain, original} : whole_budgets}
      ss arguments =
  let
    val bound =
      if cascade then cascade_safe_simp_bound else safe_asm_full_simp_bound
    fun same (ctxt, theorems) (ctxt', theorems') =
      Portable.pointer_eq (ctxt, ctxt') andalso
      same_theorems theorems theorems'
    val too_long = ref (HOLset.empty goal_compare)
    val taken_apart = ref (HOLset.empty goal_compare)
    val cut_off = ref []
    val rate = ref reading_units
    val first = ref true
    val bounded = List.filter is_bounded arguments
    val redexes = redexes_of bounded
    (* A state counts the uses of the bounded rewrites given.  A goal has
       them all, unless it has a term that an earlier use made and that such
       a rewrite may rewrite again: that goal goes on with the uses left
       then, so that a commutative law or an unfolding comes to an end.
       With [anew] every goal has them all. *)
    fun states make =
      let
        fun new_state () =
          let
            val made = ref []
            fun compute key =
              let
                val state = make key
                val counters =
                  map (fn counter => (counter, !counter)) (counters_of state)
              in made := counters @ !made; state end
          in
            {state = memoUtil.bounded_memo 4 same compute,
             touched = fn () => List.exists (fn (r, n) => !r <> n) (!made),
             used_up = fn () => List.exists (fn (r, _) => !r = 0) (!made)}
          end
        val unused = ref (new_state ())
        val made_terms = ref (Redblackmap.mkDict Term.compare)
        fun fresh () =
          (if #touched (!unused) () then unused := new_state () else ();
           !unused)
        fun parts_of (asl, w) = w :: asl
        fun state_for terms =
          if anew then fresh ()
          else
            case List.mapPartial
                   (fn tm => Redblackmap.peek (!made_terms, tm))
                   (HOLset.listItems terms) of
                [] => fresh ()
              | (left as {state = _, touched = _, used_up}) :: _ =>
                  (if used_up () then spent () else (); left)
        (* The terms made are those that the parts of the goal have which
           were rewritten and did not have before.  If there is the same
           there as before, the terms were only exchanged. *)
        fun made_in before_it after_it =
          let
            fun others parts parts' =
              List.filter (fn tm => not (boolSyntax.tmem tm parts')) parts
            val there = redexes (others after_it before_it)
            val gone = redexes (others before_it after_it)
          in
            if HOLset.equal (there, gone) then there
            else HOLset.difference (there, gone)
          end
        fun note (state as {state = _, touched, used_up = _}) goal goals =
          if anew orelse not (touched ()) then ()
          else
            List.app
              (HOLset.app
                 (fn tm =>
                   made_terms := Redblackmap.insert (!made_terms, tm, state)) o
               made_in (parts_of goal) o parts_of)
              goals
      in
        if anew andalso counts_uses ss [] then
          {fresh = fn () => make, for = fn _ => (make, fn _ => ())}
        else if null bounded then
          let val {state, ...} = new_state ()
          in {fresh = fn () => state, for = fn _ => (state, fn _ => ())} end
        else
          {fresh = #state o fresh,
           for = fn goal =>
             let val state = state_for (redexes (parts_of goal))
             in (#state state, note state goal) end}
      end
    fun prepare () =
      let
        val budget =
          searchBudget.create
            {candidates = NONE, applications = NONE, normalization = SOME 0}
        val limit = ref 0
        fun used () = #normalization (searchBudget.usage budget)
        (* What the goal before has left over is not for the next. *)
        fun allow units =
          (searchBudget.charge_many budget searchBudget.Normalization
             (!limit - used ());
           searchBudget.extend budget searchBudget.Normalization units;
           limit := !limit + units)
      in
        {budget = budget, used = used, allow = allow,
         states = states
                   (fn (ctxt, resolved) =>
                      let
                        val state = simp_state false ctxt budget ss resolved
                        val BoundSimplification {root,...} = state
                      in root := original; state end)}
      end
    val growing = prepare ()
    (* The attempt that cuts growing terms has a budget of its own, as it has
       in the other simplifications. *)
    val cut = prepare ()
    fun attempt {budget, used, allow, states = {fresh, for = state_for}}
          {units, free} goal ctxt =
      let
        val _ = allow units
        val before_goal = used ()
        fun simplify bound state resolved current ctxt =
          simp_with_state bound (state (ctxt, resolved)) resolved current ctxt
        (* The assumptions come first in a simplification, and would take the
           uses of a bounded rewrite that the conclusion needs. *)
        fun conclusion_alone () =
          let
            val refused = searchBudget.refused_since budget
            val closed =
              searchBudget.on_refusal budget (K NONE) (fn () =>
                case giving_back budget (fn () =>
                       resolved_simp
                         (simplify conclusion_simp_bound (fresh ()))
                         arguments goal ctxt) of
                    answer as ([], _) => SOME answer
                  | _ => NONE)
              handle HOL_ERR _ => NONE
          in
            if not (isSome closed) andalso isSome (refused ()) then
              allow units
            else ();
            closed
          end
        val closed = if null bounded then NONE else conclusion_alone ()
        val (state, note_made) = state_for goal
        val refused = searchBudget.refused_since budget
        fun taken () = used () - before_goal
        fun count free = left := !left - Int.max (0, taken () - free)
        val outcome =
          keeping_answers_unless (isSome o refused)
            (fn () =>
               giving_back budget (fn () =>
                 Simplified
                   (case closed of
                        SOME answer => answer
                      | NONE =>
                          resolved_simp (simplify bound state) arguments goal
                            ctxt)
                 handle error as HOL_ERR _ => Unchanged error))
          handle error => searchBudget.raise_after (fn () => count free) error
        val _ =
          case outcome of
              Simplified (goals, _) => note_made goals
            | Unchanged _ => ()
        (* A simplification can end, having taken for unprovable a condition
           that the budget cut off. *)
        val limit =
          case outcome of
              Simplified ([], _) => NONE
            | _ => refused ()
        val changed =
          case outcome of
              Simplified ([left], _) => goal_compare (left, goal) <> EQUAL
            | Simplified _ => true
            | Unchanged _ => false
        val achieved =
          changed andalso
          (case outcome of
               Simplified (goals as _ :: _ :: _, _) =>
                 size_of goals < size_of [goal]
             | _ => true)
        fun learn_rate () =
          rate := Int.max (!rate, taken () div clasetGoal.goal_size goal)
        val _ =
          if isSome limit then count free
          else if taken () <= goal_allowance then ()
          else
            (if changed then learn_rate () else ();
             if achieved then ()
             else
               (count (Int.min (free, goal_allowance));
                in_vain := goal_parts goal :: !in_vain))
      in
        case (limit, outcome) of
            (SOME limit, _) => raise limit
          | (NONE, Simplified (answer as (goals, _))) =>
              (if achieved andalso length goals > 1 then
                 taken_apart := HOLset.add (!taken_apart, goal)
               else ();
               answer)
          | (NONE, Unchanged error) => raise error
      end
    fun leave goal =
      (spent ();
       too_long := HOLset.add (!too_long, goal);
       raise ERR "search_simp" "work budget spent without a proof")
    exception Spent
    fun try allowed goal ctxt =
      cutting_growth_when_spent (fn _ => raise Spent) (fn guard =>
        let val state = if cutting_growth () then cut else growing
        in guard (#budget state) (fn () => attempt state allowed goal ctxt)
        end)
    fun leave_cut_off {units, free = _} goal =
      let val parts = goal_parts goal
      in
        cut_off := parts :: !cut_off;
        if units >= normalization_limit then
          given_up := parts :: !given_up
        else ();
        leave goal
      end
    fun within allowed goal ctxt =
      try allowed goal ctxt
      handle Spent => leave_cut_off allowed goal
    fun has_all goals goal =
      not (null goals) andalso
      let val parts = goal_parts goal
      in List.exists (fn cut => HOLset.isSubset (cut, parts)) goals end
    fun piece goal =
      let
        val parts = goal_parts goal
        fun within long = HOLset.isSubset (parts, long)
      in List.exists within (!cut_off) orelse List.exists within (!in_vain) end
    fun allowance goal =
      if !left <= 0 then spent_allowance
      else if piece goal orelse has_all (!given_up) goal then goal_allowance
      else
        Int.max (goal_allowance,
          Int.min (2 * !rate * clasetGoal.goal_size goal,
                   Int.min (normalization_limit, goal_allowance + !left)))
    fun too_long_alone goal ctxt =
      (ignore
         (try {units = goal_allowance, free = goal_allowance} goal ctxt);
       false)
      handle Spent => true
           | HOL_ERR _ => false
    fun repeated [] _ = false
      | repeated ((asl, w) :: others) ctxt =
          List.exists (not o null o pieces) ((asl, w) :: others) orelse
          let
            fun in_all assumption =
              List.all (List.exists (aconv assumption) o #1) others
            val shared =
              (List.filter in_all asl,
               if List.all (fn (_, w') => aconv w w') others then w
               else boolSyntax.F)
          in too_long_alone shared ctxt end
    (* A large goal may use up a large allowance in vain, so whether the
       work would be repeated is asked before.  A goal that was cut off and
       is not split is followed by one that has all its parts, which is
       the first in its place. *)
    fun simplify_first goal ctxt =
      let
        val units = allowance goal
        val small =
          {units = units,
           free = if null (!cut_off) then units else goal_allowance}
        val all =
          {units = normalization_limit, free = normalization_limit}
        fun whole_if_repeated otherwise =
          let val parts = pieces goal
          in
            if null parts then () else first := false;
            if not (has_all (!in_vain) goal) andalso repeated parts ctxt then
              within all goal ctxt
            else otherwise ()
          end
        fun ended result = (first := false; result)
      in
        if has_all (!cut_off) goal then
          whole_if_repeated (fn () => leave goal)
        else if units > goal_allowance then
          whole_if_repeated (fn () => ended (within small goal ctxt))
        else
          ended (try small goal ctxt)
          handle Spent =>
            whole_if_repeated (fn () => leave_cut_off small goal)
      end
    fun simplify goal ctxt =
      let val hopeless = has_all (!given_up) goal
      in
        if !first andalso not hopeless then simplify_first goal ctxt
        else if not hopeless andalso !left > 0 andalso
                has_all (!cut_off) goal
        then leave goal
        else
          (first := false;
           within {units = allowance goal, free = goal_allowance} goal ctxt)
      end
    fun long goal =
      !left > 0 andalso HOLset.member (!too_long, goal) andalso
      not (has_all (!given_up) goal)
    fun whole goal =
      if long goal then
        within {units = Int.min (normalization_limit, !left), free = 0} goal
      else raise ERR "search_simp" "not a goal left for a whole budget"
  in
    {simplify = remembered_simplification simplify,
     whole = remembered_simplification whole, long = long,
     apart = fn goal => HOLset.member (!taken_apart, goal)}
  end

(* [commuted] is the alternative a goal's commuting instances give: see
   [with_permutation_instances_controlled].  It is offered where the step
   it wraps offers nothing.  Commuting a redex and taking a step commute,
   so offered beside every step it would put the same states below each
   of them twice; where a step applies the search goes on below it, and
   the commuted goal is offered where the steps run out. *)
fun simp_wrapper (simplify, commuted) =
  clasetLib.add_unsafe_alternatives
    ("asm_full_simp_tac",
     NTactical.NCHANGED (NTactical.LIFT simplify),
     NTactical.NCHANGED (NTactical.LIFT commuted))

(* The simplifications of a search, as [simp_wrapper] takes them: [add]
   gives a claset the wrapper.  [notes] holds what the search has asked and
   been answered since [notes] was last emptied, newest first, and
   [answers_alike] says whether these simplifications have the same
   answers. *)
type noted_simplification =
  {commuted : bool,goal : goal,answer : simplified}
type search_simplification =
  {add : clasetLib.claset -> clasetLib.claset,
   notes : noted_simplification list ref,
   answers_alike : noted_simplification list -> Context.t -> bool}

fun search_simplification (plain, commuted) : search_simplification =
  let
    val plain = remembered_simplification plain
    val commuted = remembered_simplification commuted
    fun answer is_commuted =
      simplified (if is_commuted then commuted else plain)
    val notes = ref []
    fun noting is_commuted goal ctxt =
      let val result = answer is_commuted goal ctxt
      in
        notes := {commuted=is_commuted,goal=goal,answer=result} :: !notes;
        result_of result
      end
    fun answers_alike noted ctxt =
      List.all
        (fn {commuted, goal, answer=earlier} =>
          same_simplified (earlier, answer commuted goal ctxt)) noted
  in
    {add=simp_wrapper (noting false, noting true),notes=notes,
     answers_alike=answers_alike}
  end

(* Drivers that differ in their simplifications alone make the same search
   of a goal one after the other, and [failures] holds the goals where one
   has failed.  Where the next has the same answers from its simplifier as
   that one had, its search would take the same steps, and fails without
   taking them.  Its simplifier is asked in the order of that search, so
   that up to the first answer that differs it does only what its own
   search does.  Check the claset before [add]: a caller's wrapper can
   resume a suspended search on its next turn, even if the simplifier
   answers as before.  Its failure says nothing about the next turn. *)
fun unless_repeated cs failures
      ({notes,answers_alike,...} : search_simplification) search goal ctxt =
  let
    fun repeats (goal', noted) =
      boolSyntax.goal_eq goal goal' andalso answers_alike noted ctxt
  in
    if clasetLib.has_wrappers cs then (notes := []; search goal ctxt)
    else if List.exists repeats (!failures) then
      raise ERR "unless_repeated" "the search has failed on this goal"
    else
      (notes := [];
       search goal ctxt
       handle e as HOL_ERR _ =>
         (failures := (goal, List.rev (!notes)) :: !failures; raise e))
  end

fun add_safe_simp_wrapper_tactic simplify =
  clasetLib.add_safe_fallback ("safe_asm_full_simp_tac",
    NTactical.NCHANGED (NTactical.LIFT simplify))

fun search_simplification_bound viewed state =
  search_simplification
    (asm_full_simp_bound viewed state,
     instance_simp_bound CommutedInstances viewed state)

fun add_safe_simp_wrapper_bound viewed state =
  add_safe_simp_wrapper_tactic (cascade_safe_simp_bound viewed state)

(* Each application of the wrapped simplification allocates its own
   normalization budget, and one that spends it fails alone: the search
   goes on to its other steps. *)
fun add_simp_wrapper ss simp_args =
  simp_wrapper
    (full_simp false ss simp_args,
     standalone_simp false "add_simp_wrapper"
       (K (instance_simp_bound CommutedInstances)) ss simp_args)

fun add_safe_simp_wrapper ss simp_args =
  let
    fun wrapper step =
      NTactical.NORELSE
        (step,
         NTactical.NCHANGED
           (NTactical.LIFT
              (failing_when_spent "add_safe_simp_wrapper"
                 (fn guard => fn goal => fn ctxt =>
                    let val budget = normalization_budget ()
                    in guard budget (fn () => cascade_safe_simp
                         (abstraction_policy
                            (charge_normalization budget) ss simp_args)
                         ss simp_args goal ctxt)
                    end))))
  in
    clasetLib.add_safe_wrapper
      ("safe_asm_full_simp_tac", wrapper)
  end

fun iff_declaration name theorem =
  let
    val th = Drule.SPEC_ALL theorem
  in
    {rules = clasetLib.iff_rules name theorem, rewrite = th}
  end

(* The derived rules are internal to the [iff] declaration, so a clash among
   them is not a declaration the user can correct.  add_derived_rule keeps
   the diagnostics quiet, and gives each declaration its own copy of a rule
   two declarations happen to derive alike, so retracting one declaration
   cannot silently disarm another. *)
fun add_iff_rules rules cs =
  List.foldl
    (fn ((rule_spec, named_rule), current) =>
      clasetLib.add_derived_rule rule_spec named_rule current)
    cs rules

fun persistent_iff_name name = KernelSig.name_toString name

val normalise_iff_name = clasetLib.normalise_rule_name

(* Persistent iff views live below the source theorem's public name.  Simp's
   prefix deletion means that Excl/delsimps on [Thy.Name] still affect the iff
   rewrite, while the dotted private key lets remove_iff retract only its own
   contribution.  The private claset stem likewise cannot collide with the
   ordinary rule generated by a theorem called [Name_intro]. *)
val iff_view_name = clasetLib.iff_stem

fun iff_rule_name kname =
  iff_view_name (persistent_iff_name kname)

fun iff_simp_kname ({Thy, Name} : KernelSig.kernelname) =
  {Thy = Thy, Name = iff_view_name Name}

(* Simp deletion keys use the public "Thy.Name" spelling.  Claset and iff-db
   keys deliberately retain the kernel's "Thy$Name" spelling. *)
fun simp_delete_key ({Thy, Name} : KernelSig.kernelname) =
  Thy ^ "." ^ Name

(* The private name contains a dot, so this is a three-field simp key.  Such
   keys retain their explicit theory qualifier even for the current scratch
   theory, which is intentionally absent from [ancestry "-"]. *)
fun iff_simp_delete_key kname =
  simp_delete_key (iff_simp_kname kname)

(* The one spelling of an iff rule name, shared by the declaration path and
   by the theory finaliser: the kernel "Thy$Name" form, the public "Thy.Name"
   form, or a bare name resolved against [default_thy].  remove_iff records
   only the kernel form, so the [default_thy] fallback serves the finaliser's
   reading of a name it did not itself record. *)
fun iff_kname {default_thy} name =
  case String.fields (equal #"$") name of
      [thy, theorem] => {Thy = thy, Name = theorem}
    | _ =>
        (case String.fields (equal #".") name of
             [thy, theorem] => {Thy = thy, Name = theorem}
           | [theorem] => {Thy = default_thy, Name = theorem}
           | _ =>
               raise ERR "iff_kname" ("malformed iff name: " ^ name))

fun persistent_iff_kname name =
  iff_kname {default_thy = current_theory ()} name

(* The rules [iff_declaration] derived from [theorem] under [stem]: a
   conjunction derives several, one declaration for each conjunct. *)
fun remove_iff_rules stem theorem cs =
  List.foldl (fn (rule, cs) => clasetLib.remove_rule rule cs) cs
    (clasetLib.iff_rule_names stem theorem)

(* The simp stream is loaded before this later-registered iff stream, so a
   delsimps in the declaring theory would otherwise find the iff view
   resurrecting the named rewrite behind it.  The predicate makes such a
   removal persist, and both the declaration path and the finaliser apply
   it, so what a session ends with is what a descendant theory reloads.

   Only a theory-qualified removal counts.  A bare name is theory-agnostic
   in simp and matches by prefix, so honouring one here would let a
   delsimps aimed at an ancestor's rewrite silently suppress an unrelated
   local [iff] declaration that happens to share the theorem's name -- and
   the two delta streams carry no common ordering with which to tell the
   two apart.  remove_iff is the supported way to drop one's own
   declaration; a bare delsimps of it reaches the current session only. *)
fun theory_delsimped thyname =
  let
    val names =
      List.foldl
        (fn (ThmSetData.REMOVE name, names) => Symtab.update (name, ()) names
          | (_, names) => names)
        Symtab.empty
        (ThmSetData.theory_data {settype = "simp", thy = thyname})
  in
    fn (kname : KernelSig.kernelname) =>
      Symtab.defined names (simp_delete_key kname) orelse
      Symtab.defined names (iff_simp_delete_key kname)
  end

(* Installing and retracting a single declaration and installing a theory's
   whole batch are the same operation; the batched form is the only
   implementation.  [declarations] is in claset declaration order. *)
fun retract_persistent_iffs [] = ()
  | retract_persistent_iffs declarations =
      let
        fun remove_rules cs =
          List.foldl
            (fn ((kname, theorem), current) =>
              remove_iff_rules (iff_rule_name kname) theorem current)
            cs declarations
      in
        BasicProvers.temp_delsimps
          (map (iff_simp_delete_key o #1) declarations);
        clasetLib.augment_claset remove_rules
      end

(* The iff batch is a fragment of its own rather than one more contribution
   to the fragment BasicProvers names after the theory.  Sharing that name
   would leave Excl/ExclSF, diminish_srw_ss and exclude_ssfrags unable to
   address the [simp] and [iff] streams separately, and would let an
   exclusion already in force drop the whole batch unannounced. *)
fun iff_fragment_name thyname = thyname ^ "-iff"

fun install_persistent_iffs thyname declarations =
  let
    val delsimped = theory_delsimped thyname
    (* Reversed so that the most recent declaration takes precedence in the
       fragment, as successive single-declaration fragments do. *)
    val rewrites =
      List.rev
        (List.filter (fn (kname, _) => not (delsimped kname)) declarations)
    fun add_rules ((kname, theorem), cs) =
      add_iff_rules
        (#rules (iff_declaration (iff_rule_name kname) theorem)) cs
    val _ =
      if null rewrites then ()
      else
        BasicProvers.augment_srw_ss
          [simpLib.named_rewrites_with_names (iff_fragment_name thyname)
             (map
                (fn (kname, theorem) =>
                  (iff_simp_kname kname, Drule.SPEC_ALL theorem))
                rewrites)]
  in
    if null declarations then ()
    else
      clasetLib.augment_claset
        (fn cs => List.foldl add_rules cs declarations)
  end

fun retract_iff_declaration declaration =
  retract_persistent_iffs [declaration]

fun install_persistent_iff kname theorem =
  install_persistent_iffs (#Thy kname) [(kname, theorem)]

(* The value of every persistent declaration stream here ([iff],
   [iff_bottom_up], [simp_bottom_up]): the source theorems whose views are
   currently installed, keyed by their kernel names.  Only the source
   theorem is persistent. *)
fun apply_named_delta delta table =
  case delta of
      ThmSetData.ADD (kname, theorem) =>
        Symtab.update (persistent_iff_name kname, theorem) table
    | ThmSetData.REMOVE name =>
        Symtab.delete_safe (normalise_iff_name name) table

(* Resolve against the declarations currently installed rather than against
   the current theory.  Removing an ancestor's declaration by its plain name
   is the ordinary case, and defaulting the theory part to the current
   theory would name nothing and retract nothing, silently.  Resolving here
   also settles the name before it reaches the delta stream: a descendant
   theory replays the recorded name, so an unknown or ambiguous one would
   otherwise be replayed as a no-op by every descendant in turn. *)
fun resolve_installed
      {data : thmTable.table thmTable.data, label, caller} name =
  let
    val installed = Symtab.keys (#get_global_value data ())
    fun denotes candidate =
      candidate = name orelse
      (case String.fields (equal #"$") candidate of
           [thy, theorem] => theorem = name orelse thy ^ "." ^ theorem = name
         | _ => false)
  in
    case List.filter denotes installed of
        [resolved] => resolved
      | [] =>
          raise ERR caller
            ("no [" ^ label ^ "] declaration named " ^ name ^
             " is installed")
      | candidates =>
          raise ERR caller
            ("ambiguous [" ^ label ^ "] name " ^ name ^ ": " ^
             String.concatWith ", " candidates)
  end

fun remove_declaration {data, label, caller, apply_to_global} name =
  let
    val delta =
      ThmSetData.REMOVE
        (resolve_installed {data = data, label = label, caller = caller} name)
  in
    #record_delta data delta;
    #update_global_value data (apply_to_global delta)
  end

(* Retraction only ever applies to a name the db records as installed.
   Skipping it otherwise avoids a whole-history rebuild of the global
   simpset for every declaration replayed at theory load. *)
fun apply_iff_to_global delta db =
  let
    fun retract_if_present kname =
      case Symtab.lookup db (persistent_iff_name kname) of
          SOME theorem => retract_iff_declaration (kname, theorem)
        | NONE => ()
    val _ =
      case delta of
          ThmSetData.ADD (name, theorem) =>
            (retract_if_present name;
             install_persistent_iff name theorem)
        | ThmSetData.REMOVE name =>
            retract_if_present
              (persistent_iff_kname (normalise_iff_name name))
  in
    apply_named_delta delta db
  end

(* Loading a theory resolves repeated declarations by their final event.
   Final-touch order preserves the recency tie-break of sequential replay. *)
fun iff_finaliser {thyname} deltas db =
  let
    fun delta_info (ThmSetData.ADD (kname, theorem)) =
          (kname, SOME (kname, theorem))
      | delta_info (ThmSetData.REMOVE name) =
          (iff_kname {default_thy = thyname} name, NONE)

    (* Scanning from the right keeps each name's final event, in the order
       those final events occur.  That is the recency order sequential
       replay would leave behind, at one pass over the deltas. *)
    fun remember (delta, (seen, touched)) =
      let
        val (kname, state) = delta_info delta
        val key = persistent_iff_name kname
      in
        if Symtab.defined seen key then (seen, touched)
        else (Symtab.update (key, ()) seen, (kname, state) :: touched)
      end

    val (_, touched) = List.foldr remember (Symtab.empty, []) deltas
    val stale =
      List.mapPartial
        (fn (kname, _) =>
          Option.map (fn theorem => (kname, theorem))
            (Symtab.lookup db (persistent_iff_name kname)))
        touched
    val live = List.mapPartial #2 touched
  in
    retract_persistent_iffs stale;
    install_persistent_iffs thyname live;
    List.foldl
      (fn (delta, current) => apply_named_delta delta current)
      db deltas
  end

(* ------------------------------------------------------------------
   An [iff] whose rewrite may only run once its subject is normalized
   ------------------------------------------------------------------ *)

(* [not_None_eq] reads an arbitrary option through a constructor: the
   subject of its left side [x <> NONE] is a pattern variable, so the rule
   is about every term of the type.  Isabelle declares it [iff] and its
   simplifier rewrites the innermost redex first, so the rule is only ever
   offered a subject already in normal form.  HOL4's rewrites the outermost
   redex first, so a rule of that shape fires above every rule about the
   subject's own head, and its right side re-embeds the subject where none
   of them match: [(m ++ n) x <> NONE] becomes the stuck
   [?y. (m ++ n) x = SOME y], where Isabelle rewrites the inner [= NONE] by
   [map_add_None] and reaches the disjunction that discharges it.

   A low-priority reducer is what the traversal reaches only once the
   rewrites and the descent have both left a node alone, which is the order
   Isabelle applies such a rule in: on the term above it yields
   [n x = NONE ==> ?y. m x = SOME y], and on a subject that is a variable
   it yields what the rewrite did.  So the declaration differs from [iff]
   in where its simpset half goes and nowhere else -- the claset halves are
   the same derived rules, under the same names.

   The rewrite is not a named simpset entry, so [delsimps] does not address
   it; [remove_iff_bottom_up] retracts a declaration, as [remove_iff] does
   for [iff]. *)

(* A reducer rewriting with [rewrites] as the simplifier matches its own
   rewrites.  Isabelle's laws of this kind are higher-order patterns --
   [all_simps] reads a body as [P x] -- and a first-order matcher offers
   them only a body that is literally a variable applied to the bound one,
   so the rule would be silently inert on every other goal. *)
fun ho_rewrite_reducer name rewrites =
  let
    (* A conditional equation sees an already normal subject. Do not
       try it again on a nonempty rewrite-condition stack: one test
       could otherwise visit a nested difference exponentially often.
       Use the ordinary conditional matcher, limit and term order. *)
    fun prepare rewrite =
      let
        val _ = if is_bounded rewrite then
                  raise ERR "ho_rewrite_reducer" "bounded bottom-up rule"
                else ()
        val th = Drule.SPEC_ALL rewrite
        val (conditions,equation) = boolSyntax.strip_imp_only (concl th)
        val convert =
          if null conditions then Lib.K (Conv.HO_REWR_CONV th)
          else
            let
              val rule = Cond_rewr.prepare (name,th) BoundedRewrites.UNBOUNDED
              val apply = #configured (Cond_rewr.runners rule)
            in
              fn config =>
                if null (#stack config) then apply config else Conv.NO_CONV
            end
      in (boolSyntax.lhs equation,convert) end
    (* Prepare the matchers once, at the first reduction attempt.  The
       traversal offers the reducer every node, so a net picks the rules
       whose left-hand side can match, tried in declaration order. *)
    val net = Susp.delay (fn () =>
      List.foldl
        (fn ((index, rewrite), net) =>
          let val (subject,convert) = prepare rewrite
          in
            Ho_Net.enter
              (Term.free_varsl (Thm.hyp rewrite),subject,(index,convert)) net
          end)
        Ho_Net.empty
        (Lib.enumerate 0 rewrites))
  in
    Traverse.CONFIG_REDUCER
      {name = SOME name,
       initial = bottom_up_context rewrites,
       addcontext = fn (context, _) => context,
       apply = fn {solver,stack,cond_depth,term_ord,...} => fn term =>
         let
           fun convert (_,rule) =
             rule {solver=solver, stack=stack, cond_depth=cond_depth,
                   term_ord=term_ord}
         in
           case Ho_Net.lookup term (Susp.force net) of
               [] => raise ERR "ho_rewrite_reducer" "no rule matches"
             | [candidate] => convert candidate term
             | candidates =>
                 Conv.FIRST_CONV
                   (map convert (Listsort.sort
                      (fn (a, b) => Int.compare (#1 a, #1 b)) candidates))
                   term
         end}
  end

fun ho_rewrite_fragment name rewrites =
  simpLib.name_ss name
    (simpLib.dproc_ss (ho_rewrite_reducer name rewrites))

(* The same reducer for a rule installed for one invocation rather than
   declared. *)
val normalised_subject_fragment_name = "clasimp-normalised-subject"

fun normalised_subject_fragment rewrites =
  ho_rewrite_fragment normalised_subject_fragment_name rewrites

(* The declarations, as the bottom-up tables below list them.  One
   fragment carries both: [simp_bottom_up] is [iff_bottom_up] without the
   claset halves -- Isabelle states a law whose subject must be normal as
   [simp] as well as as [iff], and a rule the source declares [simp] may
   not seed the claset. *)
val bottom_up_rewrites : thm list Context.Data.slot = Context.Data.new
  {name = "clasimp.iff_bottom_up", empty = [],
   pp = fn _ => "<iff bottom-up declarations>"}

val simp_bottom_up_rewrites : thm list Context.Data.slot = Context.Data.new
  {name = "clasimp.simp_bottom_up", empty = [],
   pp = fn _ => "<simp bottom-up declarations>"}

(* The declarations live in srw_ss.  The fragment closes over the rules
   declared when it is built, and a declaration or retraction that changes
   them replaces it there, so a context's srw_ss carries that context's
   declarations: a proof reads them from the context it runs in, the
   reducer reads nothing ambient, and every cache keyed on the simpset
   follows them.  The simpsets derived here take the fragment as a layer
   of their own ([layered_srw_derivation]).

   Replacing removes the fragment from the srw_ss history, which
   diminish_srw_ss does, and adds its successor.  Deleting it with -*
   instead would leave a deletion event in the history, and every
   simpset rebuilt from that history (filter_rewrites, once per rule a
   proof transports) would replay it over the whole net.  Removal forces
   an uninitialised srw_ss state, so it is done only when the state holds
   the fragment, applied or queued.  Neither update records a simp delta:
   the bottom-up tables record the declarations, and their replay
   installs the fragment again. *)
(* The order solver receives normal operands. Even a simpset with no
   subgoaler must not walk them again on each enclosing operator. *)
val flat_cong = Thm.REFL (boolSyntax.lhs (concl
  (Drule.SPEC_ALL linarithSeedTheory.FlatOrder_def)))
fun bottom_up_fragment rewrites =
  simpLib.SSFRAG
    {name=SOME bottom_up_fragment_name, ac=[], convs=[], filter=NONE,
     rewrs=[], congs=[flat_cong],
     dprocs=[ho_rewrite_reducer bottom_up_fragment_name rewrites]}

fun bottom_up_fragment_present () =
  let
    val (sset, _, updates) = BasicProvers.simpset_state ()
    fun queued (BasicProvers.ADD_SSFRAG fragment) =
          simpLib.frag_name fragment = SOME bottom_up_fragment_name
      | queued (BasicProvers.REMOVE_RWT _) = false
  in
    Lib.mem bottom_up_fragment_name (simpLib.ssfrag_names_of sset) orelse
    List.exists queued updates
  end

fun replace_bottom_up_fragment () =
  let
    val ctxt = Context.snapshot ()
    val rewrites =
      Context.Data.get bottom_up_rewrites ctxt @
      Context.Data.get simp_bottom_up_rewrites ctxt
  in
    if bottom_up_fragment_present () then
      BasicProvers.diminish_srw_ss [bottom_up_fragment_name]
    else ();
    let val layer = if null rewrites then NONE
                    else SOME (bottom_up_fragment rewrites)
    in
      Context.update (Context.Data.put installed_bottom_up layer);
      Option.app (fn f => BasicProvers.augment_srw_ss [f]) layer
    end
  end

(* Whether a delta changes the declarations, found without comparing them:
   retracting what is not declared, and declaring again the same theorem,
   leave the table as it was. *)
fun delta_changes delta table =
  case delta of
      ThmSetData.ADD (kname, theorem) =>
        (case Symtab.lookup table (persistent_iff_name kname) of
             SOME declared => not (Portable.pointer_eq (declared, theorem))
           | NONE => true)
    | ThmSetData.REMOVE name => Symtab.defined table (normalise_iff_name name)

(* The fragment is replaced only when the declarations changed. *)
fun install_bottom_up_declarations slot changed table =
  if changed then
    (Context.update (Context.Data.put slot (map #2 (Symtab.dest table)));
     replace_bottom_up_fragment ())
  else ()

(* A declaration applies at once.  A theory's deltas replayed at load go
   through the finaliser instead, which installs the fragment once for the
   theory rather than once for each of its deltas.  [step] applies one
   delta to the table and reports whether it changed the declarations. *)
fun bottom_up_ops slot step =
  {apply_to_global = fn delta => fn table =>
     let val (changed, table) = step delta table
     in install_bottom_up_declarations slot changed table; table end,
   thy_finaliser = fn {thyname = _} => fn deltas => fn table =>
     let
       val (changed, table) =
         List.foldl
           (fn (delta, (changed, table)) =>
              let val (changed', table) = step delta table
              in (changed orelse changed', table) end)
           (false, table) deltas
     in install_bottom_up_declarations slot changed table; table end}

fun bottom_up_rules kname theorem =
  #rules (iff_declaration (iff_rule_name kname) theorem)

(* Retraction is addressed to what the table records as installed, and by
   the key it is recorded under: naming a declaration takes a theory to
   resolve a bare name against, and the replay of an ancestor's deltas at
   load time has no current theory.  Retracting before a repeated
   declaration keeps one name to one copy of the derived rules. *)
fun bottom_up_step delta table =
  let
    fun retract_if_present key =
      case Symtab.lookup table key of
          SOME theorem =>
            clasetLib.augment_claset
              (remove_iff_rules (iff_view_name key) theorem)
        | NONE => ()
    val _ =
      case delta of
          ThmSetData.ADD (kname, theorem) =>
            (retract_if_present (persistent_iff_name kname);
             clasetLib.augment_claset
               (add_iff_rules (bottom_up_rules kname theorem)))
        | ThmSetData.REMOVE name =>
            retract_if_present (normalise_iff_name name)
  in
    (delta_changes delta table, apply_named_delta delta table)
  end

val {apply_to_global = apply_bottom_up_to_global,
     thy_finaliser = finalise_bottom_up} =
  bottom_up_ops bottom_up_rewrites bottom_up_step

val bottom_up_data =
  thmTable.register_finalised
    {settype = "iff_bottom_up", initial_value = Symtab.empty,
     apply_delta = apply_named_delta,
     apply_to_global = apply_bottom_up_to_global,
     thy_finaliser = finalise_bottom_up}

val remove_iff_bottom_up =
  remove_declaration
    {data = bottom_up_data, label = "iff_bottom_up",
     caller = "remove_iff_bottom_up",
     apply_to_global = apply_bottom_up_to_global}

(* ------------------------------------------------------------------
   A [simp] whose rewrite may only run once its subject is normalized
   ------------------------------------------------------------------ *)

(* [iff_bottom_up] without the claset halves.  Isabelle's miniscoping laws
   -- [ex_simps] and [all_simps], src/HOL/HOL.thy:1396-1414,1442-1443 --
   are the family this is for: they are declared [simp] there and nothing
   else, and their subject is a quantifier whose body the traversal must
   have normalised first.  Fired above the body, as HOL4's outermost-first
   order would fire an ordinary rewrite, the law pushes the quantifier past
   a side whose own antecedent had not yet been used, and the reading that
   antecedent would have settled is lost. *)

val {apply_to_global = apply_simp_bottom_up_to_global,
     thy_finaliser = finalise_simp_bottom_up} =
  bottom_up_ops simp_bottom_up_rewrites
    (fn delta => fn table =>
       (delta_changes delta table, apply_named_delta delta table))

val simp_bottom_up_data =
  thmTable.register_finalised
    {settype = "simp_bottom_up", initial_value = Symtab.empty,
     apply_delta = apply_named_delta,
     apply_to_global = apply_simp_bottom_up_to_global,
     thy_finaliser = finalise_simp_bottom_up}

val remove_simp_bottom_up =
  remove_declaration
    {data = simp_bottom_up_data, label = "simp_bottom_up",
     caller = "remove_simp_bottom_up",
     apply_to_global = apply_simp_bottom_up_to_global}

(* The source theorem is the only persistent declaration.  Its claset and
   simpset views are recomputed by this hook whenever the iff stream is
   replayed.  The views deliberately use the public augmentation APIs, so
   neither the claset cdelta schema nor the simp declaration stream changes.

   Claset candidate order uses declaration recency as a tie-break.  Since
   [intro] and [iff] inhabit different delta streams, their relative recency
   in one theory may be permuted on reload.  This affects ties only. *)
val iff_data =
  thmTable.register_finalised
    {settype = "iff", initial_value = Symtab.empty,
     apply_delta = apply_named_delta,
     apply_to_global = apply_iff_to_global,
     thy_finaliser = iff_finaliser}

val remove_iff =
  remove_declaration
    {data = iff_data, label = "iff", caller = "remove_iff",
     apply_to_global = apply_iff_to_global}

(* A conditional rule whose conclusion is an equation between variables --
   [inj_onD] is the standard one -- is a rewrite in Isabelle:
   [Simplifier.mksimps] keeps the schematic left-hand side, and the
   subgoaler instantiates the schematics its conditions carry by unifying
   them against the assumptions.  HOL4 matches the left-hand side first and
   only then proves the conditions, so a left-hand side that is a bare
   variable is refused and the rule is turned into an [<=> T] rewrite of
   its own conclusion, with the condition variables the conclusion does not
   carry existentially closed
   (IMP_EQ_CANON and QUANTIFY_CONDITIONS, src/simp/src/Cond_rewr.sml).
   [inj_onD] prepares to
   [(?f s t. INJ f s t /\ x IN s /\ y IN s /\ f x = f y) ==> (x = y <=> T)]:
   a rewrite whose pattern is an equation between two variables, so it
   matches every equation in the goal, and whose condition the match
   determines nothing of.  It cannot fire, and it is not merely inert: the
   simplifier reaches it at every equation and calls its solver on the
   existential each time.

   The rule reaches those goals as an unsafe destruction rule instead: its
   premises say where the condition variables come from, so the reasoner
   fires it on an assumption matching the first and resolves the rest --
   what Isabelle's subgoaler does when it instantiates the schematics a
   condition carries, and the declaration Isabelle's own libraries give
   this rule family ([dest: inj_onD]).  Conclusion-directed instead, as an
   introduction rule, it would be offered on every equality goal with the
   witnesses its premises name left to the search to guess.

   The test is on that exact shape, and reads the argument's form rather
   than its name.  A conditional equation between variables whose conditions
   the two sides do determine -- [LIST_EQ] is one -- carries no existential
   and keeps its rewrite, and so does an argument that prepares to several
   rewrites of which any is usable.  So does one each of whose condition
   variables shares a conjunct of the condition with a side of the
   equation, and whose condition holds no equation it matches: the match
   names that side, and matching that conjunct against the context then
   names the variable, as Isabelle's unifier does.
   [strict_sorted_equal] at an order parameter is one:
   [(?le. WeakLinearOrder le /\ SORTED le xs /\ ...) ==> (ys = xs <=> T)]
   finds [le] where an assumption states [SORTED le xs].  [inj_onD]'s
   [t] shares its only conjunct, [INJ f s t], with neither side, and its
   [f x = f y] is an equation the rule matches. *)
val undetermined_dest_spec : clasetLib.rulespec =
  {kind = clasetRules.Dest, safe = false, prio = NONE}

(* Whether each variable of an existential condition occurs in a conjunct
   of its body with a side of the equation [pattern], and [pattern]
   matches no equation of the condition.  The rule maker pulls an
   existential bound inside a conjunct out to the front, so the leading
   variables are all the condition binds.  A rule whose condition holds
   an equation it matches rewrites that equation while the condition is
   discharged; the witness subgoaler cuts that regrowth, so such a
   condition is discharged only by an assumption stating it, an instance
   of the rule's own redex.  That is the rule's use as a destruction
   rule, and as a rewrite it would wait at every equation of the goal for
   that assumption. *)
fun condition_pinned condition pattern =
  let
    val (left, right) = boolSyntax.dest_eq pattern
    val (variables, body) = boolSyntax.strip_exists condition
    val conjuncts = boolSyntax.strip_conj body
    fun pinned variable =
      List.exists
        (fn conjunct =>
           free_in_any [variable] conjunct andalso
           free_in_any [left, right] conjunct)
        conjuncts
  in
    List.all pinned variables andalso
    not (Lib.can (HolKernel.find_term (Lib.can (Term.match_term pattern)))
           body)
  end

fun rewrites_every_equation rule =
  let
    val conclusion = concl rule
  in
    boolSyntax.is_imp_only conclusion andalso
    boolSyntax.is_exists (fst (boolSyntax.dest_imp conclusion)) andalso
    (case Lib.total boolSyntax.dest_eq
            (snd (boolSyntax.dest_imp conclusion)) of
         SOME (pattern, value) =>
           aconv value boolSyntax.T andalso
           (case Lib.total boolSyntax.dest_eq pattern of
                SOME (left, right) =>
                  is_var left andalso is_var right andalso
                  not (condition_pinned
                         (fst (boolSyntax.dest_imp conclusion)) pattern)
              | NONE => false)
       | NONE => false)
  end

fun simp_argument_can_fire theorem =
  case Lib.total Cond_rewr.mk_cond_rewrs
         (BoundedRewrites.dest_tagged_rewrite theorem) of
      NONE => true
    | SOME prepared =>
        List.exists (not o rewrites_every_equation o #1) prepared

(* The declaration takes the rule the bound was attached to: a bound counts
   rewrite applications, and there are none to count here. *)
fun declare_undetermined theorem cs from =
  let
    val rule = #1 (BoundedRewrites.dest_tagged_rewrite theorem)
    val (name, index) = clasetLib.fresh_rule_name_indexed
      {prefix = "__clasimp_undetermined_arg_", from = from} cs
  in
    (clasetLib.add_derived_rule undetermined_dest_spec (name, rule) cs, index)
  end

(* A fact the classical reasoner declines too stays a rewrite: it is then
   no worse off than it was, and the argument is not silently dropped. *)
fun route_simp_argument level (theorem, (cs, rewrites, from)) =
  if simp_argument_can_fire theorem then (cs, theorem :: rewrites, from)
  else
    case Lib.total (declare_undetermined theorem cs) from of
        SOME (extended, index) =>
          (traceUtil.trace level 1
             (fn () =>
               "no rewrite of " ^ Parse.thm_to_string theorem ^
               " can fire; declaring it as an unsafe destruction rule");
           (extended, rewrites, index))
      | NONE => (cs, theorem :: rewrites, from)

fun invocation_declarations level iff_prefix simp_rules iff_rules claset =
  let
    val (routed_claset, rewritable, _) =
      List.foldr (route_simp_argument level) (claset, [], 0) simp_rules
    val declarations =
      map
        (fn (index, rule) =>
          iff_declaration (iff_prefix ^ Int.toString index) rule)
        (Lib.enumerate 0 iff_rules)
    val invocation_cs =
      List.foldl
        (fn ({rules,...}, cs) => add_iff_rules rules cs)
        routed_claset declarations
  in (invocation_cs,rewritable,List.rev (map #rewrite declarations)) end

fun extend_invocation
      {iff_prefix,simp_rules,iff_rules,claset,simpset,context} =
  let
    val (invocation_cs,rewritable,iff_rewrites) =
      invocation_declarations (traceUtil.level_of tracer context) iff_prefix
        simp_rules iff_rules claset
    val simpset =
      withhold_undone_clasimp_simps context (iff_rewrites @ rewritable)
        simpset
    val simp_ss =
      if null rewritable then simpset
      else simpLib.++ (simpset, simpLib.rewrites rewritable)
    (* A single fragment rebuilds the rewrite net once.  Its head has the
       highest precedence, so reverse the declarations to match successive
       fragment insertion. *)
    val invocation_ss =
      if null iff_rewrites then simp_ss
      else
        simpLib.++
          (simp_ss,
           simpLib.rewrites iff_rewrites)
  in
    (invocation_cs, invocation_ss)
  end

datatype invocation_rewrites = InvocationRewrites of
  {ambient : simpLib.simpset,supplied : thm list}

fun steps_of_rewrites theorems =
  typeReach.index (List.concat (map typeReach.rewrite_steps theorems))

(* A simpset gives the same list at each call.  The memo keeps that list
   and not the simpset. *)
val steps_of_sources =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 8 (Lib.curry Portable.pointer_eq)
      (steps_of_rewrites o map snd))

fun simpset_steps ss =
  [steps_of_sources (#1 (simpLib.rewrite_sources ss []))]

fun invocation_steps (InvocationRewrites {ambient,supplied}) =
  steps_of_rewrites supplied :: simpset_steps ambient

fun extend_bound_invocation
      {iff_prefix,simp_rules,iff_rules,claset,
       simpset=InvocationRewrites {ambient,supplied},context} =
  let
    val (cs,rewritable,iff_rewrites) =
      invocation_declarations (traceUtil.level_of tracer context) iff_prefix
        simp_rules iff_rules claset
  in
    (cs,InvocationRewrites
      {ambient=ambient,supplied=iff_rewrites @ rewritable @ supplied})
  end

val curry_premises =
  Conv.REDEPTH_CONV (Conv.REWR_CONV (Conv.GSYM boolTheory.AND_IMP_INTRO))

(* Every premise curried but the one [exemption] names, whose own
   conjunction stays: the view of a rule keeps the premise its canonical
   form keeps (clasetLib.transport_rule_exemption). *)
fun curry_premises_except clasetRules.ExemptNone term = curry_premises term
  | curry_premises_except exemption term =
      if boolSyntax.is_forall term then
        Conv.BINDER_CONV (curry_premises_except exemption) term
      else
        case Lib.total boolSyntax.dest_imp_only term of
            NONE => curry_premises term
          | SOME (premise, rest) =>
              if not (clasetRules.premise_exempt exemption rest) andalso
                 boolSyntax.is_conj premise
              then
                Conv.THENC
                  (Conv.REWR_CONV (Conv.GSYM boolTheory.AND_IMP_INTRO),
                   curry_premises_except exemption) term
              else
                Conv.THENC
                  (Conv.LAND_CONV curry_premises,
                   Conv.RAND_CONV
                     (curry_premises_except
                        (clasetRules.next_exemption exemption))) term

(* The simpset's normal form of a rule, with conjoined premises curried
   by [curry]. *)
fun finish_rule_normal_form (policy : Traverse.child_first_policy) curry
      conversion =
  Conv.THENC
    (conversion,
     fn term =>
       (#charge policy ();
        Conv.QCONV curry term))

fun transport_name cs from =
  clasetLib.fresh_rule_name_indexed
    {prefix = "__clasimp_transport_", from = from} cs

fun support_preserved original derived =
  HOLset.isSubset (Thm.hypset derived, Thm.hypset original)

(* The rewrites of the first list, a simpset's as [simpLib.rewrite_sources]
   gives them, that the second, the list of the simpset without some of
   them, lacks.  Rebuilding a simpset keeps the order of its rewrites. *)
fun missing_rewrites (rewrite :: rewrites) (kept as rewrite' :: rest) =
      let
        fun same ((name : simpLib.thname option, theorem),
                  (name', theorem')) =
          Portable.pointer_eq (theorem, theorem') orelse
          name = name' andalso aconv (concl theorem) (concl theorem')
      in
        if same (rewrite, rewrite') then missing_rewrites rewrites rest
        else rewrite :: missing_rewrites rewrites kept
      end
  | missing_rewrites rewrites _ = rewrites

(* The entries of a simpset's fragments, newest first, each with the
   fragments whose procedures see it as context: those older than its
   own. *)
fun simpset_rewrite_readers ss =
  let
    fun add (fragment, (readers, entries)) =
      let
        val {rewrs, dprocs, relsimps, ...} = simpLib.dest_ssfrag fragment
      in
        (if null dprocs andalso null relsimps then readers
         else fragment :: readers,
         map (fn (name, theorem) => (name, theorem, readers)) rewrs @ entries)
      end
  in #2 (List.foldr add ([], []) (simpLib.ssfrags_of ss)) end

(* The name of the entry a compiled rewrite of this name comes from. *)
fun rewrite_entry_name {Thy, Name} =
  let val base = Substring.dropr (fn c => c <> #".") (Substring.full Name)
  in {Thy = Thy, Name = Substring.string (Substring.trimr 1 base)} end

(* The positions of those among [reaches] that the term given is one of
   the terms of: an instance of the pattern, or a literal of the type. *)
fun positions_applying reaches =
  let
    fun enter ((Matching (fixed, pattern), position), net) =
          Ho_Net.enter (fixed, pattern,
            (HOLset.addList (empty_tmset, fixed), pattern, position)) net
      | enter ((Literals _, _), net) = net
    val net = List.foldl enter Ho_Net.empty reaches
    fun relating term =
      case literal_type term of
          NONE => []
        | SOME domain =>
            List.mapPartial
              (fn (Literals ty, position) =>
                    if Lib.can (match_type ty) domain then SOME position
                    else NONE
                | (Matching _, _) => NONE)
              reaches
    fun applies term (fixed, pattern, _) =
      Lib.can (ho_match_term [] fixed pattern) term
  in
    fn term =>
      relating term @
      map #3 (List.filter (applies term) (Ho_Net.lookup term net))
  end

(* The entries of [left_out] whose rewrites, as their names tell, apply
   to a subterm of the term as it is stated. *)
fun stated_effects ss left_out =
  let
    val names =
      List.foldl
        (fn ((position, (SOME {Thy, Name}, _, _)), names) =>
              Symtab.cons_list (Thy ^ "$" ^ Name, position) names
          | (_, names) => names)
        Symtab.empty left_out
    fun keys (SOME name, theorem) =
          let val {Thy, Name} = rewrite_entry_name name
          in
            map (fn position => (Matching (rewrite_key theorem), position))
              (Symtab.lookup_list names (Thy ^ "$" ^ Name))
          end
      | keys (NONE, _) = []
    val applying =
      if Symtab.size names = 0 then K []
      else positions_applying
        (List.concat (map keys (#1 (simpLib.rewrite_sources ss []))))
    fun collect (term, found) =
      let val found = HOLset.addList (found, applying term)
      in
        if is_comb term then
          collect (rand term, collect (rator term, found))
        else if is_abs term then collect (body term, found)
        else found
      end
  in
    fn term => collect (term, HOLset.empty Int.compare)
  end

(* [rewrite_effects ss least left_out] is a function giving the entries,
   among [left_out], that may change what [ss] does with a term it is
   offered: those a compiled rewrite of which, an alias included, or a
   procedure that reads them, applies to the term.  An entry is a
   position in [simpset_rewrite_readers ss]; [least] is [ss] without
   the entries [left_out].  A rewrite is traced to its entry by its name
   and, among entries of one name, by its statement; one that neither
   tells counts for all it may come from. *)
fun rewrite_effects ss least left_out =
  let
    fun compiled simpset = #1 (simpLib.rewrite_sources simpset [])
    fun statements theorem =
      map (concl o #2 o simpLib.source_rewrite)
        (List.concat (map #2
          (simpLib.rewrite_bundle_rules
             (simpLib.prepare_rewrite_bundle ss [theorem]))))
    val named =
      map (fn (position, (name, theorem, _)) =>
             (position, name, Susp.delay (fn () => statements theorem)))
        left_out
    fun origins (name, theorem) =
      let
        val name = Option.map rewrite_entry_name name
        fun states (_, _, statements) =
          List.exists (aconv (concl theorem)) (Susp.force statements)
        val candidates =
          case List.filter (fn (_, name', _) => name = name') named of
              [] => named
            | [only] => [only]
            | several =>
                (case List.filter states several of
                     [] => several
                   | stated => stated)
      in map #1 candidates end
    fun reads (position, (_, theorem, readers)) =
      List.concat (map (fn fragment =>
        map (fn key => (key, position))
          (case fragment_reads fragment of
               SOME reads => reads theorem
             | NONE => [Matching ([], mk_var ("x", alpha))])) readers)
    fun rewrites (rewrite as (_, theorem)) =
      map (fn position => (Matching (rewrite_key theorem), position))
        (origins rewrite)
  in
    positions_applying
      (List.concat
         (map reads left_out @
          map rewrites (missing_rewrites (compiled ss) (compiled least))))
  end

fun usage_between (earlier : searchBudget.usage)
      (later : searchBudget.usage) : searchBudget.usage =
  {candidates = #candidates later - #candidates earlier,
   applications = #applications later - #applications earlier,
   normalization = #normalization later - #normalization earlier}

fun charge_usage budget
      ({candidates, applications, normalization} : searchBudget.usage) =
  (searchBudget.charge_many budget searchBudget.Candidate candidates;
   searchBudget.charge_many budget searchBudget.Application applications;
   searchBudget.charge_many budget searchBudget.Normalization normalization)

(* Whether a rule's view states what the claset has the rule as, so that
   the goal would be searched again with the same rules.  Every step made
   with the one must be made with the other, by the search and by the
   simplifier, and leave the same formulas.  That is certain up to eta:
   the search matches [?!x. P x] and [$?! P] alike, and a simpset that
   writes a rule's quantifier so does the same with the goal's.  It is not
   for a conjoined premise and its curried form, not even below the rule's
   own premises.  A fact [!x. P x /\ Q x ==> R x] that a rule gives does
   not meet a premise [!x. P x ==> Q x ==> R x], nor does the search match
   [Q (FST (x,y))] as [Q x].  A rule that differs in more keeps its view. *)
fun restates theorem view =
  let
    fun contracted theorem =
      boolSyntax.rhs (concl
        (Conv.QCONV (Conv.TOP_DEPTH_CONV Drule.ETA_CONV) (concl theorem)))
  in
    aconv (concl view) (concl theorem) orelse
    aconv (contracted view) (contracted theorem)
  end

type transported_rule =
  {index : int, source : clasetLib.transport_rule, theorem : thm,
   excluded : int HOLset.set, needed : int HOLset.set}

(* A simpset without some of its rewrites is built by replaying its
   history, which takes some four inferences for each rewrite.  Each
   counts as a normalization, about what the call's other work costs. *)
val rebuild_steps_per_rewrite = 4

(* What a call that allocates its budget may spend on such simpsets,
   however small the budget: three with the default simpset. *)
val rebuild_allowance_steps = 50000

(* What a rule's view may spend, if the call can spare it: a normalisation
   that ends rewrites the subterms of a statement and goes over what each
   rewrite leaves, so its steps grow with the square of the statement's
   size.  Moscow ML's integers have 31 bits. *)
fun view_steps statement =
  let val size = clasetGoal.goal_size ([], statement)
  in Int.max (view_allowance_steps, size * size) end
  handle Overflow => valOf Int.maxInt

(* Keep the original declaration and add a certified view for the
   simpset's representation.  Exclude a rule's own rewrite statement or
   an equivalence of which the rule is one direction.  A rule whose
   conversion spends its view allowance keeps no view.

   Rebuilding the simpset without some rewrites is far dearer than
   converting a rule, and the rules leave out different ones.  So the
   rules that leave any out are converted together, without all the
   rewrites any of them leaves out.  A rule's conversion there is the one
   it has in its own simpset unless a rewrite left out only for the others
   applies to a term the conversion was offered ([rewrite_effects]): the
   rule is then converted again, with rules that leave none of these out.
   Those that apply to the rule as it is stated are not left out for it in
   the first place ([stated_effects]).

   The rules that leave nothing out need no other simpset and come first.
   In a call that allocates its budget ([own_budget]) the others may only
   spend what the search with the converted rules can spare: half of what
   the call has left is kept for it, but they may spend the allowance of
   one source in any case.  Their simpsets are counted apart, up to as
   much again or [rebuild_allowance_steps], and are not charged to the
   call.  A rule for which either is too little keeps no view.
     A caller's budget bounds all the work and is charged for the
   simpsets too.  Nothing is kept from it, as a call that left out views
   for want of units would fail where it has to raise LimitReached.

   Plan and charge each round with all its rules, even on a cache hit.
   A settled conversion works with just its own exclusions or a subset
   of its group. A new combination still needs observation to
   decide whether to retry in a later round. *)
fun transport_claset_rules _ _ _ _ [] _ _ = NONE
  | transport_claset_rules own_budget budget viewed state rules cs ctxt =
  let
    val invocation_policy = bound_simplification_policy state
    val ss = bound_simplification_simpset viewed state
    val left = steps_left own_budget budget
    val allowance = view_allowance left (#charge invocation_policy)
    val policy =
      {charge = #charge allowance,
       keep_abstraction = #keep_abstraction invocation_policy}
    val kept_for_search =
      case left () of
          SOME units =>
            Int.max (0, Int.min (units div 2, units - view_allowance_steps))
        | NONE => 0
    fun spare () = Option.map (fn units => units - kept_for_search) (left ())
    val rebuilds =
      if own_budget then
        searchBudget.create
          {candidates = NONE, applications = NONE,
           normalization =
             Option.map
               (fn _ => Int.max (kept_for_search, rebuild_allowance_steps))
               (left ())}
      else budget
    val no_entries = HOLset.empty Int.compare
    fun disjoint (left, right) =
      HOLset.isEmpty (HOLset.intersection (left, right))
    (* Abstract both sides together, including implicit schematics. A
       generic rewrite covers a direction at a fixed parameter, but a
       fixed parameter of the rewrite must keep its place and identity.
       A leading quantifier may shadow a parameter of a hypothesis. *)
    fun rule_body theorem =
      let
        val (vars, body) = boolSyntax.strip_forall (concl theorem)
        val fixed = op_set_diff aconv (free_varsl (hyp theorem)) vars
        fun direction pair =
          let
            val eq = boolSyntax.mk_eq pair
            val bind = Term.free_vars_lr eq
            fun parameter v = if boolSyntax.tmem v fixed then SOME v else NONE
          in (list_mk_abs (bind,eq),map parameter bind) end
      in (direction, boolSyntax.strip_imp_only body) end
    (* The raw fragment entries that the history filter reads, each at its
       position in the fragments, with the statement and the sides of an
       equation. *)
    val entries = Vector.fromList (simpset_rewrite_readers ss)
    (* The entries are newest first. Index them from the other end, so
       that changing a call's facts need not reindex the ambient rewrites.
       Use the number supplied to choose how much to keep, but check the
       actual statements at every retained position. *)
    val total = Vector.length entries
    fun position i = total - 1 - i
    val recent = ref ([] : transport_retry list)
    val next = ref ([] : transport_retry list)
    val save = ref NONE
    val declared = !declared_reads
    val stated = Susp.delay (fn () =>
      let
        val BoundSimplification data = state
        val SuppliedRuleBinding {originals,...} = #rules data
        val older = Int.max (0, total - length originals)
        val cache =
          if viewed then
            let val LHSViewTable table = #table (Susp.force (#additions data))
            in #exclusions table end
          else ref NONE
        fun statement i = #2 (Vector.sub (entries, position i))
        fun current statements =
          let
            fun same i =
              i = older orelse
              (Portable.pointer_eq (Vector.sub (statements, i), statement i)
               andalso same (i + 1))
          in Vector.length statements = older andalso same 0 end
        fun enter (i, th, (exact, sides)) =
          let
            val (direction, (_, result)) = rule_body th
            fun insert (key,fixed) = Termtab.cons_list (key,(i,fixed))
          in
            (Termtab.cons_list (concl th, i) exact,
             case Lib.total boolSyntax.dest_eq result of
                 NONE => sides
               | SOME (l, r) =>
                   if type_of l <> Type.bool then sides
                   else insert (direction (l,r))
                          (insert (direction (r,l)) sides))
          end
        fun build () =
          let
            val statements = Vector.tabulate (older, statement)
            val (exact, sides) =
              Vector.foldri enter (Termtab.empty, Termtab.empty) statements
            val index =
              {statements = statements, exact = exact, sides = sides,
               retries = ref NONE}
          in cache := SOME index; index end
        val {exact, sides, retries, ...} =
          case !cache of
              SOME index =>
                if current (#statements index) then index else build ()
            | NONE => build ()
        (* The table's own simpset has a stable numbering of the
           omitted entries. Remember the last call's observations of
           conflicting groups there, not in an extension by facts. *)
        val _ =
          if viewed andalso own_budget andalso #plain_runtime data andalso
             not (in_simplification ()) andalso
             isSome (#cond_depth (simpLib.traverseconfig_for_ss ss)) andalso
             isSome (#checkpoint data) andalso #familiar data andalso
             supplied_rules_empty (#rules data) andalso
             not (isSome (clasetLib.reading_budget ctxt)) andalso
             not (isSome (searchBudget.remaining budget
                            searchBudget.Candidate)) andalso
             not (isSome (searchBudget.remaining budget
                            searchBudget.Application)) then
            let
              val arithmetic = arithmetic_data ctxt
              fun remember () =
                if Portable.pointer_eq (declared, !declared_reads) then
                  retries := SOME {arithmetic = arithmetic,
                                   declared = declared, trials = rev (!next)}
                else ()
            in
              save := SOME remember;
              case !retries of
                  SOME old =>
                    if Portable.pointer_eq (declared, #declared old) andalso
                       same_arithmetic (#arithmetic old) arithmetic then
                      recent := #trials old
                    else ()
                | NONE => ()
            end
          else ()
        fun extend i index =
          if i = total then index
          else extend (i + 1) (enter (i, statement i, index))
      in extend older (exact, sides) end)
    (* The rewrites a rule leaves out of the simpset it is transported
       in: its own statement, and an equation of which the rule is one
       direction. *)
    fun excluded_by theorem =
      let
        val statement = concl theorem
        val (direction, (premises, result)) = rule_body theorem
        val (exact, sides) = Susp.force stated
        val own = HOLset.addList
          (no_entries, map position (Termtab.lookup_list exact statement))
        fun exclude (premise, excluded) =
          let
            val (key,fixed) = direction (premise,result)
            fun covers (NONE,_) = true
              | covers (SOME x,SOME y) = aconv x y
              | covers _ = false
            fun entry ((i,parameters),seen) =
              if ListPair.allEq covers (parameters,fixed) then
                HOLset.add (seen,position i)
              else seen
          in List.foldl entry excluded (Termtab.lookup_list sides key) end
      in List.foldl exclude own premises end
    fun affords_rebuild () =
      Option.getOpt (Option.map (fn units => units > 0) (spare ()), true)
      andalso
      ((searchBudget.charge_many rebuilds searchBudget.Normalization
          (rebuild_steps_per_rewrite * Vector.length entries);
        true)
       handle searchBudget.LimitReached _ => false)
    fun steps_for theorem =
      let val steps = view_steps (concl theorem)
      in
        case spare () of
            NONE => steps
          | SOME units => Int.min (steps, Int.max (0, units))
      end
    val reduced = memoUtil.keyed_memo (Lib.curry HOLset.equal) (fn excluded =>
      let
        val rewrites =
          map (fn position => #2 (Vector.sub (entries, position)))
            (HOLset.listItems excluded)
        val BoundSimplification data = state
      in
        case #filtered data viewed rewrites of
            SOME result => result
          | NONE => simpLib.filter_rewrites_preserving_controls
                      (retained_rewrite rewrites o #2) ss
      end)
    val {find, keep} = bound_transports viewed state ctxt
    fun candidate (index, source) =
      (searchBudget.charge budget searchBudget.Candidate;
       let
         val theorem = clasetLib.transport_rule_theorem source
       in
         SOME {index = index, source = source, theorem = theorem,
               excluded = excluded_by theorem, needed = no_entries}
       end
       handle HOL_ERR _ => NONE)
    val candidates : transported_rule list =
      List.mapPartial candidate
        (ListPair.zip (List.tabulate (length rules, fn i => i), rules))
    val (ordinary, others) =
      List.partition (HOLset.isEmpty o #excluded) candidates
    fun viewed_rule ({index, source, theorem, ...} : transported_rule) view =
      (index, (source, theorem, view))
    (* Whether a kept conversion shows what one with [steps] gives: it ends
       as that did, or is cut after [steps]. *)
    fun answers steps ({spent, cut, ...} : kept_transport) =
      not (cut andalso #normalization spent < steps)
    fun use_kept steps (rule, {view, spent, ...} : kept_transport) =
      let
        val {candidates, applications, normalization} = spent
        val made = Int.min (normalization, steps)
      in
        #count allowance made;
        charge_usage budget
          {candidates = candidates, applications = applications,
           normalization = made};
        viewed_rule rule (if normalization <= steps then view else NONE)
      end
    fun derived normalize (theorem, exemption) =
      let
        val derived =
          Conv.CONV_RULE
            (finish_rule_normal_form policy
               (curry_premises_except exemption) normalize)
            theorem
      in
        if aconv (concl derived) boolSyntax.T orelse
           restates theorem derived
        then NONE
        else SOME derived
      end
      handle HOL_ERR _ => NONE
           | Conv.UNCHANGED => NONE
           | e => if #exhausted allowance e then NONE else raise e
    val offered = ref empty_tmset
    fun offer term = offered := HOLset.add (!offered, term)
    (* The view of a rule in an allowance of [steps], and how to keep it for
       later calls. *)
    fun converted steps normalize (rule as (theorem, _)) =
      let
        val before_it = searchBudget.usage budget
        val _ = offered := empty_tmset
        val (view, anywhere) =
          answer_anywhere (fn () => derived normalize rule)
        val cut =
          #used allowance () = steps andalso
          steps < view_steps (concl theorem)
        fun store omitted =
          case keep of
              SOME keep =>
                if anywhere then
                  keep (HOLset.listItems (!offered)) rule
                    {view = view,
                     spent =
                       usage_between before_it (searchBudget.usage budget),
                     cut = cut, omitted = omitted}
                else ()
            | NONE => ()
      in (view, store, anywhere) end
    val normalize_ordinary = Susp.delay (fn () =>
      let
        val prepare =
          if Option.isSome keep then
            simpLib.prepare_child_first_observed offer
          else simpLib.prepare_child_first
      in #normalize (prepare policy ss) [] end)
    val waiting = ref (length candidates)
    fun surplus () =
      case spare () of
          SOME n =>
            if n div view_allowance_steps <= !waiting then 0
            else n - !waiting * view_allowance_steps
        | NONE => 0
    fun ordinary_view (rule as {source, theorem, ...} : transported_rule) =
      let
        val _ = waiting := !waiting - 1
        val steps =
          #renew_ordinary allowance surplus
            (Int.max (view_allowance_steps, steps_for theorem))
        fun convert () =
          let
            val (view, store, _) =
              converted steps (Susp.force normalize_ordinary)
                (theorem, clasetLib.transport_rule_exemption source)
          in store []; viewed_rule rule view end
      in
        case find (theorem, clasetLib.transport_rule_exemption source) of
            SOME kept =>
              if answers steps kept then use_kept steps (rule, kept)
              else convert ()
          | NONE => convert ()
      end
    val views = map ordinary_view ordinary
    val left_out =
      List.foldl (fn ({excluded, ...} : transported_rule, all) =>
          HOLset.union (all, excluded)) no_entries others
    fun entries_at positions =
      map (fn position => (position, Vector.sub (entries, position)))
        (HOLset.listItems positions)
    fun stated_needs effects ({index, source, theorem, excluded, ...}
                                : transported_rule) =
      {index = index, source = source, theorem = theorem,
       excluded = excluded,
       needed = HOLset.difference (effects (concl theorem), excluded)}
    (* Rules that all leave out the same need no other's rewrites. *)
    val others =
      if List.all (fn ({excluded, ...} : transported_rule) =>
             HOLset.equal (excluded, left_out)) others
      then others
      else map (stated_needs (stated_effects ss (entries_at left_out))) others
    (* The first rule always joins, so a round settles one at least. *)
    fun join (rule as {excluded, needed, ...} : transported_rule,
              (joined, out, kept, others)) =
      if disjoint (needed, out) andalso disjoint (excluded, kept) then
        (rule :: joined, HOLset.union (out, excluded),
         HOLset.union (kept, needed), others)
      else (joined, out, kept, rule :: others)
    fun rounds [] views = views
      | rounds rules views =
          let
            val (joined, out, _, others) =
              List.foldl join ([], no_entries, no_entries, []) rules
            val omitted = Susp.delay (fn () =>
              map (fn i => #2 (Vector.sub (entries,i))) (HOLset.listItems out))
            (* One settled group can stand for a subgroup: putting back
               an entry that did not apply does not change the walk.
               Share this test among its rules. *)
            fun subset [] _ = true
              | subset _ [] = false
              | subset (all as x::xs) (y::ys) =
                  subset (if Portable.pointer_eq (x,y) then xs else all) ys
            val covered =
              memoUtil.bounded_memo 1 (Lib.curry Portable.pointer_eq)
                (fn saved => subset (Susp.force omitted) saved)
            val same_group =
              memoUtil.bounded_memo 1 (Lib.curry Portable.pointer_eq)
                (fn omitted => HOLset.equal (omitted, out))
            val effects = Susp.delay (fn () =>
              rewrite_effects ss (reduced out) (entries_at out))
            val reached = ref no_entries
            fun observe term =
              (offer term;
               reached := HOLset.addList (!reached, Susp.force effects term))
            fun normalizer prepare =
              Susp.delay (fn () =>
                #normalize (prepare policy (reduced out)) [])
            val exact =
              normalizer
                (if Option.isSome keep then
                   simpLib.prepare_child_first_observed offer
                 else simpLib.prepare_child_first)
            val observed =
              normalizer (simpLib.prepare_child_first_observed observe)
            fun convert (rule as {index, source, theorem, excluded, needed}
                           : transported_rule, (views, others)) =
              let
                val take_back = searchBudget.checkpoint budget
                val _ = reached := no_entries
                val steps = #renew_shared allowance (steps_for theorem)
                fun all_needed () =
                  HOLset.union
                    (needed, HOLset.difference (!reached, excluded))
                fun settled () = disjoint (all_needed (), out)
                val key = (theorem, clasetLib.transport_rule_exemption source)
                val alone = HOLset.isSubset (out, excluded)
                val kept = find key
                fun retry () =
                  (take_back ();
                   (views,
                    {index = index, source = source, theorem = theorem,
                     excluded = excluded, needed = all_needed ()} :: others))
                fun run () =
                  let
                    val normalize =
                      Susp.force (if alone then exact else observed)
                    val start = searchBudget.usage budget
                    val refused = searchBudget.refused_since budget
                    val (view, store, anywhere) =
                      searchBudget.on_cutoff budget
                        (fn e => if settled () then raise e
                                 else (NONE, K (), false))
                        (fn () => converted steps normalize key)
                  in
                    if settled () then
                      (store (Susp.force omitted);
                       (viewed_rule rule view :: views, others))
                    else
                      (if anywhere andalso isSome keep andalso
                          isSome (!save) andalso not (isSome (refused ())) then
                         let val {normalization,...} =
                               usage_between start (searchBudget.usage budget)
                         in
                           next :=
                             {source = theorem, exemption = #2 key,
                              omitted = out, reached = !reached,
                              steps = steps, used = #used allowance (),
                              cost = normalization} :: !next
                         end
                       else ();
                       retry ())
                  end
                (* A rejected trial gives back its charges but not the
                   state of the shared allowance: exhaustion reduces
                   the next grant. Replay both effects. *)
                fun trial () =
                  case !recent of
                      [] => run ()
                    | old :: rest =>
                        if isSome keep andalso #steps old = steps andalso
                           #exemption old = #2 key andalso
                           Portable.pointer_eq (#source old, theorem) andalso
                           same_group (#omitted old) andalso
                           Portable.pointer_eq (declared, !declared_reads)
                           andalso Option.getOpt
                             (Option.map (fn n => n >= #cost old) (left ()),
                              true) then
                          (recent := rest; next := old :: !next;
                           #count allowance (#used old);
                           reached := #reached old;
                           retry ())
                        else run ()
              in
                case kept of
                    SOME kept =>
                      if answers steps kept andalso
                         (alone orelse covered (!(#omitted kept))) then
                        (use_kept steps (rule, kept) :: views, others)
                      else trial ()
                  | NONE => trial ()
              end
            val (views, others) =
              if affords_rebuild () then
                List.foldl convert (views, others) joined
              else (views, others)
          in rounds others views end
    fun add ((_, (_, _, NONE)), state) = state
      | add ((_, (source, theorem, SOME derived)), state as (added, from)) =
          (case clasetLib.prepare_transported_rule source derived of
               NONE => state
             | SOME admit =>
                 if not (support_preserved theorem derived) then state
                 else
                   let
                     val current = Option.getOpt (added, cs)
                     val (name, index) = transport_name current from
                   in
                     searchBudget.charge budget searchBudget.Application;
                     (* A fresh name permits duplicate conclusions. *)
                     (SOME (admit name current), index)
                   end)
          handle HOL_ERR _ => state
    val derived =
      Listsort.sort (fn ((i, _), (j, _)) => Int.compare (i, j))
        (rounds others views)
    fun successor_view (_, (_, _, SOME view)) =
          Lib.can (HolKernel.find_term numSyntax.is_suc) (concl view)
      | successor_view _ = false
    fun has_successor () = List.exists successor_view derived
    val _ = Option.app (fn remember => remember ()) (!save)
  in
    Option.map (fn extended => (extended, has_successor))
      (#1 (List.foldl add (NONE, 0) derived))
  end

(* Transport the claset only if the fact views leave a residue. *)
fun transport_rule_inventory consumer base_cs cs () =
  clasetLib.transport_rules {safe_only = consumer = clasetLib.SafeFacts}
    base_cs cs

(* Only declarations connected to the goal's vocabulary need a new
   normal-form view.  A rule about P is, too, where the simpset presents
   the goal as Q and rewrites P to Q, in any number of steps; one about
   what else those rewrites bring is not.  What a connected declaration
   leaves to prove, or draws from an assumption, counts as the goal does.
   [simplified] says that [goals] have what the simpset leaves of the
   goal, so that they are not followed further. *)
local
    (* A constant is keyed by name alone, as [same_const] compares. *)
    fun key head =
      let val {Thy, Name, ...} = dest_thy_const head in (Thy, Name) end
    val head_compare = Lib.pair_compare (String.compare, String.compare)
    val no_heads = HOLset.empty head_compare
    (* The truth values connect nothing. *)
    fun is_named head =
      is_const head andalso not (aconv head boolSyntax.T) andalso
      not (aconv head boolSyntax.F)
    fun fold_heads add equation =
      let
        fun fold term state =
          if boolSyntax.is_forall term then
            fold (snd (boolSyntax.dest_forall term)) state
          else if boolSyntax.is_exists term then
            fold (snd (boolSyntax.dest_exists term)) state
          else if is_abs term then
            fold (snd (dest_abs term)) state
          else if boolSyntax.is_imp term then
            let val (left, right) = boolSyntax.dest_imp term
            in fold right (fold left state) end
          else if boolSyntax.is_conj term then
            let val (left, right) = boolSyntax.dest_conj term
            in fold right (fold left state) end
          else if boolSyntax.is_disj term then
            let val (left, right) = boolSyntax.dest_disj term
            in fold right (fold left state) end
          else if boolSyntax.is_neg term then
            fold (boolSyntax.dest_neg term) state
          else if boolSyntax.is_eq term then
            let val (left, right) = boolSyntax.dest_eq term
            in fold right (fold left (equation (type_of left) state)) end
          else
            let
              val (head, arguments) = strip_comb term
              val state =
                if is_named head then
                  add (state, key head)
                else state
            in
              List.foldl (fn (argument, state) =>
                fold argument state) state arguments
            end
      in
        fold
      end
    fun head_of side =
      let val (head, _) = strip_comb side
      in if is_named head then SOME (key head) else NONE end
    (* The heads of the statements that [side] joins by connectives and
       quantifiers.  An equation has the head of its left side, or of the
       right one if that is a variable. *)
    fun stated_heads side =
      if boolSyntax.is_forall side then
        stated_heads (snd (boolSyntax.dest_forall side))
      else if boolSyntax.is_exists side then
        stated_heads (snd (boolSyntax.dest_exists side))
      else if boolSyntax.is_neg side then
        stated_heads (boolSyntax.dest_neg side)
      else if boolSyntax.is_conj side orelse boolSyntax.is_disj side orelse
              boolSyntax.is_imp side then
        stated_heads (boolSyntax.lhand side) @ stated_heads (rand side)
      else if boolSyntax.is_eq side then
        case stated_heads (boolSyntax.lhand side) of
            [] => stated_heads (rand side)
          | heads => heads
      else
        case head_of side of
            SOME head => [head]
          | NONE => []
    (* A declaration or a rewrite can apply to every equation of a type.
       So an equation counts by its type too: [equation_heads fixed ty] is
       what one at [ty] adds, and [matching_equations ty] what a pattern at
       [ty] is met by.  A type is written as the types it is an instance
       of, itself last.  Its variables stand for any type, except where
       they are [fixed], as a goal's are. *)
    fun type_names fixed ty =
      if is_vartype ty then
        if fixed then ["", dest_vartype ty] else [""]
      else
        case Lib.total dom_rng ty of
            SOME (_, range) =>
              "" :: map (fn name => "fun " ^ name) (type_names fixed range)
          | NONE => ["", #1 (dest_type ty)]
    val (equation, instance) = ("=", "=<")
    fun equation_heads fixed ty =
      let val (others, own) = Lib.front_last (type_names fixed ty)
      in (equation, own) :: map (fn name => (instance, name)) others end
    fun matching_equations ty =
      let val names = type_names false ty
      in
        (instance, List.last names) ::
        map (fn name => (equation, name)) names
      end
    fun is_equation_head (mark, _) = mark = equation orelse mark = instance
    fun collect fixed term heads =
      fold_heads HOLset.add
        (fn ty => fn heads => HOLset.addList (heads, equation_heads fixed ty))
        term heads
    (* What [side] is met by: its stated heads, or the equations that one
       without such heads is met by. *)
    fun matched_heads side =
      case stated_heads side of
          [] =>
            (case Lib.total boolSyntax.dest_eq
                    (snd (boolSyntax.strip_forall side)) of
                 SOME (left, _) => matching_equations (type_of left)
               | NONE => [])
        | heads => heads
    (* The heads a rewrite takes away and those it brings. *)
    fun bridge statement =
      let
        (* Opening the quantifiers is enough to inspect constant heads. *)
        val (_, body) =
          boolSyntax.strip_imp_only (snd (boolSyntax.strip_forall statement))
        val (left, right) = dest_eq body
      in
        case matched_heads left of
            [] => NONE
          | heads =>
              SOME (heads, HOLset.listItems (collect false right no_heads))
      end
      handle HOL_ERR _ => NONE
    fun add_links graph links =
      let
        fun link ((from, to), adjacency) =
          List.foldl (fn (head, adjacency) =>
              Redblackmap.insert (adjacency, head,
                to @ getOpt (Redblackmap.peek (adjacency, head), [])))
            adjacency from
      in
        List.foldl link graph links
      end
    (* All that the links lead to from [heads]. *)
    fun reached adjacency heads =
      let
        fun discover (head, result as (seen, pending)) =
          if HOLset.member (seen, head) then result
          else (HOLset.add (seen, head), head :: pending)
        fun visit [] seen = seen
          | visit (head :: rest) seen =
              let
                val (seen, pending) =
                  List.foldl discover (seen, rest)
                    (getOpt (Redblackmap.peek (adjacency, head), []))
              in visit pending seen end
      in
        visit (HOLset.listItems heads) heads
      end
    (* Keep the links for the older statements when a call adds or
       withdraws rewrites. The split is only a hint: check every retained
       statement by identity and add every bridge in the prefix. *)
    fun extend maps [] = maps
      | extend (forward, backward) bridges =
      let
        val next = Susp.delay (fn () => add_links (Susp.force forward) bridges)
        (* That a goal has an equation does not connect it to every
           rewrite that brings one of its type. *)
        fun reverse (left, right) =
          (List.filter (not o is_equation_head) right, left)
      in (next, add_links backward (map reverse bridges)) end
    val ambient_links =
      memoUtil.per_thread_function (fn () =>
        memoUtil.keyed_memo (Lib.list_eq (Lib.curry Portable.pointer_eq))
          (fn statements =>
             let val empty = Redblackmap.mkDict head_compare
             in extend (Susp.delay (fn () => empty), empty)
                  (List.mapPartial bridge statements) end))
    val supplied_links =
      memoUtil.per_thread_function (fn () =>
        memoUtil.keyed_memo
          (fn (maps,xs) => fn (other,ys) => Portable.pointer_eq (maps,other)
            andalso Lib.list_eq (Lib.curry Portable.pointer_eq) xs ys)
          (fn (maps,xs) => extend maps (List.mapPartial bridge xs)))
    fun rewrite_links supplied count statements =
      let val (extra, rest) = Lib.split_after (Int.min (supplied, count))
                               statements
      in supplied_links (ambient_links rest, extra) end
    (* The heads that a declaration applies to, and those of what it then
       leaves.  One that applies to a variable has none of the first, and
       may apply to any goal.  What it says of the variable is an instance of
       what the goal says already, so only what it states besides counts. *)
    fun rule_link (exemption, statement) =
      let
        val (premises, conclusion) =
          boolSyntax.strip_imp_only (snd (boolSyntax.strip_forall statement))
        val (matched, left) =
          case (exemption, premises) of
              (clasetRules.ExemptFirst, major :: others) =>
                ([major], conclusion :: others)
            | (clasetRules.ExemptLast, _) => (premises, [conclusion])
            | _ => ([conclusion], premises)
      in
        case List.concat (map matched_heads matched) of
            [] =>
              ([],
               HOLset.addList
                 (no_heads, List.concat (map stated_heads left)))
          | heads =>
              (heads,
               List.foldl (fn (term, found) => collect false term found)
                 no_heads left)
      end
    (* The same statement can match at a different premise when stored
       as a different kind of rule. *)
    fun rule_key source =
      (clasetLib.stored_rule_exemption source,
       concl (clasetLib.transport_rule_theorem source))
    fun same_rule (exemption, statement) (other, term) =
      exemption = other andalso Portable.pointer_eq (statement, term)
    val rule_links =
      memoUtil.per_thread_function (fn () =>
        memoUtil.keyed_memo (Lib.list_eq same_rule) (map rule_link))
    fun connected (maps as (forward, backward), links, presented) =
      let
        val relevant = reached backward presented
        val (applied, others) =
          List.partition
            (fn (heads, _) =>
               null heads orelse
               List.exists (fn head => HOLset.member (relevant, head)) heads)
            links
        val left =
          List.foldl (fn ((_, heads), found) => HOLset.union (found, heads))
            no_heads applied
      in
        if HOLset.isSubset (left, presented) then relevant
        else
          connected
            (maps, others,
             HOLset.union (presented, reached (Susp.force forward) left))
      end
    (* The closure depends only on the two link tables and a set of
       heads. Remember the last one, not the terms that presented it.
       Selection and its charges still run on the current declarations. *)
    fun same_links (maps, links, heads) (maps', links', heads') =
      Portable.pointer_eq (maps, maps') andalso
      Portable.pointer_eq (links, links') andalso HOLset.equal (heads, heads')
    val closure =
      memoUtil.per_thread_function (fn () =>
        memoUtil.keyed_memo same_links connected)
  in
fun transport_candidates simplified budget viewed state goals candidates =
  let
    val BoundSimplification {rules=SuppliedRuleBinding {originals,...},...} =
      state
    val rewrites = simpset_rewrites (bound_simplification_simpset viewed state)
    (* Charge one candidate per rewrite even on a hit. *)
    val count = length rewrites
    val _ = searchBudget.charge_many budget searchBudget.Candidate count
    val maps as (forward, _) =
      rewrite_links (length originals) count (map concl rewrites)
    fun collect_goal ((assumptions, target), heads) =
      List.foldl (fn (term, found) => collect true term found)
        (collect true target heads) assumptions
    val goal_heads = List.foldl collect_goal no_heads goals
    val presented = if simplified then goal_heads
                    else reached (Susp.force forward) goal_heads
    val relevant = closure (maps, rule_links (map rule_key candidates),
                            presented)
    (* One relevant head suffices, regardless of its position. *)
    exception RelevantHead
    fun check_head ((), head) =
      if HOLset.member (relevant, head) then raise RelevantHead else ()
    fun related source =
      (searchBudget.charge budget searchBudget.Candidate;
       fold_heads check_head (K I)
         (concl (clasetLib.transport_rule_theorem source)) ();
       false)
      handle RelevantHead => true
  in
    List.filter related candidates
  end
end

(* Whether a cited rewrite has no use left. *)
fun uses_spent
      (BoundSimplification {rules=SuppliedRuleBinding {counters,...},...}) =
  List.exists (fn counter => !counter = 0) counters

(* A goal still open is tried again with views of the claset's rules.  One
   with a result that leaves goals is also tried again without the counted
   rewrites (Once, Ntimes) that were used up: they may have rewritten one
   side of a match.  A failed search is not repeated for that. *)
fun with_claset_transport own_budget budget viewed state get_candidates cs
      build initial goal ctxt =
  let
    fun initial_result () =
      case initial of
          (SOME result, _) => result
        | (NONE, SOME exn) => raise exn
        | _ => raise ERR "with_claset_transport" "missing result"
    fun viewed_claset [] = NONE
      | viewed_claset candidates =
      let
        val sites =
          case initial of
              (SOME (goals, _), _) => goal :: goals
            | _ => [goal]
        val relevant =
          transport_candidates (Option.isSome (#1 initial)) budget
            viewed state sites candidates
      in
        transport_claset_rules own_budget budget viewed state relevant cs
          ctxt
      end
    fun again cs =
      case (initial, SOME (build cs goal ctxt) handle HOL_ERR _ => NONE) of
          ((SOME (goals, _), _), SOME (next_goals, validation)) =>
            if length next_goals < length goals then (next_goals, validation)
            else initial_result ()
        | ((NONE, _), SOME next) => next
        | _ => initial_result ()
    (* Search can see the caller's fact before simplification, then see
       it evaluated to a numeral, neither of which meets the successor
       in a rule view.  Only after that search fails, read small sums
       as in the view, unfolding trivial lets but not evaluating them. *)
    fun at_offsets extended has_successor =
      let
        val ss = bound_simplification_simpset viewed state
        val holds = Lib.can (HolKernel.find_term has_offset)
        val charge = #charge (bound_simplification_policy state)
        val present = frag_present ss
        val unfold = present "LET_SIMP"
        fun step term =
          (charge ();
           if has_offset term then offset_conv term
           else if unfold andalso boolSyntax.is_let term then
             let_simp_conv term
           else raise Conv.UNCHANGED)
      in
        if present "SUCCESSOR" andalso has_successor () then
          let
            val spell = formulas_reduced holds (K (Conv.DEPTH_CONV step))
            val retry = Tactical.THEN (Tactical.CHANGED_TAC spell,
                                       build extended)
          in
            case retry goal ctxt of
                closed as ([], _) => closed
              | _ => initial_result ()
          end
        else initial_result ()
      end
    fun improve candidates =
      case viewed_claset candidates of
          SOME (extended, has_successor) =>
            (again extended handle HOL_ERR _ =>
               at_offsets extended has_successor)
        | NONE =>
            if Option.isSome (#1 initial) andalso uses_spent state
            then again cs
            else initial_result ()
  in
    case initial of
        (SOME ([], validation), _) => ([], validation)
      | _ => improve (get_candidates ())
  end

fun fact_theorems environment =
  map (fn (view : clasetFacts.view) => #theorem view)
    (clasetFacts.schematic_views environment)

fun process_clasimp_args body base_cs base_ss =
  clasetLib.with_invocation_fact_env
    {iff_prefix="__clasimp_iff_arg_",extra_markers=clasetLib.no_extra_markers,
     consumer=clasetLib.SearchFacts}
    (fn cs => fn simpset => fn controls => fn environment =>
      case simpset of
          SOME (InvocationRewrites {ambient,supplied}) =>
            markerLib.LLABEL_RES_THEN
              (fn arguments => fn goal => fn ctxt =>
                let
                  val (ambient,rules) =
                    prepare_invocation_rules
                      (withhold_undone_clasimp_simps ctxt arguments ambient)
                      (fact_theorems environment) arguments
                  val ss = install_supplied_rules NONE rules ambient
                  val reserved =
                    case clasetLib.reading_budget ctxt of
                        NONE => K false
                      | SOME b =>
                          let val limits = searchBudget.limits b
                          in fn () => searchBudget.limits b <> limits end
                  val binding =
                    {simpset=ss,ambient=ambient,rules=rules,
                     environment=environment,base_cs=base_cs,
                     reserved=reserved,
                     controls=controls,active=ref NONE}
                in with_callback_binding binding
                     (fn () => body cs ss controls goal ctxt) end)
              (fact_theorems environment @ supplied)
        | NONE => raise ERR "process_clasimp_args"
            "simpset was not installed")
    base_cs (SOME
      {base=InvocationRewrites {ambient=base_ss,supplied=[]},
       extend=extend_bound_invocation,
       steps=invocation_steps})

(* A supplied law such as ADD1 asks for the sum spelling explicitly.
   See whether simplification in that spelling alone is enough before
   searching with the law oriented the other way. *)
fun preferred_sums ambient arguments prepare (BoundSimplification state)
      step goal ctxt =
  let
    val SuppliedRuleBinding data = #rules state
    fun reverses th =
      reverses_sum (#2 (boolSyntax.strip_imp_only
                       (#2 (boolSyntax.strip_forall (concl th)))))
  in
    case #checkpoint state of
        NONE => step goal ctxt
      | SOME saved =>
          if #own_budget state andalso List.exists reverses arguments andalso
             null (#controls data) andalso null (#counters data) andalso
             frag_present ambient "SUCCESSOR" then
            try_proof saved
              (fn () => safe_asm_full_simp_bound false
                (prepare (keep_sums ambient)) goal ctxt)
              (fn () => step goal ctxt)
          else step goal ctxt
  end

(* A direct premise supplies one condition in full. Do not start a
   product search for partial instantiations on this path. *)
fun direct_condition [p] = not (boolSyntax.is_conj p)
  | direct_condition _ = false

fun rewrite_at_names scan charge equations facts =
  let
    fun reduce tm =
      let
        fun apply rule =
          let
            val _ = charge ()
            val (eq,left) = witnessed_rewrite scan rule NONE facts tm
          in if null left then SOME eq else NONE end
          handle HOL_ERR _ => NONE
      in
        case Lib.get_first apply equations of
            SOME eq => eq
          | NONE => raise no_witnessed_rule
      end
  in Conv.ONCE_DEPTH_CONV reduce end

(* A counted rewrite can hide a witness in an assumption before the
   conclusion uses the same name. Try just the witnessed equations once
   on both sides, before spending any uses. The assumptions may name the
   witness directly or by modus ponens. Only a proof replaces the search. *)
fun at_names counted budget charge rules (goal as (asl,w)) ctxt =
  let
    val scan = if counted then K ()
               else #candidate (searchBudget.charger budget)
    fun serves (rule : witnessed_rule) =
      (scan (); not (#fact rule) andalso
                (counted orelse direct_condition (#conditions rule)))
    val equations = List.filter serves rules
    val _ = if not counted andalso null equations then raise no_witnessed_rule
            else ()
    fun premise t = (scan (); ASSUME t)
    val given = map premise asl
    val stated = if counted then context_conjuncts given else given
    fun consequences th =
      if (scan (); boolSyntax.is_imp_only
                     (snd (boolSyntax.strip_forall (concl th))))
      then List.mapPartial
        (fn u => (charge (); Lib.total (Drule.MATCH_MP th) u)) stated
      else []
    val implied = List.concat (map consequences stated)
    val _ = if counted orelse not (null implied) then ()
            else raise ERR "at_names" "no implied witness"
    val facts = stated @ implied
    val change = Conv.QCONV (rewrite_at_names scan charge equations facts)
    val eq = change w
    val target = boolSyntax.rhs (concl eq)
    val _ = if not counted andalso aconv w target
            then raise no_witnessed_rule
            else ()
    fun proves th =
      let val result = (scan (); Conv.CONV_RULE change th)
      in if aconv (concl result) target then SOME result else NONE end
    val proof =
      case discharge_from scan facts target of
          SOME proof => proof
        | NONE =>
            case Lib.get_first proves stated of
                SOME proof => proof
              | NONE => raise ERR "at_names" "no matching premise"
    val answer = EQ_MP (SYM eq) proof
  in
    if List.all (fn h => boolSyntax.tmem h asl) (hyp answer) then
      Tactic.ACCEPT_TAC answer goal ctxt
    else raise ERR "at_names" "instantiated a hypothesis"
  end

(* Without a count to spend the same conflict can occur: simplifying
   a universal implication before using it can hide the witness it
   supplies. Only a private search tries that proof before its rules. *)
fun before_rewriting consumer cs
      (BoundSimplification {rules=SuppliedRuleBinding data,checkpoint,
                            own_budget,policy,initial,...}) step goal ctxt =
  case (consumer,checkpoint) of
      (clasetLib.SearchFacts,SOME saved) =>
        let
          val counted = not (null (#counters data))
          fun implies a =
            boolSyntax.is_imp_only a orelse boolSyntax.is_forall a
          fun private () =
            null (!(callback_bindings ())) andalso
            not (isSome (clasetLib.reading_budget ctxt)) andalso
            not (clasetLib.has_wrappers cs)
          fun direct () =
            let
              val budget = #budget saved
              fun check a =
                (searchBudget.charge budget searchBudget.Candidate; implies a)
            in
              if counted orelse List.exists check (fst goal) then
                at_names counted budget (#charge policy) (#witnessed data)
                  goal ctxt
              else raise ERR "before_rewriting" "no implication"
            end
        in
          if own_budget andalso not (null (#witnessed data)) andalso
             null (#controls data) andalso not (null (fst goal)) andalso
             (counted orelse private ()) andalso
             not (#limited (traversal_flags initial)) then
            try_proof saved direct (fn () => step goal ctxt)
          else step goal ctxt
        end
    | _ => step goal ctxt

fun process_clasimp_bound_args consumer own_budget budget runtime body
      base_cs base_ss =
  clasetLib.with_invocation_fact_env_budgeted {own_budget = own_budget} budget
    {iff_prefix="__clasimp_iff_arg_",extra_markers=clasetLib.no_extra_markers,
     consumer=consumer}
    (fn cs => fn simpset => fn controls => fn environment =>
      case simpset of
          SOME (InvocationRewrites {ambient,supplied}) =>
            markerLib.LLABEL_RES_THEN
              (fn arguments => fn goal => fn ctxt =>
                let
                  fun prepare base =
                    prepare_bound_simplification own_budget
                      (traceUtil.level_of tracer ctxt) runtime budget
                      (withhold_undone_clasimp_simps ctxt arguments base)
                      (fact_theorems environment) arguments
                  val bound = prepare ambient
                  val step = with_read_conditions
                    (fn () => clasetFacts.schematic_views environment) ambient
                    (fn () => not (clasetLib.has_wrappers cs)) bound
                    (body bound cs environment)
                in
                  before_rewriting consumer cs bound
                    (preferred_sums ambient arguments prepare bound step)
                    goal ctxt
                end)
              (controls @ fact_theorems environment @ supplied)
        | NONE => raise ERR "process_clasimp_bound_args"
            "simpset was not installed")
    base_cs (SOME
      {base=InvocationRewrites {ambient=base_ss,supplied=[]},
       extend=extend_bound_invocation,
       steps=invocation_steps})

fun add_bound_fact_aliases [] state = state
  | add_bound_fact_aliases aliases (BoundSimplification data) =
      let
        fun install ss = simpLib.++ (ss,simpLib.name_ss "CLASIMP_FACT_VIEWS"
          (simpLib.rewrite_views aliases))
        fun and_aliases pairs =
          Susp.delay (fn () =>
            add_pair_rewrites (map #2 aliases) (Susp.force pairs))
        val {initial,viewed} = #pairs data
        val raw = install (#initial data)
        val later = Susp.delay (fn () => install (Susp.force (#viewed data)))
      in BoundSimplification
           {rules= #rules data,policy= #policy data,
            own_budget= #own_budget data,budget= #budget data,
            checkpoint= #checkpoint data,root= #root data,
            familiar= #familiar data,plain_runtime=false,installed=[],
            flags=bound_flags raw later,
            initial=raw,viewed=later,
            filtered=fn viewed => Option.map install o #filtered data viewed,
            pairs={initial=and_aliases initial,viewed=and_aliases viewed},
            written_out= #written_out data,
            additions=Susp.delay (fn () =>
              let
                val {table,rewrites,served} = Susp.force (#additions data)
              in {table=table,rewrites=map #2 aliases @ rewrites,
                  served=served} end),
            without_facts=
              add_bound_fact_aliases aliases o #without_facts data}
      end

(* The supplied rules these views state, with the rewrite sources
   compiled from each. *)
fun fact_rewrites (SuppliedRuleBinding {rules,...}) views =
  let
    val is_fact = stated_by
      (map (fn (view : clasetFacts.view) => #theorem view) views)
  in
    List.filter (fn (theorem,sources) =>
      not (null sources) andalso is_fact theorem) rules
  end

(* Fact aliases retain compiled origins; normalization cannot spend them. *)
fun transport_bound_facts own_budget budget viewed
      (state as BoundSimplification {rules,policy,without_facts,...})
      facts =
  case map clasetFacts.schematic_view facts of
      [] => (state,[])
    | views =>
  let
    val (theorems,sources) = ListPair.unzip (fact_rewrites rules views)
    val basis = bound_simplification_simpset viewed
      (if null theorems then state else without_facts theorems)
    val allowance =
      view_allowance (steps_left own_budget budget) (#charge policy)
    fun renew () =
      ignore (#renew_shared allowance view_allowance_steps)
    val local_policy =
      {charge= #charge allowance,keep_abstraction= #keep_abstraction policy}
    val prepared = simpLib.prepare_child_first local_policy basis
    fun candidate theorem =
      let
        val specialised = Drule.SPEC_ALL theorem
        val (premises,equation) =
          boolSyntax.strip_imp_only (concl specialised)
        val (left,right) = boolSyntax.dest_eq equation
        val assumptions = map Thm.ASSUME premises
        val normal = #normalize prepared assumptions left
        val left' = boolSyntax.rhs (concl normal)
      in
        if aconv left left' orelse aconv left' right then NONE
        else
          let
            val right' = boolSyntax.rhs
              (concl (#normalize prepared assumptions right))
            val body = List.foldl
              (fn (assumption,th) => Thm.MP th assumption)
              specialised assumptions
            val derived = Thm.TRANS (Thm.SYM normal) body
            val discharged = List.foldr
              (fn (premise,th) => Thm.DISCH premise th) derived premises
          in
            if aconv left' right' orelse
               not (support_preserved specialised discharged) then NONE
            else SOME (List.foldl
              (fn (assumption,th) => Drule.ADD_ASSUM assumption th)
              discharged (hyp specialised))
          end
      end
    fun alias source =
      let
        val theorem = #2 (simpLib.source_rewrite source)
        val _ = renew ()
      in
        case candidate theorem of
            NONE => NONE
          | SOME derived =>
              let val (other,undo) = rename_view_variables theorem
              in case candidate other of
                  SOME renamed => if aconv (concl derived)
                      (undo (concl renamed))
                    then SOME (source,Drule.GEN_ALL derived) else NONE
                | NONE => NONE end
      end
      handle HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
           | e => if #exhausted allowance e then NONE else raise e
    fun transport (view : clasetFacts.view) =
      let
        val _ = renew ()
        val conversion = finish_rule_normal_form local_policy curry_premises
          (#normalize prepared [])
        val derived = clasetFacts.transport_view conversion view
        val theorem = #theorem derived
      in
        if aconv (concl theorem) (concl (#theorem view)) orelse
           aconv (concl theorem) boolSyntax.T orelse
           not (support_preserved (#theorem view) theorem) then NONE
        else SOME derived
      end
      handle HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
           | e => if #exhausted allowance e then NONE else raise e
  in
    (add_bound_fact_aliases
       (List.mapPartial alias (List.concat sources)) state,
     List.mapPartial transport views)
  end

fun add_transported_facts consumer budget transported cs =
  let
    fun implication theorem =
      boolSyntax.is_imp_only (concl (Drule.SPEC_ALL theorem))
    fun add (view : clasetFacts.view, state as (current, from)) =
      if implication (#source view) andalso implication (#theorem view) then
        let
          val (name, index) = transport_name current from
          val _ = searchBudget.charge budget searchBudget.Application
        in
          (clasetLib.add_derived_rule
             {kind=clasetRules.Dest,safe=false,prio=NONE}
             (name,#theorem view) current, index)
        end
        handle HOL_ERR _ => state
      else state
  in if consumer <> clasetLib.SearchFacts then cs
     else #1 (List.foldl add (cs, 0) transported) end

(* A plain theorem of the call is a rewrite and, where the consumer
   inserts it, an assumption too, which its own rewrite then takes
   away.  Isabelle's [using] makes it a premise only, and a goal can
   need the premise: simplified in the goal's context, it is a rule
   the goal reads as it reads its own predicates.  The two readings are
   ordered.  The call's own comes first, and a goal it leaves open is
   tried again with the rewrites of the theorems it inserted suspended;
   that result is taken only where it closes the goal.  The retry is
   charged to the invocation's budget, as every step of it is.

   Two kinds of theorem have no second reading.  One with variables of
   its own: the assumption, those variables fixed, does not state it.
   And one that states an equation: its premise rewrites as its
   citation does, at the goal's variables, and the citation's views
   and transport already read it against the goal's assumptions; the
   premise only loses the direction the citation keeps against an
   ambient converse (see [bound_converses]), and loops on it. *)
fun states_an_equation term =
  let val body = #2 (boolSyntax.strip_forall term)
  in
    if boolSyntax.is_imp_only body then
      states_an_equation (#2 (boolSyntax.dest_imp body))
    else if boolSyntax.is_conj body then
      states_an_equation (boolSyntax.lhand body) orelse
      states_an_equation (Term.rand body)
    else boolSyntax.is_eq body
  end

fun stated_premises environment (assumptions,_) =
  let
    fun inserted fact =
      let val statement = Thm.concl (clasetFacts.source fact)
      in
        not (clasetFacts.has_schematic_variables fact) andalso
        not (states_an_equation statement) andalso
        List.exists (Term.aconv statement) assumptions
      end
  in
    List.filter inserted (clasetFacts.facts environment)
  end

fun without_rewrites_of facts
      (BoundSimplification {rules,without_facts,...}) =
  case fact_rewrites rules (map clasetFacts.schematic_view facts) of
      [] => NONE
    | rewrites => SOME (without_facts (map #1 rewrites))

datatype transport_turn = FactTurn | DeclarationTurn

(* [facts] are the facts that may give the goal's normal forms new rules
   and rewrites. *)
fun bound_fact_reading separate viewed consumer own_budget budget body
      base_cs facts
      bound cs environment goal ctxt =
      let
        fun attempt views state current =
          (SOME (body views state current environment goal ctxt),NONE)
          handle exn as HOL_ERR _ => (NONE,SOME exn)
        val initial = attempt [] bound cs
        fun result (SOME answer,_) = answer
          | result (_,SOME error) = raise error
          | result _ = raise ERR "process_clasimp_bound_fact_views"
              "missing result"
        fun improve () =
          let
            val (next,transported) =
              transport_bound_facts own_budget budget viewed bound facts
            val fact_cs = add_transported_facts consumer budget transported cs
            val same = Portable.pointer_eq (bound,next) andalso
              Portable.pointer_eq (cs,fact_cs)
            val start = if same then initial
                        else attempt transported next fact_cs
            (* Only closure could improve on one residual. Don't build
               declaration views when the original problem admits a
               separating interpretation of its undeclared operators. *)
            val completed =
              if (case start of
                      (SOME ([_],_),_) => separate DeclarationTurn
                    | _ => false)
              then #1 start
              else SOME (with_claset_transport
                own_budget budget viewed next
                (transport_rule_inventory consumer base_cs cs) fact_cs
                (fn current => body [] next current environment)
                start goal ctxt)
              handle HOL_ERR _ => NONE
          in
            case (initial,completed) of
                ((SOME (goals,_),_),SOME (new_goals,validate)) =>
                  if length new_goals < length goals then (new_goals,validate)
                  else result initial
              | ((NONE,_),SOME answer) => answer
              | _ => result initial
          end
      in
        case initial of
            (SOME ([],validate),_) => ([],validate)
          | (SOME answer,_) => left_with own_budget budget answer
              (fn () => case answer of
                   ([_],_) => if separate FactTurn then answer else improve ()
                 | _ => improve ())
          | _ => improve ()
      end

(* A goal's private allowance belongs to this reading only. Do not
   turn exhaustion into HOL_ERR inside the search: ORELSE would then
   try yet another way to close the goal. *)
exception ClosingSpent

fun closing_allowance ctxt =
  case clasetLib.reading_budget ctxt of
      SOME reading => searchBudget.child reading closing_limits
    | NONE => searchBudget.create closing_limits

(* Where the invocation inserts its implications, a fact read with its
   rewrites as well, which the first reading did, would take its inserted
   copy away.  So the implications are premises and nothing else there,
   unless the search can meet one at a type that no copy has. *)
fun bound_fact_views separate defer viewed consumer own_budget budget
      body base_cs bound cs environment goal ctxt =
  let
    val facts = clasetFacts.facts environment
    fun reading_as closing facts state =
      bound_fact_reading separate viewed consumer own_budget budget
        (fn views => body {closing=closing,facts=facts,views=views})
        base_cs facts state cs environment
    (* The readings after the first are taken only where they close the
       goal, see [clasetLib.closing_retry].  Each goal they search has an
       allowance, as no limit of the search's own ends it: safe rules can
       go on for ever at any depth.  The reading ends at the first goal
       that stays open, so at most one goal spends its allowance in
       vain, and the call is not charged: it may have to close thousands
       of easy goals.  All of them together have the budget of the
       reading.
         Save a depth cut with its own rule views, goals and validation.
       Another transport attempt can use the residual's vocabulary, so
       wait for it before doing any more search. The alternate spelling
       of [at_offsets] has a different goal and a validation of its own. *)
    fun reading facts state current context =
      let
        val finish = ref NONE
        fun whole g = boolSyntax.goal_eq g current
        fun save g limit prove =
          if whole g then finish := SOME (limit,prove) else ()
        val attempt = reading_as (SOME (save,whole)) facts state
        val result = simplified attempt current context
        fun close proof =
          case proof of
              SOME th => ([], K th)
            | NONE => result_of result
        (* A proof here is of the goal with fact copies inserted. When
           taken outside the invocation their validation must follow it.
           Reconstruct the copies from the actual facts on the same
           budget and continue only on the same goal. *)
        fun later limit prove outer env =
          let
            fun given fact =
              (searchBudget.charge limit searchBudget.Candidate;
               #theorem (clasetFacts.literal_view fact))
            fun complete g _ =
              if boolSyntax.goal_eq g current then close (prove ())
              else raise ERR "bound_fact_views" "different fact copies"
          in
            (* The original reading's guard is no longer on the stack.
               Its budget still owns the charges made through limit. *)
            searchBudget.on_cutoff limit
              (fn _ => raise ERR "bound_fact_views" "closing work spent")
              (fn () =>
                if boolSyntax.goal_eq outer current then close (prove ())
                else Tactical.THEN
                  (clasetLib.INSERT_FACTS_TAC_BUDGETED limit
                     (map given (clasetFacts.facts environment)), complete)
                  outer env)
          end
      in
        case (result, !finish) of
            (Simplified (answer as ([], _)), _) => answer
          | (_, SOME (limit,prove)) =>
              searchBudget.on_refusal limit (fn _ => result_of result)
                (fn () => close (prove (defer o later limit)))
          | _ => result_of result
      end
      handle ClosingSpent => raise ERR "bound_fact_views"
                                   "work budget of the reading spent"
    fun premises goal =
      Option.map (reading facts)
        (without_rewrites_of (stated_premises environment goal) bound)
  in
    case clasetLib.fact_reading environment ctxt of
        clasetLib.FactRules =>
          clasetLib.closing_retry
            {own_budget = if own_budget then SOME budget else NONE}
            (reading_as NONE facts bound) premises goal ctxt
      | clasetLib.FactPremises =>
          let
            val (implications,others) =
              List.partition clasetLib.assumed_only facts
            val left_out = implications @ stated_premises environment goal
          in
            reading others
              (Option.getOpt (without_rewrites_of left_out bound, bound))
              goal ctxt
          end
      | clasetLib.FactPremisesAndRules =>
          Option.getOpt (premises goal, reading facts bound) goal ctxt
  end

fun process_clasimp_bound_fact_views defer viewed consumer own_budget budget
      runtime body
      base_cs base_ss =
  process_clasimp_bound_args consumer own_budget budget runtime
    (bound_fact_views (K false) defer viewed consumer own_budget budget
       body base_cs)
    base_cs base_ss

(* Search tactics benefit from putting extensional equalities into their
   pointwise form before simplification and rule search, in the same two
   readings the terminal step takes.  The conversion is deliberately
   root-only: expanding a nested test such as [f = EMPTY] would lose a
   useful case split, and a pointwise goal must not be extensionalized
   again.

   Which of the two readings an equation is given is this layer's
   default and not the invocation's, and the invocation has the better
   claim where one of its own rewrites states a reading: Isabelle's
   [fun_eq_iff] names the applied one outright.  Only a rewrite of
   equations between functions states one -- [states_a_reading] is
   that test, and it is what keeps every other rewrite that happens to
   match the goal's statement out of the decision -- and the step
   stands down for one that takes this equation where it stands.
   Taken first, the default puts the equation out of that rewrite's
   reach for good -- a membership at a constant-headed side that is a
   predicate short of an argument, and no set, meets none of the facts
   the predicate's own are stated on, and no rewrite brings the two
   readings back together. *)
(* [Conv.REWR_CONV] rejects a theorem it cannot read as a rewrite when
   it is given the theorem, not when the conversion is run, so the
   rejection escapes a [can] that is handed the conversion already
   built.  Applying it inside the [can] is what keeps one unusable
   rewrite in the simpset from raising out of the test and standing
   the step down everywhere. *)
fun read_by_a_rewrite candidates term =
  let
    fun readings theorem =
      Drule.CONJUNCTS (Drule.SPEC_ALL theorem) handle HOL_ERR _ => [theorem]
    fun applies theorem =
      states_a_reading theorem andalso
      Lib.can (fn subject => Conv.REWR_CONV theorem subject) term
  in
    List.exists (List.exists applies o readings) candidates
  end

val function_equation =
  Lib.can (Type.dom_rng o Term.type_of o boolSyntax.lhs)

(* [get_candidates] gives the rewrites that may state a reading. *)
fun supplied_reading get_candidates term =
  function_equation term andalso read_by_a_rewrite (get_candidates ()) term

fun reads_as_supplied rewrites term =
  not (null rewrites) andalso
  supplied_reading (fn () => List.filter may_state_a_reading rewrites) term

fun extensional_normalize {readings,heads} written_out =
  let val reads = supplied_reading (fn () => Susp.force readings)
  in
    Tactical.CONV_TAC
      (Conv.CHANGED_CONV
         (fn term =>
            if reads term then
              raise ERR "extensional_normalize"
                "a rewrite of the invocation's takes the equation"
            else if written_out term then
              raise ERR "extensional_normalize"
                "a supplied rule states a side at the function level"
            else
              Conv.REWR_CONV (extensional_rule heads term) term))
  end

fun extensional_normalize_with charge inventory written_out =
  let val normalize = extensional_normalize inventory written_out
  in fn goal => (charge (); normalize goal) end

fun search_stages limit =
  let
    fun loop bound stages =
      if bound >= limit then List.rev (limit :: stages)
      else loop (bound * 2) (bound :: stages)
  in
    if limit <= 0 then [] else loop 1 []
  end

(* What a search has come to: a proof, or none so far and the way to go on
   with it. *)
datatype deeper_search =
    Closed of Abbrev.goal list * Abbrev.validation
  | Open of unit -> deeper_search

fun ended () = Open ended

(* The free variables that the rules' hypotheses fix. The rules' other
   free variables are their parameters. *)
fun variables_fixed_by claset =
  List.foldl
    (fn ((_, (_, theorem)), variables) =>
       Term.FVL (Thm.hyp theorem) variables)
    Term.empty_tmset (clasetLib.rules_of claset)

(* Same types and assumption order, and a bijection on free variables.
   Leave fixed variables alone and keep unknowns of an enclosing search
   distinct from ordinary variables. *)
fun goal_renaming fixed ((asl, w), (asl', w')) =
  let
    (* Match the conclusions before even walking the assumption lists.
       The identities kept by raw_match count on both sides: no other
       variable can be renamed to one of them. *)
    fun injective used [] = true
      | injective used ({redex, residue} :: more) =
          is_var residue andalso not (HOLset.member (used, residue)) andalso
          clasetMeta.is_meta redex = clasetMeta.is_meta residue andalso
          let val pinned = fixed ()
          in
            not (HOLset.member (pinned, redex)) andalso
            not (HOLset.member (pinned, residue)) andalso
            injective (HOLset.add (used, residue)) more
          end
    fun match [] [] ((rename, ids), _) =
          if injective ids rename then SOME rename else NONE
      | match (t :: ts) (u :: us) ((rename, ids), (_, types)) =
          (case Term.raw_match types ids t u (rename, []) of
               next as (_, ([], _)) => match ts us next
             | _ => NONE)
      | match _ _ _ = NONE
  in
    match (w :: asl) (w' :: asl') (([], Term.empty_tmset), ([], []))
    handle HOL_ERR _ => NONE
  end

(* Runs searches one after the other, each on what the call that [call]
   is charged for has earned of [deeper_allowance] by now and has not
   spent, or on the part for [deeper_least] where that is more, so a goal
   whose search finds nothing does not take from the next what that one
   needs.  What is given beyond the earned comes out of [deeper_pool].
     The call can come to a goal again with other rules.  A rule that the
   goal can use changes what the search at the given depth does.  Where
   that search has done just what an earlier one for the goal did, by its
   statistics, a deeper one would most likely repeat what the one before
   did, so it follows only if it may go on for longer than that one.
     A search that proves its goal costs nothing: only the goals left open
   use up what later ones are given, however many the call proves.  A
   search that goes on does so on what the call has earned since. *)
fun deeper_searches call =
  let
    fun combine operation (a : searchBudget.usage, b : searchBudget.usage)
          : searchBudget.usage =
      let
        fun of_kind (kind : searchBudget.usage -> int) =
          operation (kind a, kind b)
      in
        {candidates = of_kind #candidates,
         applications = of_kind #applications,
         normalization = of_kind #normalization}
      end
    val plus = combine (op +)
    val minus = combine (fn (a, b) => Int.max (a - b, 0))
    val nothing : searchBudget.usage =
      {candidates = 0, applications = 0, normalization = 0}
    (* In thousands, as Moscow ML's integers have 31 bits. *)
    fun part units =
      combine (fn (whole, _) =>
          whole div 1000 * units div (deeper_after div 1000))
        (deeper_allowance, nothing)
    val start = #normalization (searchBudget.usage call)
    val spent = ref nothing
    val pool = ref deeper_pool
    val met = ref []
    val started = ref []
    val cuts = blastSearch.newCuts ()
    val fixed_by =
      memoUtil.keyed_memo
        (fn cs => fn cs' => Portable.pointer_eq (cs, cs'))
        variables_fixed_by
    fun left () =
      minus
        (part (Int.min
           (#normalization (searchBudget.usage call) - start,
            deeper_after)),
         !spent)
    (* [earned] is what the search was given of the earned, and the pair
       what it has cost so far: of the earned, and of the pool. *)
    fun go_on covers budget earned (paid_earned, paid_pool) work =
      let
        fun refund () =
          (spent := minus (!spent, paid_earned);
           pool := plus (!pool, paid_pool))
        fun charge () =
          let
            val used = searchBudget.usage budget
            val of_earned = combine Int.min (used, earned)
            val of_pool = minus (used, earned)
          in
            refund ();
            spent := plus (!spent, of_earned);
            pool := minus (!pool, of_pool);
            (of_earned, of_pool)
          end
      in
        searchBudget.with_refusals budget (fn owns =>
          case (work () handle e => (charge (); Portable.reraise e)) of
            blastSearch.BudgetFinished {result = SOME answer, ...} =>
              (refund (); Closed answer)
          | blastSearch.BudgetFinished _ => (charge (); ended ())
          | blastSearch.BudgetYielded {kind, usage, resume, ...} =>
              let
                val paid = charge ()
                val limit = searchBudget.LimitReached (kind, usage)
                val _ = if owns limit then () else raise limit
                (* More of another kind cannot get a new search past
                   this refusal. Check the current limit, including any
                   extensions made on earlier turns. *)
                val limits = searchBudget.limits budget
                fun enough (given : searchBudget.usage) =
                  case kind of
                      searchBudget.Candidate =>
                        #candidates given <= valOf (#candidates limits)
                    | searchBudget.Application =>
                        #applications given <= valOf (#applications limits)
                    | searchBudget.Normalization =>
                        #normalization given <= valOf (#normalization limits)
                val _ = covers := enough
                fun again () =
                  let
                    val more = left ()
                    val extend = searchBudget.extend budget
                  in
                    extend searchBudget.Candidate (#candidates more);
                    extend searchBudget.Application (#applications more);
                    extend searchBudget.Normalization (#normalization more);
                    go_on covers budget (plus (earned, more)) paid resume
                  end
              in
                Open again
              end)
      end
    (* The tableau sees the goal's free variables only as fresh Skolems.
       Renamings therefore share one deeper search unless the second
       could go farther than the first. Its continuation can be
       called only once: each goal resumes the search where the last one
       left it. The tableau closes its goal outright, so the renaming
       alone takes a proof back to the goal that asks for it. *)
    fun shared state rename =
      let
        fun next () =
          case !state of
              Closed _ => ()
            | Open resume => (state := ended (); state := resume ())
      in
        case !state of
            answer as Closed (goals, validate) =>
              if null rename then answer
              else Closed (goals, Thm.INST rename o validate)
          | Open _ => Open (fn () => (next (); shared state rename))
      end
    fun allowance earned =
      combine Int.max (earned, combine Int.min (part deeper_least, !pool))
    fun limits (given : searchBudget.usage) =
      {candidates = SOME (#candidates given),
       applications = SOME (#applications given),
       normalization = SOME (#normalization given)}
    fun search cs goal statistics work =
      let
        val earned = left ()
        val given = allowance earned
        fun repeats (goal', statistics', candidates) =
          #candidates given <= candidates andalso
          statistics = statistics' andalso boolSyntax.goal_eq goal goal'
        (* A proof needs no allowance. Prefer it to an open search, even
           if a newer search of the same form has a larger allowance. *)
        fun previous proved (goal', statistics', covers, cs', state) =
          if Portable.pointer_eq (cs, cs') andalso statistics = statistics'
             andalso (case !state of Closed _ => proved | _ => not proved)
             andalso (proved orelse !covers given)
          then Option.map (shared state)
                 (goal_renaming (fn () => fixed_by cs) (goal', goal))
          else NONE
        fun start () =
          let
            val budget = searchBudget.create (limits given)
            val covers = ref (K true)
            val state = ref (go_on covers budget earned (nothing, nothing)
                               (fn () => work cuts budget))
          in
            started := (goal, statistics, covers, cs, state) :: !started;
            shared state []
          end
      in
        case Lib.get_first (previous true) (!started) of
            SOME answer => answer
          | NONE =>
              if List.exists repeats (!met) then ended ()
              else
                (met := (goal, statistics, #candidates given) :: !met;
                 case Lib.get_first (previous false) (!started) of
                     SOME answer => answer
                   | NONE => start ())
      end
    (* A search that its depth did not cut has tried all there is. *)
    fun search_after cs goal (SOME statistics) work =
          if #cut_by_depth (statistics : blastSearch.statistics) then
            search cs goal statistics work
          else ended ()
      | search_after _ _ NONE _ = ended ()
    (* The closing reading also charges the goal and its reading, even
       on a proof. Never move a continuation to another goal's budget. *)
    fun finish parent work =
      let
        val earned = left ()
        val budget = searchBudget.child parent (limits (allowance earned))
      in
        go_on (ref (K true)) budget earned (nothing, nothing)
          (fn () => work budget)
      end
  in
    (search_after,finish)
  end

(* As in tableau replay, cited hypotheses can support rule steps.
   They are not additional premises to search. *)
fun supported charge cited asl th =
  List.all (fn h => in_branch charge asl h orelse in_branch charge cited h)
    (Thm.hyp th)

(* With a citation as an assumption, different branches may reach it
   through many of the same introductions. Try the paths that need only
   matching before running a separate tableau for each branch. Cache
   just the implications, never the assumptions that justify their use.
   Each path search gets the same share as a witness trial. *)
fun intro_paths_from sources budget cs given ctxt =
  let
    val part = clasetLib.unsafe_part cs
    val extra = not (Termtab.is_empty sources)
    val known = ref Termtab.empty
    val attempt = searchBudget.child budget
      {candidates = NONE, applications = NONE, normalization = NONE}
    val {candidate, application, normalization} = searchBudget.charger attempt
    val view = clasetNet.termView candidate (K false) true
    val cited = Context.Data.get clasetLib.assumed_hypotheses ctxt
    fun external h = in_branch candidate given h andalso
                     in_branch candidate cited h
    (* Keep the width outside abstractions as well as total size.
       Growing steps can use it in the branch index without walking
       their argument a second time. *)
    fun leaf _ _ = (candidate (); (1,1))
    val measure = raw_fold
      {atom = leaf, bv = leaf,
       comb = fn _ => fn (a,x) => fn (b,y) =>
         (candidate (); (a+b+1,x+y+1)),
       abs = fn _ => fn _ => fn (n,_) => (candidate (); (n+1,1))} 0
    fun size t = #1 (measure t)
    (* A type variable can occur many times in a premise. Before
       specializing it to a compound type, pay for the instantiated
       type tree at every occurrence, even under a constant. *)
    fun type_size sub ty =
      (candidate ();
       if Type.is_vartype ty then
         case Lib.subst_assoc (equal ty) sub of
             NONE => 1
           | SOME u => type_size [] u
       else List.foldl (fn (t,n) => type_size sub t + n) 1
              (#Args (Type.dest_thy_typeid ty)))
    fun weight sub tm =
      let
        (* raw_fold visits each binder variable as an atom. *)
        val total = ref 0
        fun visit _ t = total := !total + type_size sub (type_of t)
      in
        raw_fold {atom = visit, bv = K (K ()), comb = K (K I),
                  abs = K (K I)} 0 tm;
        !total
      end
    fun type_growth tys ps target =
      if null tys then map (K false) ps
      else
        let val base = weight tys target
        in map (fn t => weight tys t > base) ps end
    (* A chain of nested applications has many long common prefixes.
       Do not compare every suffix with the next. Group the subterms
       by their size, and do not open binders to invent arguments. *)
    fun width record tm =
      let
        fun visit t =
          let
            val _ = candidate ()
            val n = if is_comb t then visit (rator t) + visit (rand t) + 1
                    else 1
          in record n t; n end
      in visit tm end
    fun branch_terms asl =
      let
        val by_size = Susp.delay (fn () =>
          let
            val found = ref (Binarymap.mkDict Int.compare)
            fun note n t =
              let val ts = Option.getOpt (Binarymap.peek (!found,n),[])
              in found := Binarymap.insert (!found,n,t::ts) end
          in List.app (ignore o width note) asl; !found end)
        fun present n t =
          (candidate ();
           case Binarymap.peek (Susp.force by_size,n) of
               NONE => false
             | SOME list => in_branch candidate list t)
      in present end
    fun declared kind safe rule = Susp.delay (fn () =>
      let
        val t = concl rule
        fun same ({spec,thm,...} : clasetLib.aesop_rule) =
          (candidate (); #kind spec = kind andalso
           (not safe orelse #safe spec) andalso
           HOLset.isEmpty (Thm.hypset thm) andalso aconv t (concl thm))
      in candidate (); List.exists same
           (clasetLib.rules_for_derived_concl cs t) end)
    val disjunction = declared clasetRules.Intro false
                        clasetSeedTheory.DISJ_CINTRO_THM
    val conjunction = declared clasetRules.Intro true boolTheory.AND_INTRO_THM
    val projections = declared clasetRules.Elim true
                        clasetSeedTheory.CONJ_ELIM_THM
    val implication = declared clasetRules.Elim true
                        clasetSeedTheory.IMP_CELIM_THM
    (* Equal-size changes can enumerate permutations. Changing just
       the predicate, on the other hand, makes no new arguments. *)
    fun moves (n,t) (m,u) =
      n > m orelse (n = m andalso
        not (ListPair.allEq (fn (x,y) => aconv x y)
               (#2 (strip_comb t), #2 (strip_comb u))))
    (* Each path descends into one premise. A substitution can occur
       in several premises, but may not grow along any one path. *)
    fun dest n t =
      let
        fun strip 0 ps t = (List.rev ps,t)
          | strip k ps t =
              let val _ = candidate ()
                  val (p,q) = boolSyntax.dest_imp_only t
              in strip (k-1) (p::ps) q end
      in strip n [] t end
    fun instance tm ({subgoals, ...} : clasetLib.tag, (false, th)) =
          if subgoals = 0 then NONE else
          let
            val _ = candidate ()
            val _ = normalization ()
            val rule = Drule.SPEC_ALL th
            val (p, target) = dest subgoals (concl rule)
            (* The goal can have the short form [$? P] where the
               introduction states [?x. P x]. Match like with like. *)
            val (rule, q) =
              if is_comb tm andalso not (is_abs (rand tm)) andalso
                 is_comb target andalso is_abs (rand target) andalso
                 is_eta_redex (rand target) then
                let
                  val _ = normalization ()
                  val shorten = Lib.funpow (subgoals + 1) Conv.RAND_CONV
                                  Drule.ETA_CONV
                  val short = Conv.CONV_RULE shorten rule
                in (short, #2 (dest subgoals (concl short))) end
              else (rule, target)
            val fixed = Thm.hyp_frees rule
            val types = HOLset.listItems (Thm.hyp_tyvars rule)
            val raw as (_, (tys,_)) = Term.raw_match types fixed q tm ([],[])
            (* Count compound type copies before specializing. A
               clause can grow entirely in types, for example from
               P ([]:'a list) to P ([]:'a list list). *)
            val heavier = type_growth tys p q
            val _ = normalization ()
            val sub = Term.norm_subst raw
            val rigid = FVL [q] fixed
            val params = HOLset.difference (FVL p empty_tmset, rigid)
            (* Support from proving an earlier premise can contain
               variables not in the target. Freshen local parameters
               before that support reaches the rule by MP. *)
            fun apart v = (candidate (); v |-> genvar (type_of v))
            val rule =
              if HOLset.isEmpty params then rule
              else (normalization ();
                    Thm.INST (map apart (HOLset.listItems params)) rule)
            val local_types = Lib.set_diff (type_vars_in_term (concl rule))
                                (type_vars_in_term q @ types)
            fun separate ty = (candidate (); ty |-> Type.gen_tyvar ())
            val rule =
              if null local_types then rule
              else (normalization ();
                    Thm.INST_TYPE (map separate local_types) rule)
            val step = Drule.INST_TY_TERM sub rule
            val (a, b) = dest subgoals (concl step)
            val width = size b
            val growth = width - size q
            val sizes = map measure a
            val widths = map #1 sizes
            (* A disjunction can copy the argument into both
               alternatives. Each path still takes only one. *)
            fun bounded ((n,t), y) =
              n - size y <= growth orelse
              (boolSyntax.is_disj y andalso Susp.force disjunction
               andalso
               let val (l,r) = boolSyntax.dest_disj t
                   val (u,v) = boolSyntax.dest_disj y
               in bounded ((size l,l),u) andalso
                  bounded ((size r,r),v) end)
            val sized = ListPair.zip (widths,a)
            val larger = ListPair.map
              (fn ((pair,h),(_,n)) =>
                if h orelse moves pair (width,b) then SOME n else NONE)
              (ListPair.zip (sized,heavier),sizes)
          in
            if ListPair.allEq bounded (sized,p)
               andalso aconv b tm
            then SOME (ListPair.exists (fn (n,h) => h orelse n > width)
                         (widths,heavier), (ListPair.zip (larger,a),step))
            else NONE
          end
      | instance _ _ = NONE
    fun edges tm =
      case Termtab.lookup (!known) tm of
          SOME steps => steps
        | NONE =>
            let
              val steps = List.mapPartial
                (fn item => instance tm item handle HOL_ERR _ => NONE)
                (clasetLib.unify_intro_candidates_measured candidate
                   part view (tm, []))
              (* At equal depth prefer movement over expansion. *)
              val (growing,other) = List.partition #1 steps
              val steps = map #2 (other @ growing)
            in
              if null steps then ()
              else known := Termtab.update (tm, steps) (!known);
              steps
            end
    datatype turn = Proof of thm | Miss | More of unit -> turn
    (* Simplification can contract an abstraction in an assumption
       but not in a rule hypothesis. A forward step can also wait for
       the missing support, in either spelling, to be derived. *)
    fun justify assumed wait apply th =
      let
        fun reduce t =
          let
            val _ = normalization ()
            val eq = clasetRules.paired_step t
            (* Before contracting another redex at this root, pay for
               every copy the previous contraction introduced. *)
            val _ = size (boolSyntax.rhs (concl eq))
          in eq end
        fun shorten t =
          (normalization ();
           if is_abs t andalso is_eta_redex t then Drule.ETA_CONV t
           else raise Conv.UNCHANGED)
        fun next [] rule = apply rule
          | next (h::hs) rule =
              if assumed h then next hs rule
              else
                let
                  fun direct () = next hs rule
                  fun contracted eq =
                    let
                      val short = boolSyntax.rhs (concl eq)
                      fun resume () =
                        (normalization ();
                         next hs (Drule.PROVE_HYP
                           (Thm.EQ_MP (Thm.SYM eq) (Thm.ASSUME short)) rule))
                    in
                      (* A citation fixes the rule variables. It does not
                         prove the hypothesis in this simplified branch. *)
                      if assumed short then resume ()
                      else if external h then direct ()
                      else wait [(h,direct),(short,resume)]
                    end
                in
                  case SOME (size h; Conv.THENC
                         (Conv.TOP_DEPTH_CONV reduce,
                          Conv.DEPTH_CONV shorten) h)
                       handle Conv.UNCHANGED => NONE of
                      NONE => if external h then direct ()
                              else wait [(h,direct)]
                    | SOME eq => contracted eq
                end
      in next (Thm.hyp th) th end
    fun search derived negatives assumed remember present (asl, w) =
      let
        val justify = fn step => justify assumed (K NONE) SOME step
        (* Each remaining depth has its own memo table. All depths
           share the same charges and specialized rule instances.
           A negative entry records the busy nodes it depended on.
           A later proof makes the miss stale; a later cutoff also
           applies to the miss. A cycle without either is exhausted. *)
        datatype entry = Busy | Solved of thm
                       | Failed of bool * entry ref list | Visiting
        val postponed = ref false
        val blocked = ref ([] : entry ref list)
        val specialized = ref Termtab.empty
        fun more levels = ref Termtab.empty :: levels
        fun depend cell = (blocked := cell :: !blocked; false)
        fun stale root =
          let
            (* Each blocked node is visited at most once per query,
               including a miss reached through several premises. *)
            val visited = ref []
            fun visit cell =
              (candidate ();
               case !cell of
                   Solved _ => true
                 | Busy => depend cell
                 | Visiting => false
                 | saved as Failed (cut,deps) =>
                     (visited := (cell,saved) :: !visited;
                      cell := Visiting;
                      if cut then postponed := true else ();
                      List.exists visit deps))
            val retry = visit root
          in List.app (fn (cell,x) => cell := x) (!visited); retry end
        (* Follow growing premises first when their arguments can
           meet terms in the branch. A smaller side condition is not
           evidence for growth, nor is the last argument alone. *)
        fun toward NONE _ = true
          | toward (SOME width) p =
          let val args = #2 (strip_comb p)
              fun same t =
                (candidate ();
                 ListPair.allEq (fn (x,y) => (candidate (); aconv x y))
                   (args,#2 (strip_comb t)))
          in case args of
                 [] => false
               | [t] => present (width - 2) t
               | _ => List.exists same asl
          end
        (* Match parameters local to the unsolved premises against
           assumptions. A parameter shared by several premises must have
           the same instance throughout. *)
        fun supply phase edge path ps rule =
          let
            fun open_up th =
              if boolSyntax.is_exists (boolSyntax.lhand (concl th)) then
                (application (); normalization ();
                 open_up (Drule.SPEC_ALL (Thm.EQ_MP
                   (Conv.LEFT_IMP_EXISTS_CONV (concl th)) th)))
              else th
            val _ = candidate ()
            val th = open_up rule
            val (p,q) = boolSyntax.dest_imp_only (concl th)
            val (rest,target) = dest (length ps - 1) q
            val fixed = FVL [target] (Thm.hyp_frees th)
            val tyfixed = type_vars_in_term target @
                          HOLset.listItems (Thm.hyp_tyvars th)
            fun rigid (vars,types) t =
              (candidate (); HOLset.isSubset (FVL [t] empty_tmset,vars)
                andalso List.all (fn a => Lib.mem a types)
                          (type_vars_in_term t))
            val known = rigid (fixed,tyfixed)
            fun replay [] th = SOME th
              | replay ((h,larger)::hs) th =
                  let
                    val _ = application ()
                    val t = boolSyntax.lhand (concl th)
                    val proof = case h of
                        SOME u => (normalization (); SOME (Thm.ASSUME u))
                      | NONE => path (Susp.force larger) t
                  in
                    case proof of
                        SOME premise =>
                          (normalization (); replay hs (Thm.MP th premise))
                      | NONE => NONE
                  end
            (* Leave a premise for a path only when the others have
               determined all its parameters. Those terms always come
               from the branch, never from another path's conclusions. *)
            fun determined ((s,ids),(tys,tids)) =
              let fun bound {redex,residue} = redex
              in rigid (HOLset.addList (ids,map bound s),
                        map bound tys @ tids) end
            (* The same local match can lead to a path at several
               depths. Reuse its specialization, never its failure. *)
            fun equal same ({redex=x,residue=a},{redex=y,residue=b}) =
              (candidate (); same x y andalso same a b)
            fun same ((s,tys),(u,us)) =
              ListPair.allEq (equal aconv) (s,u) andalso
              ListPair.allEq (equal (fn t => fn v => t = v)) (tys,us)
            val tried = ref []
            (* A unary introduction can discharge the first premise
               from a fact. Compose while still schematic: a large type
               of the intermediate formula then needs no instantiation. *)
            fun prepare (sub as ((s,ids),(tys,tids))) supplied =
              let
                fun link ([(_,v)],r) =
                      let
                        fun matches h =
                          (candidate ();
                           ignore (Term.raw_match tids ids v h (s,tys)); true)
                          handle HOL_ERR _ => false
                      in
                        if HOLset.isEmpty (Thm.hypset r) andalso
                           determined sub v then
                          Option.map (fn h => (r,h)) (List.find matches asl)
                        else NONE
                      end
                  | link _ = NONE
                val first = if supplied then NONE
                            else Lib.get_first link (edges p)
                val (source,th,given) = case first of
                    NONE => (p,th,NONE)
                  | SOME (r,h) =>
                      (application (); normalization ();
                       (boolSyntax.lhand (concl r),Drule.IMP_TRANS r th,
                        SOME h))
                val heavy = type_growth tys (source::rest) target
                val _ = normalization ()
                val step = Drule.INST_TY_TERM (Term.norm_subst sub) th
                val (now,_) = dest (length ps) (concl step)
                val n = size target
                (* A matched premise already has a theorem. For one
                   searched at the new instance pay for its entire tree,
                   also below binders, before even looking up rules. *)
                fun grows (t,((larger,_),h)) = Susp.delay (fn () =>
                  let val (m,width) = measure t
                  in if isSome larger orelse h orelse moves (m,t) (n,target)
                     then SOME width else NONE end)
                val flags = ListPair.map grows
                  (now,ListPair.zip (ps,heavy))
              in (flags,step,given) end
            fun finish (sub as ((s,_),(tys,_))) done =
              let
                (* Different premises may supply the same bindings in
                   different orders. Keep the matching substitution
                   itself for replay, and order only the cache key. *)
                fun order cmp = Listsort.sort
                  (fn ({redex=x,residue=a},{redex=y,residue=b}) =>
                    (candidate (); cmp (x,y)))
                val key = (order Term.compare s,order Type.compare tys)
                val _ = candidate ()
                val term = concl rule
                val earlier = Option.getOpt
                  (Termtab.lookup (!specialized) term,[])
                fun reusable (r,k,_) =
                  (candidate (); Portable.pointer_eq (r,edge) andalso
                   same (k,key))
                fun plan () =
                  case List.find reusable earlier of
                      SOME (_,_,plan) => plan
                    | NONE =>
                        let
                          val plan = prepare sub (isSome (List.last done))
                          val plans = (edge,key,plan) :: earlier
                        in
                          specialized := Termtab.update (term,plans)
                                           (!specialized);
                          plan
                        end
              in
                if List.exists (fn k => same (k,key)) (!tried) then NONE
                else
                  let val _ = tried := key :: !tried
                      val (flags,step,given) = plan ()
                      val matches = List.rev done
                      val hs = if isSome given then given :: tl matches
                               else matches
                  in replay (ListPair.zip (hs,flags)) step end
              end
            (* Before copying compound types try the bindings which
               introduce no new type applications. The latter can get
               a depth cut, not just a definitive miss. *)
            val compound = ref []
            fun expands {redex,residue} =
              (candidate (); not (Type.is_vartype residue) andalso
               not (null (#Args (Type.dest_thy_typeid residue))))
            (* A direct match can fail on a later premise. In a second
               pass a rule leading to a fact can also suggest bindings.
               Every premise still needs a proof at the joint instance. *)
            datatype mode = Together | Direct | Guided
            val mode = ref Together
            (* A single introduction can distribute its parameters
               across multiple premises. Join matches against the
               branch before suggesting an instance. A nested join
               takes a level and does not stand in for proof. *)
            fun join depth [] next sub = next sub
              | join depth (u::us) next (sub as ((s,ids),(tys,tids))) =
                  let
                    fun rest chosen = join depth us next chosen
                    fun from h =
                      (candidate ();
                       rest (Term.raw_match tids ids u h (s,tys)))
                      handle HOL_ERR _ => NONE
                    fun deeper [] = NONE
                      | deeper levels =
                          let fun step ([],_) = NONE
                                | step (ps,_) =
                                    (candidate ();
                                     if null (tl levels) then
                                       (postponed := true; NONE)
                                     else join (tl levels) (map #2 ps)
                                            rest sub)
                          in Lib.get_first step (edges u) end
                  in
                    case Lib.get_first from asl of
                        NONE => deeper depth
                      | proof => proof
                  end
            fun match [] (sub as (_, (tys,_))) todo done =
                  if not (List.all (determined sub) todo) then NONE
                  else if !mode = Direct andalso List.exists expands tys then
                    (compound := (fn () => finish sub done) :: !compound;
                     NONE)
                  else finish sub done
              | match (t::ts) (sub as ((s,ids),(tys,tids))) todo done =
                  let
                    fun advance direct h next =
                      if direct then
                          match ts next todo (SOME h :: done)
                        else
                          let
                            val ((s',_),(tys',_)) = next
                            fun relevant {redex,residue} =
                              (candidate (); free_in redex t)
                            fun used {redex,residue} =
                              (candidate (); Lib.mem redex
                                               (type_vars_in_term t))
                            val progress = List.exists relevant
                                  (List.take (s',length s' - length s)) orelse
                              List.exists used (List.take
                                (tys',length tys' - length tys))
                            val complete = determined next t
                          in
                            if complete orelse progress then
                              match ts next
                                (if complete then todo else t::todo)
                                (NONE :: done)
                            else NONE
                          end
                    fun use direct u h =
                      (candidate ();
                       advance direct h (Term.raw_match tids ids u h (s,tys)))
                      handle HOL_ERR _ => NONE
                    (* A rule may already fix an unknown argument of
                       the question. In that case it need not match
                       backwards. Read its conclusion at an instance
                       determined by a fact; still prove the premise
                       by the usual backwards search. *)
                    fun forwards u =
                      let
                        fun offer ({subgoals,...} : clasetLib.tag,
                                   (false,th)) =
                              if subgoals = 0 then NONE else
                              let
                                val _ = candidate ()
                                val _ = normalization ()
                                val step = Drule.SPEC_ALL th
                                val (ps,q) = dest subgoals (concl step)
                                val fixed = Thm.hyp_frees step
                                val ids = HOLset.listItems
                                            (Thm.hyp_tyvars step)
                                fun from p h =
                                  let
                                    val _ = candidate ()
                                    val sub as (_, (tys,_)) =
                                      Term.raw_match ids fixed p h ([],[])
                                    val _ = type_growth tys [q] p
                                    val _ = normalization ()
                                    val (s,types) = Term.norm_subst sub
                                    val v = subst s (Term.inst types q)
                                    val _ = size v
                                  in use false u v end
                                  handle HOL_ERR _ => NONE
                                fun fact p =
                                  if rigid (FVL [p] fixed,
                                            type_vars_in_term p @ ids) q
                                  then Lib.get_first (from p) asl
                                  else NONE
                              in Lib.get_first fact ps end
                          | offer _ = NONE
                      in
                        let
                          fun local_var x = not (HOLset.member (fixed,x))
                          val any = clasetNet.termView candidate local_var true
                        in
                          Lib.get_first offer
                            (clasetLib.unify_intro_candidates_measured
                               candidate part any (u,[]))
                        end
                      end
                    val seen = ref Termtab.empty
                    fun suggest levels u =
                      let
                        val _ = candidate ()
                        fun through (ps,_) =
                          (candidate ();
                           case ps of
                               [(g,v)] =>
                                 (case Lib.get_first (use false v) asl of
                                      NONE =>
                                        if !mode = Together then NONE
                                        else if toward g v then
                                          suggest levels v
                                        else (case tl levels of
                                            [] => (postponed := true; NONE)
                                          | rest => suggest rest v)
                                    | answer => answer)
                             | [] => NONE
                             | _ =>
                                 (case join (if !mode = Together then []
                                             else levels) (map #2 ps)
                                         (advance false t) sub of
                                      NONE =>
                                        if !mode = Together then NONE
                                        else Lib.get_first (fn (_,v) =>
                                          Lib.get_first (use false v) asl) ps
                                    | proof => proof))
                        val fuel = length levels
                      in
                        if Option.getOpt (Termtab.lookup (!seen) u,0) >= fuel
                        then NONE
                        else (seen := Termtab.update (u,fuel) (!seen);
                              case Lib.get_first through (edges u) of
                                  NONE => if !mode = Together then NONE
                                          else forwards u
                                | answer => answer)
                      end
                  in
                    if (if !mode = Together then known t
                        else determined sub t) then
                      match ts sub todo (NONE :: done)
                    else case Lib.get_first (use true t) asl of
                        SOME th => SOME th
                      | NONE =>
                          let fun skip () =
                                match ts sub (t::todo) (NONE :: done)
                          in
                            if !mode = Direct then skip ()
                            else case suggest phase t of
                                NONE => if !mode = Together then NONE
                                        else skip ()
                              | proof => proof
                          end
                  end
            fun left () = not (null (!tried)) andalso null (tl phase)
            val initial = (([],fixed),([],tyfixed))
            val premises = p::rest
            fun attempt sub = match premises sub [] []
            (* A single fact may determine several local parameters
               together. Use it before combining separate suggestions
               for all the arguments of that fact. *)
            fun coupled u =
              (candidate (); HOLset.numItems
                (HOLset.difference (FVL [u] empty_tmset,fixed)) > 1)
            val together = Susp.delay (fn () => List.filter coupled premises)
            fun start Together =
                  (case Susp.force together of
                       [] => attempt initial
                     | us => (case join [] us attempt initial of
                                  NONE => attempt initial
                                | proof => proof))
              | start _ = attempt initial
            fun run how =
              (mode := how; compound := [];
               case start how of
                   NONE => if left () then (postponed := true; NONE)
                           else Lib.get_first
                             (fn f => f () handle HOL_ERR _ => NONE)
                             (List.rev (!compound))
                 | proof => proof)
            fun pass how = if left () then (postponed := true; NONE)
                           else run how
          in
            if known p then NONE
            else Lib.get_first pass
              (if List.all known rest then [Direct,Guided]
               else [Together,Direct,Guided])
          end handle HOL_ERR _ => NONE
        fun path phase tm =
          let
            val seen = hd phase
            fun try cell =
              let
                val was_cut = !postponed and previous = !blocked
                val _ = (cell := Busy; postponed := false; blocked := [])
                val proof =
                  if boolSyntax.is_disj tm andalso Susp.force disjunction
                  then either phase tm
                  else if boolSyntax.is_conj tm andalso Susp.force conjunction
                  then both phase tm
                  else Lib.get_first (follow phase) (edges tm)
              in
                case proof of
                    SOME th =>
                      (cell := Solved th;
                       postponed := was_cut; blocked := previous)
                  | NONE =>
                      (cell := Failed (!postponed,!blocked);
                       postponed := (was_cut orelse !postponed);
                       blocked := (if null (!blocked) then previous
                                   else cell :: previous));
                proof
              end
            fun lookup () =
              case Termtab.lookup (!seen) tm of
                SOME cell =>
                  (case !cell of
                       Solved th => SOME th
                     | Busy => (depend cell; NONE)
                     | Failed (cut,[]) =>
                         (if cut then postponed := true else (); NONE)
                     | _ =>
                         let
                           val old = !blocked and cut = !postponed
                         in
                           if stale cell then
                             (blocked := old; postponed := cut; try cell)
                           else NONE
                         end)
              | NONE =>
                  let val cell = ref Busy
                  in seen := Termtab.update (tm,cell) (!seen); try cell end
            val _ = candidate ()
          in
            if assumed tm then (normalization (); SOME (Thm.ASSUME tm))
            else if not extra then lookup ()
            else case derived tm of SOME th => SOME th | NONE => lookup ()
          end
        and both phase tm =
          let
            val _ = application ()
            val (l,r) = boolSyntax.dest_conj tm
            fun other () = Lib.get_first (follow phase) (edges tm)
          in
            case path phase l of
                NONE => other ()
              | SOME left =>
                  (case path phase r of
                       NONE => other ()
                     | SOME right =>
                         (normalization (); SOME (Thm.CONJ left right)))
          end
        and either phase tm =
          let val (l,r) = boolSyntax.dest_disj tm
          in
            application ();
            case path phase l of
                SOME th => (normalization (); SOME (Thm.DISJ1 th r))
              | NONE =>
                  (application ();
                   case path phase r of
                       SOME th => (normalization (); SOME (Thm.DISJ2 l th))
                     | NONE => Lib.get_first (follow phase) (edges tm))
          end
        and follow phase (ps, step) =
          let
            (* Each premise starts a path. Using a growth step on one
               cannot prevent growing on a different path. *)
            fun next grows t =
              if not (isSome grows) orelse assumed t orelse toward grows t
              then path phase t
              else case tl phase of
                  [] => (postponed := true; NONE)
                | levels => path levels t
            fun apply [] rule = SOME rule
              | apply (rest as (larger,p)::ps) rule =
                  (application ();
                   case next larger p of
                       SOME th =>
                         (case (normalization ();
                                apply ps (Thm.MP rule th)) of
                              NONE => supply phase step next rest rule
                            | proof => proof)
                     | NONE => supply phase step next rest rule)
          in
            candidate ();
            case justify step of
                SOME rule =>
                  (case apply ps rule of
                       NONE =>
                         (remember (ps,rule); NONE)
                     | proof => proof)
              | NONE => NONE
          end
        fun refute phase h =
          (candidate ();
           Option.map (fn th =>
             (normalization ();
              Drule.CONTR w (Thm.MP (Thm.NOT_ELIM (Thm.ASSUME h)) th)))
             (path phase (boolSyntax.dest_neg h)))
        fun seek now () =
          let
            val _ = (postponed := false; blocked := [])
            val answer = case Lib.get_first (refute now) negatives of
                NONE => path now w
              | answer => answer
          in
            case answer of
                SOME th => Proof th
              | NONE =>
                  if not (!postponed) then Miss
                  else More (seek
                    (Lib.funpow (Int.max (1,length now - 1)) more now))
          end
      in seek (more []) end
    (* A sibling may still have the citation as an implication, or
       a rule's hypothesis inside a conjunction. Make the consequences
       available only with proofs in this branch. *)
    fun atomic (asl,w) =
      let
        val facts = ref []
        val negatives = ref []
        val proofs = ref []
        val present = ref Termtab.empty
        val waiting = ref Termtab.empty
        val implications = ref []
        val pending = ref []
        fun known t = (candidate (); Termtab.defined (!present) t)
        (* Join failed introductions with forward results only on this
           branch. An instance may supply values for premise parameters
           shared by several links. Its hypotheses must stay fixed. *)
        fun rigid rule f = is_const f orelse
                           HOLset.member (Thm.hyp_frees rule,f)
        val consumers = ref []
        fun remember pair = consumers := pair :: !consumers
        val indexed = ref (Binarymap.mkDict (Lib.list_compare Term.compare))
        (* Only the head is needed: the step checks the arguments by
           matching. Indexing the entire premise would also normalize
           membership of an abstraction, which can duplicate arguments.
           A polymorphic constant can meet any instance of that constant. *)
        fun compare (x,y) =
          case (is_const x,is_const y) of
              (true,true) => KernelSig.id_compare
                (#Name (dest_thy_constid x),#Name (dest_thy_constid y))
            | (true,false) => LESS
            | (false,true) => GREATER
            | _ => Term.compare (x,y)
        val contacts = ref (Binarymap.mkDict compare)
        val resumed = ref []
        datatype contact = Demand of thm | Source of thm -> unit -> unit
        fun join head contact =
          let
            val _ = candidate ()
            val (rules,uses) = Option.getOpt
              (Binarymap.peek (!contacts,head),([],[]))
            fun pair rule use =
              (candidate (); resumed := use rule :: !resumed)
            val entry = case contact of
                Demand rule =>
                  (List.app (pair rule) uses; (rule::rules,uses))
              | Source use =>
                  (List.app (fn rule => pair rule use) rules;
                   (rules,use::uses))
          in contacts := Binarymap.insert (!contacts,head,entry) end
        fun index p rule =
          let
            val key = concl rule :: Thm.hyp rule
            val head = #1 (strip_comb p)
          in
            candidate ();
            if not (rigid rule head) orelse
               isSome (Binarymap.peek (!indexed,key)) then ()
            else (indexed := Binarymap.insert (!indexed,key,());
                  join head (Demand rule))
          end
        (* A forward result can meet any premise of a failed rule.
           Restate that premise first, keeping the others as questions.
           Never assume that they will be solved by the same result. *)
        fun demand ([],_) = ()
          | demand ([(_,p)],rule) = index p rule
          | demand (ps,rule) =
              let
                fun assume ((_,p),th) =
                  (application (); normalization ();
                   Thm.MP th (Thm.ASSUME p))
                val body = Susp.delay (fn () => List.foldl assume rule ps)
                fun discharge ((_,p),th) = (normalization (); Thm.DISCH p th)
                fun rotate _ [] = ()
                  | rotate seen (item::rest) =
                      let
                        val p = #2 item
                        fun first () =
                          let val last = List.foldr discharge
                                           (Susp.force body) rest
                          in discharge (item,List.foldl discharge last seen)
                          end
                      in
                        if known p then ()
                        else index p (if null seen then rule else first ());
                        rotate (item::seen) rest
                      end
              in rotate [] ps end
        (* A proof of a side condition answers its actual consumers.
           Do not add a new forward source for an intermediate term. *)
        val results = ref Termtab.empty
        val wanted = ref Termtab.empty
        fun deliver th =
          let
            val u = concl th
            fun wake use = (candidate (); resumed := use th :: !resumed)
          in
            candidate ();
            if Termtab.defined (!results) u then ()
            else (results := Termtab.update (u,th) (!results);
                  List.app wake (Option.getOpt
                    (Termtab.lookup (!wanted) u,[])))
          end
        (* A forward detour can answer an exact premise of an ordinary
           introduction without becoming a fact for further expansion. *)
        fun derived tm = (candidate (); Termtab.lookup (!results) tm)
        val search = search derived
        val sides = ref Termtab.empty
        val requested = ref false
        fun ask p =
          (candidate ();
           if Termtab.defined (!sides) p then ()
           else (sides := Termtab.insert_set p (!sides);
                 requested := true;
                 if Termtab.defined (!waiting) p then ()
                 else implications := p :: !implications))
        (* Project and apply implications once. Only a genuinely new
           fact wakes the implications waiting for its antecedent. *)
        fun add t proof =
          if known t then ()
          else
            let
              val _ = present := Termtab.insert_set t (!present)
              val _ = facts := t :: !facts
              val _ = if boolSyntax.is_neg t then negatives := t :: !negatives
                      else ()
              val _ = pending := t :: !pending
              val _ = case proof of
                  NONE => ()
                | SOME f => proofs := (t,f) :: !proofs
              val _ = candidate ()
              val _ = case Termtab.lookup (!waiting) t of
                  SOME todo => List.app (immediate t) todo
                | NONE => ()
            in
              if boolSyntax.is_conj t andalso Susp.force projections then
                let
                  val _ = application ()
                  val (l,r) = boolSyntax.dest_conj t
                  fun project f () = f (Thm.ASSUME t)
                in
                  add l (SOME (project Thm.CONJUNCT1));
                  add r (SOME (project Thm.CONJUNCT2))
                end
              else if boolSyntax.is_imp_only t andalso Susp.force implication
              then
                let val p = boolSyntax.lhand t
                in
                  if known p then immediate p t
                  else
                    (if Termtab.defined (!waiting) p orelse
                        Termtab.defined (!sides) p then ()
                     else implications := p :: !implications;
                     waiting := Termtab.map_default (p,[]) (Lib.cons t)
                                  (!waiting))
                end
              else ()
            end
        and immediate p t =
          (candidate ();
           if known (rand t) then ()
           else (application (); derive t (fn () => Thm.ASSUME p)))
        and derive t make =
          add (rand t) (SOME (fn () => Thm.MP (Thm.ASSUME t) (make ())))
        (* With fixed facts, advance the target and each outstanding
           antecedent one depth at a time. Only learning a new fact
           changes the branch on which earlier misses were obtained. *)
        fun start progress =
          let
            val previous = !facts
            val present = branch_terms previous
            val learned = ref false
            fun question p =
              if known p then NONE
              else
                let val todo = Termtab.lookup (!waiting) p
                    fun needed t = not (known (rand t))
                in
                  if (extra andalso (candidate (); Termtab.defined sources p))
                     orelse
                     List.exists needed (Option.getOpt (todo,[])) then
                    SOME ((p,true),
                      search [] known remember present (previous,p))
                  else if Termtab.defined (!sides) p andalso
                          not (Termtab.defined (!results) p) then
                    SOME ((p,false),
                      search [] known remember present (previous,p))
                  else NONE
                end
            fun run Miss [] = progress (K NONE)
              | run (Proof th) _ = SOME th
              | run state jobs =
                  let
                    fun step [] next =
                          if !learned then start progress
                          else progress (fn () =>
                            run (case state of More f => f () | _ => state)
                              (List.rev next))
                      | step ((key as (p,ordinary),f)::ts) next =
                          if known p orelse (not ordinary andalso
                             Termtab.defined (!results) p) then step ts next
                          else (application ();
                            case f () of
                                More k => step ts ((key,k)::next)
                              | Miss => step ts next
                              | Proof th =>
                                  (if ordinary then
                                     (add p (SOME (K th)); learned := true)
                                   else deliver th;
                                   step ts next))
                  in step jobs [] end
          in
            case search (!negatives) known remember present (previous,w) () of
                Proof th => SOME th
              | state => run state (List.mapPartial question (!implications))
          end
        fun discharge ((h,make),th) =
          (candidate ();
           if HOLset.member (Thm.hypset th,h) then
             (normalization (); Drule.PROVE_HYP (make ()) th)
           else th)
        val _ = List.app (fn h => add h NONE) asl
        val _ = implications := Termtab.fold (fn (p,_) => fn ps =>
          (candidate (); p::ps)) sources (!implications)
        val _ = facts := List.rev (!facts)
        val _ = negatives := List.rev (!negatives)
        (* Follow destructions only as far as the branch's vocabulary.
           A supported argument in each position need not be a supported
           tuple: saturate changes of predicate before changing arguments.
           Reconsider a guarded step on learning its missing hypothesis. *)
        val terms = branch_terms asl
        val analyzed = ref (Binarymap.mkDict (Lib.list_compare Term.compare))
        val guarded = ref Termtab.empty
        val postponed = ref []
        fun wait choices =
          let
            val used = ref false
            fun schedule (h,resume) =
              let fun wake () =
                    (candidate ();
                     if !used then () else (used := true; resume ()))
              in
                guarded := Termtab.map_default (h,[]) (Lib.cons wake)
                             (!guarded)
              end
          in List.app schedule choices end
        fun accepts a =
          let
            val args = #2 (strip_comb a)
            val source = branch_terms args
            fun admits y =
              List.exists (fn x => (candidate (); aconv x y)) args orelse
              let val n = width (K (K ())) y
              in terms n y orelse source n y end
          in fn u => List.all admits (#2 (strip_comb u)) end
        (* Keep new arguments local to a producer and its consumers.
           Within that path a step may preserve or project the arguments,
           never enlarge them again. Only the return to the original
           vocabulary yields a fact that can support arbitrary steps. *)
        val detours = ref []
        val seen = ref (Binarymap.mkDict (Lib.list_compare Term.compare))
        fun hold source th =
          let val key = [source,concl th]
          in
            candidate ();
            if isSome (Binarymap.peek (!seen,key)) then ()
            else (seen := Binarymap.insert (!seen,key,());
                  deliver th;
                  if extra then requested := true else ();
                  detours := (source,th) :: !detours)
          end
        fun forward transit t =
          let
            val source = case transit of NONE => t | SOME (a,_) => a
            val from = accepts source
            val through = if isSome transit then accepts t else from
            fun proof step =
              let
                val _ = normalization ()
                val premise = case transit of
                    NONE => Thm.ASSUME t
                  | SOME (_,producer) => producer
              in Thm.MP step premise end
            fun publish fixed th =
              let
                val u = concl th
                fun discharge proof =
                  (application (); normalization ();
                   publish false (Thm.MP th proof))
                fun await h =
                  let
                    val used = ref false
                    fun offer proof () =
                      if !used then () else (used := true; discharge proof)
                    fun learned () = offer (Thm.ASSUME h) ()
                  in
                    candidate ();
                    case Termtab.lookup (!results) h of
                        SOME proof => resumed := offer proof :: !resumed
                      | NONE =>
                          (ask h; wait [(h,learned)];
                           wanted := Termtab.map_default (h,[])
                             (Lib.cons offer) (!wanted))
                  end
              in
                if fixed orelse from u then add u (SOME (K th))
                else if boolSyntax.is_imp_only u andalso
                        Susp.force implication then
                  let val h = boolSyntax.lhand u
                  in if known h then discharge (Thm.ASSUME h)
                     else await h end
                else if not (isSome transit) orelse through u then
                  hold source th
                else ()
              end
            fun apply thm () =
              let
                val _ = normalization ()
                val rule = Drule.SPEC_ALL thm
                val (p,q) = boolSyntax.dest_imp_only (concl rule)
                val (f,xs) = strip_comb p
                val (g,ys) = strip_comb q
                fun same (x,y) = (candidate (); aconv x y)
                fun analyze () =
                  let val _ = size p + size q
                      val _ = weight [] p + weight [] q
                      val tys = type_vars_in_term p @
                        HOLset.listItems (Thm.hyp_tyvars rule)
                      val vars = FVL [p] (Thm.hyp_frees rule)
                  in HOLset.isSubset (FVL [q] empty_tmset,vars)
                     andalso List.all (fn ty => (candidate (); Lib.mem ty tys))
                               (type_vars_in_term q)
                  end
                fun determined () =
                  let val key = concl thm :: Thm.hyp thm
                  in
                    candidate ();
                    case Binarymap.peek (!analyzed,key) of
                        SOME b => b
                      | NONE =>
                          let val b = analyze ()
                          in
                            analyzed := Binarymap.insert (!analyzed,key,b);
                            b
                          end
                  end
                fun follow fixed =
                  let
                    val _ = candidate ()
                    val ids = Thm.hyp_frees rule
                    val tids = HOLset.listItems (Thm.hyp_tyvars rule)
                    val sub as (_, (tys,_)) =
                      Term.raw_match tids ids p t ([],[])
                    val _ = type_growth tys [q] p
                    val _ = application ()
                    val _ = normalization ()
                    val step = Drule.INST_TY_TERM (Term.norm_subst sub) rule
                    val _ = if fixed then ()
                            else ignore (size (rand (concl step)))
                  in publish fixed (proof step) end handle HOL_ERR _ => ()
              in
                if not (rigid rule f andalso rigid rule g) then ()
                else if isSome transit then
                  (if determined () then follow false else ())
                else if type_of f = type_of g andalso
                        ListPair.allEq same (xs,ys)
                then follow true
                else postponed := (fn () => if determined () then follow false
                                            else ()) :: !postponed
              end handle HOL_ERR _ => ()
            fun offer derived ({spec,info,thm,...} : clasetLib.aesop_rule) =
              if (candidate (); #kind spec = clasetRules.Dest andalso
                  Portable.pointer_eq (#1 (#rl info),derived))
              then justify known wait (fn rule => apply rule ()) thm
              else ()
            fun consider (_, (true,th)) =
                  (candidate (); List.app (offer th)
                    (clasetLib.rules_for_derived_concl cs (concl th)))
              | consider _ = ()
            val _ = candidate ()
            fun consume rule () =
              if known (rand (concl rule)) then () else apply rule ()
            val _ = if isSome transit then
                      join (#1 (strip_comb t)) (Source consume)
                    else case Termtab.lookup (!guarded) t of
                        NONE => ()
                      | SOME todo => List.app (fn resume => resume ()) todo
          in
            List.app consider (clasetLib.unify_elim_candidates_with
              {checkpoint=candidate,derive=normalization} part view
              (t,[]) NONE)
          end
        (* Return to cheap paths after each successful excursion. *)
        val backlog = ref []
        fun visit () =
          if not (null (!pending)) then ()
          else case !resumed of
              run::rest => (resumed := rest; run (); visit ())
            | [] =>
                case !backlog of
                    [] => if null (!detours) then ()
                          else (backlog := List.rev (!detours);
                                detours := []; visit ())
                  | (item as (_,th))::todo =>
                      (backlog := todo;
                       if known (concl th) then ()
                       else forward (SOME item) (concl th);
                       visit ())
        (* Give direct consequences their turn before growing the
           backwards paths. A new fact changes the search; otherwise
           resume the same questions at their next depth. *)
        fun advance more =
          let
            val unseen = !pending
            val _ = pending := []
            val _ = List.app (forward NONE) (List.rev unseen)
            fun update () =
              let val todo = !postponed
              in postponed := []; List.app (fn f => f ()) (List.rev todo) end
          in
            if null (!pending) then update () else ();
            if null (!pending) andalso
               not (null (!resumed) andalso null (!detours) andalso
                    null (!backlog) andalso
                    Binarymap.numItems (!contacts) = 0) then
              (List.app demand (!consumers); consumers := []; visit ())
            else ();
            if null (!pending) andalso not (!requested) then more ()
            else (requested := false; start advance)
          end
        val result = start advance
      in Option.map (fn th => List.foldl discharge th (!proofs)) result end
    (* Safe closing can leave the other conjuncts untouched after a
       failure. Open their implications without invoking wrappers. *)
    fun close (g as (asl, w)) =
      (candidate ();
       if boolSyntax.is_conj w andalso Susp.force conjunction then
         (application ();
          case close (asl, boolSyntax.lhand w) of
              NONE => NONE
            | SOME left => Option.map
                (fn right => (normalization (); Thm.CONJ left right))
                (close (asl, rand w)))
       else if boolSyntax.is_imp_only w then
         let val h = boolSyntax.lhand w
         in
           application ();
           Option.map (fn th => (normalization (); Thm.DISCH h th))
             (close (h :: asl, rand w))
         end
       else witnessed_allowance attempt witnessed_share witnessed_share
              (fn () => atomic g))
    fun shortcut g =
      searchBudget.on_refusal attempt (K NONE) (fn () => close g)
  in
    shortcut
  end

val intro_paths = intro_paths_from Termtab.empty

(* A closing reading can leave both the goal at which the tableau
   stopped and siblings the search has yet to reach. Use what is left
   of the allowance at the depth cut to try to close all of them. *)
fun finish_tableau budget finish depth cs given ctxt (goals,validate) defer =
  let
    val cited = Context.Data.get clasetLib.assumed_hypotheses ctxt
    val path = intro_paths budget cs given ctxt
    (* A disjunction can leave the same question with different extra
       assumptions. Keep the last tableau proof of each conclusion; it
       applies to just those siblings that supply all its hypotheses. *)
    val answers = ref Termtab.empty
    val {candidate, ...} = searchBudget.charger budget
    fun deep (goal as (_, w)) =
      case finish (fn work =>
             tableauLib.CS_BLAST_DEEPER_RESUMABLE work cs depth goal ctxt) of
          Closed (_, prove) =>
            let val th = prove []
            in answers := Termtab.update (w, th) (!answers); SOME th end
        | Open _ => NONE
    fun search (g as (asl, w)) =
      (candidate ();
       case Termtab.lookup (!answers) w of
           SOME th => if supported candidate cited asl th then SOME th
                      else path g
         | NONE => path g)
    (* Matching spends no deeper allowance. Hold just the first
       tableau and its continuation for any pending sum reading. *)
    fun solve _ proofs [] = SOME (validate (List.rev proofs))
      | solve hold proofs (g :: gs) =
          case search g of
              SOME th => solve hold (th :: proofs) gs
            | NONE =>
                let
                  fun resume () =
                    case deep g of
                        SOME th => solve (K false) (th :: proofs) gs
                      | NONE => NONE
                in if hold resume then NONE else resume () end
  in
    solve defer [] goals
  end

(* The tableau search has no step that reduces a pair, and the safe steps
   before it leave the goal as it stood for the classical one. *)
fun PAIRS_REDUCED_TAC (goal as (asl, w)) =
  if List.exists clasetReplay.has_split_redex (w :: asl) then
    clasetReplay.SPLIT_CONV_TAC goal
  else Tactical.ALL_TAC goal

(* Try the witness-producing tableau at its invocation bound, then deepen
   the classical engine geometrically.  Deepening the tableau from depth
   one would repeat its whole frontier at every stage.  Both legs are
   bounded, and tableau witnesses are not hidden behind a complete
   classical traversal.  Where both have failed and the bound has cut the
   tableau, it goes on at greater depths, on the budget [deeper] gives
   it, if there is one.
     [searched] holds the goals that have come to the deeper search with
   the same [tableau_cs], each with the way to go on with that search: the
   tableau would do the same again on them.  [new_steps] makes the
   classical search fail where it would do the same again (see
   [unless_repeated]). *)
fun staged_auto_search {tableau_tac, depth_tac} {deeper, searched, new_steps}
      {blast, depth} tableau_cs classical_cs goal =
  let
    val earlier =
      List.find (fn (goal', _) => boolSyntax.goal_eq goal goal') (!searched)
    val failed = ref (NONE : blastSearch.statistics option)
    fun report engine bound tactic goal ctxt =
      let
        val result = tactic goal ctxt
        val suffix =
          if engine = "classical" then
            ", expansions=" ^ Int.toString (clasetSearch.node_count ())
          else
            ", enable 'blast' trace level 2 for expansion statistics"
        val _ =
          traceUtil.trace (traceUtil.level_of tracer ctxt) 1
            (fn () =>
              engine ^ " search solved at stage " ^ Int.toString bound ^
              suffix)
      in
        result
      end
    val tableau =
      if blast <= 0 orelse Option.isSome earlier then []
      else
        [report "tableau" blast
           (Tactical.THEN
              (PAIRS_REDUCED_TAC, tableau_tac failed tableau_cs blast))]
    val classical =
      new_steps
        (Tactical.FIRST
           (map
              (fn bound =>
                report "classical" bound
                  (depth_tac {dup = false} bound classical_cs))
              (search_stages depth)))
    fun deepening search goal ctxt =
      let
        val reached =
          case earlier of
              SOME (_, go_on) => go_on ()
            | NONE =>
                search tableau_cs goal (!failed)
                  (fn cuts => fn budget =>
                     tableauLib.CS_BLAST_DEEPER_SHARING cuts budget
                       tableau_cs blast goal ctxt)
        fun searched_with go_on =
          searched := (goal, go_on) :: !searched
      in
        case reached of
            Closed answer => (searched_with (fn () => reached); answer)
          | Open go_on =>
              (searched_with go_on; Tactical.NO_TAC goal ctxt)
      end
  in
    Tactical.FIRST
      (tableau @ [classical] @
       (case deeper of NONE => [] | SOME search => [deepening search]))
      goal
  end

(* The same searches, charged to [allowance]. *)
fun allowed_tableau allowance failed cs depth goal ctxt =
  case tableauLib.CS_BLAST_DEPTH_RESUMABLE allowance cs depth goal ctxt of
      blastSearch.BudgetFinished {result = SOME answer, ...} => answer
    | blastSearch.BudgetFinished {result = NONE, statistics} =>
        (failed statistics;
         raise ERR "allowed_tableau" "no proof at the given depth")
    | blastSearch.BudgetYielded {kind, usage, ...} =>
        raise searchBudget.LimitReached (kind, usage)

(* Two readings the ordinary tableau can miss:
   - Simplification keeps successors for recursive definitions. The tableau
     can match [P (a + n)] against [P (a + 2)], but not against the [P (SUC
     (SUC a))] this leaves.
   - A polymorphic implication cited as a fact is a destruction rule. Its
     first premise may be known only at a type given by another rule, not
     the goal. Working backwards from the conclusion can find that type.
     As in BLAST, use the schematic view as an unsafe introduction.
   Try these at the original depth, sharing the allowance for a witnessed
   proof. Neither a failure nor a changed reading reaches deeper search. *)
fun retry_tableau budget implications (BoundSimplification state) cs depth
      (goal as (asl,w)) ctxt =
  let
    val SuppliedRuleBinding data = #rules state
    fun has test = List.exists (has_application test) (w :: asl)
    fun gather tm =
      (searchBudget.charge budget searchBudget.Normalization;
       if numSyntax.is_suc tm then clasetNorm.successor_offset tm
       else raise Conv.UNCHANGED)
    fun offsets () =
      has numSyntax.is_suc andalso
      has (fn t => numSyntax.is_plus t andalso not (has_offset t)) andalso
      frag_present (#initial state) "SUCCESSOR"
    fun add (view : clasetFacts.view, (current,from)) =
      let
        val (name,index) = transport_name current from
        val _ = searchBudget.charge budget searchBudget.Application
        val intro = {kind=clasetRules.Intro,safe=false,prio=NONE}
      in
        (clasetLib.add_derived_rule intro (name,#theorem view) current, index)
      end
    fun backwards goal ctxt =
      let val (extended,_) = List.foldl add (cs,0) implications
      in allowed_tableau budget ignore extended depth goal ctxt end
    fun sums goal ctxt =
      Tactical.THEN
        (formulas_reduced (has_application numSyntax.is_suc)
           (fn _ => Conv.DEPTH_CONV gather),
         allowed_tableau budget ignore cs depth) goal ctxt
    fun fail () = Tactical.NO_TAC goal ctxt
    fun trial saved tactic = try_proof saved (fn () => tactic goal ctxt) fail
  in
    case #checkpoint state of
        NONE => fail ()
      | SOME saved =>
          if not (#own_budget state) orelse not (null (#controls data)) orelse
             not (null (#counters data)) then fail ()
          else
            case (offsets (), null implications) of
                (false,true) => fail ()
              | (true,true) => trial saved sums
              | (false,false) => trial saved backwards
              | (true,false) => trial saved (Tactical.ORELSE (sums,backwards))
  end

fun auto_engines budget implications state =
  {tableau_tac = fn failed => fn cs => fn depth =>
     Tactical.ORELSE
       (tableauLib.CS_BLAST_DEPTH_NOTING_TAC failed cs depth,
        retry_tableau budget implications state cs depth),
   depth_tac = classicalLib.CS_AUTO_DEPTH_TAC}

fun allowed_engines allowance cut =
  {tableau_tac = fn _ => allowed_tableau allowance
     (fn statistics => if #cut_by_depth statistics then cut () else ()),
   depth_tac = classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED allowance}

type simplification_driver =
  {policy : Traverse.child_first_policy,ss : simpLib.simpset,
   own_budget : bool,
   simplify : tactic,
   commuted_simplify : tactic option,
   safe_simplify : tactic,
   simp_conclusions : term list -> Context.t -> term -> thm option,
   search_simp : search_simplification,
   add_safe_simp : clasetLib.claset -> clasetLib.claset,
   written_out : term -> bool}

fun bound_simplification_driver viewed
      (state as BoundSimplification {own_budget,...}) : simplification_driver =
  {own_budget=own_budget,
   written_out=Option.getOpt (bound_written_out state,K false),
   policy=bound_simplification_policy state,
   ss=bound_simplification_simpset viewed state,
   simplify=asm_full_simp_bound viewed state,
   commuted_simplify=
     if viewed then NONE
     else SOME (instance_simp_bound CommutedInstances viewed state),
   safe_simplify=safe_asm_full_simp_bound viewed state,
   simp_conclusions=safe_simp_conclusions viewed state,
   search_simp=search_simplification_bound viewed state,
   add_safe_simp=add_safe_simp_wrapper_bound viewed state}

(* [primary]'s result, or where [primary] fails, [alternative]'s, whatever
   it leaves.  An alternative that spends the tactic's own budget fails,
   and the primary's failure is raised; a caller's budget spent is the
   caller's to see. *)
fun otherwise_tried budget alternative primary goal ctxt =
  primary goal ctxt
  handle e as HOL_ERR _ =>
    (when_spent true budget (fn () => raise e) (fn () => alternative goal ctxt)
     handle HOL_ERR _ => raise e)

(* If a later step spends the call's own budget, keep the simplification
   and the safe steps already taken. Start no more work on this or the
   remaining siblings. A different limit still escapes, as does one that
   calls for a retry without growing chains. *)
fun keeping_progress own_budget budget script goal ctxt =
  let
    val spent = ref false
    fun attempt tactic current context =
      if !spent then Tactical.ALL_TAC current context
      else when_spent own_budget budget
             (fn () => (spent := true; Tactical.ALL_TAC current context))
             (fn () => Tactical.TRY tactic current context)
  in script attempt goal ctxt end

(* A marked rule can fire with an external hypothesis. While the
   premises of the selected branch are still in scope, discharge that
   hypothesis if the branch proves it. A later DISCH, after a split or
   a change of spelling, can no longer do so. *)
fun branch_support room given cs viewed
      (BoundSimplification {familiar,flags,initial,checkpoint,
                            rules=SuppliedRuleBinding data,...}) =
  let
    (* Cache declarations, not proofs or a previous branch's budget. *)
    fun once () =
      let val store = ref NONE
      in fn make => case !store of
            SOME value => value
          | NONE => let val value = make ()
                    in store := SOME value; value end
      end
    val declarations = once () and extra = once () and plain = once ()
    val projections = once ()
    fun closed rule = HOLset.isEmpty (Thm.hypset rule) andalso
      (Tag.isEmpty (Thm.tag rule) orelse Tag.isDisk (Thm.tag rule))
    fun cut budget reading asl cited theorem =
      let
        val {candidates,applications,normalization} = !room
        (* Preserve a full goal's ordinary search for the continuation,
           even when earlier calls have drawn on a shared reading. *)
        fun left k ceiling n =
          let
            val available = Option.getOpt (searchBudget.remaining budget k,n)
            val spare = case reading of
                NONE => n
              | SOME b =>
                  case searchBudget.remaining b k of NONE => n
                    | SOME r => Int.max (0,r - ceiling)
          in SOME (Int.min (spare,Int.min (n,available))) end
        val trial = searchBudget.child budget
          {candidates=left searchBudget.Candidate
             (valOf (#candidates closing_limits)) candidates,
           applications=left searchBudget.Application
             (valOf (#applications closing_limits)) applications,
           normalization=left searchBudget.Normalization
             (valOf (#normalization closing_limits)) normalization}
        val {candidate,application,normalization=replay} =
          searchBudget.charger trial
        fun reserve n = searchBudget.charge_many trial searchBudget.Candidate n
        fun occurs xs t = List.exists (fn u => (candidate (); aconv t u)) xs
        val scan = specialization_scan candidate reserve
        (* Only implications which keep the arguments intact. Search
           backwards over the predicates; the branch supplies the only
           leaves. A cyclic component need be visited at most once. *)
        fun edge step table =
          let
            val (p,q) = boolSyntax.dest_imp_only (concl step)
            val (a,xs) = strip_comb p and (b,ys) = strip_comb q
          in
            if is_const a andalso is_const b andalso
               null (type_vars_in_term (concl step)) andalso
               List.all is_var xs andalso
               ListPair.allEq (fn (x,y) => aconv x y) (xs,ys)
            then Termtab.map_default (b,[]) (Lib.cons (a,step)) table
            else table
          end handle HOL_ERR _ => table
        fun declared (({kind,...} : clasetRules.rulespec,(_,rule)),table) =
          if (kind = clasetRules.Intro orelse kind = clasetRules.Dest)
             andalso closed rule then
            (ignore (scan [] (concl rule)); replay ();
             edge (Drule.SPEC_ALL rule) table)
          else table
        fun edges () =
          (reserve (clasetLib.rule_count cs);
           List.foldr declared Termtab.empty (clasetLib.rules_of cs))
        (* Check the filters which compiled the supplied rules, before
           removal of decision fragments. In the traversal history each
           installed piece adds one prepared entry. Any more may carry
           unknown bounds, as may a maker retained by clear_rules. *)
        fun independent () =
          let
            val {limited,history,...} = flags viewed
          in
            isSome checkpoint andalso not limited andalso
            null (#controls data) andalso null (#counters data) andalso
            null (#witnessed data) andalso
            List.all (fn th => (candidate (); closed th)) (#originals data)
            andalso familiar andalso
            own_pieces candidate history (#pieces data)
          end
        fun supplied (source,table) =
          let
            val _ = candidate ()
            val rule = #2 (simpLib.source_rewrite source)
            val (p,q) = boolSyntax.dest_imp_only (concl rule)
          in
            if closed rule andalso aconv (boolSyntax.rhs q) boolSyntax.T then
              let
                val _ = scan [] (concl rule)
                val _ = application ()
                val _ = replay ()
                val proved = Drule.EQT_ELIM (Thm.MP rule (Thm.ASSUME p))
              in edge (Thm.DISCH p proved) table end
            else table
          end handle HOL_ERR _ => table
        fun more () =
          if plain independent then List.foldl
            (fn ((_,sources),acc) =>
               (candidate (); List.foldl supplied acc sources))
            Termtab.empty (#rules data)
          else Termtab.empty
        fun prove h =
          let
            val visited = ref Termtab.empty
            val (target,xs) = strip_comb h
            val arity = length xs
            fun reach b =
              let
                val _ = candidate ()
                val _ = reserve arity
                val t = list_mk_comb (b,xs)
                fun follow (a,rule) =
                  let
                    val _ = candidate ()
                    val _ = application ()
                    val _ = scan [] t
                    val _ = replay ()
                    val step = Drule.PART_MATCH rand rule t
                  in Option.map (fn th => (replay (); Thm.MP step th))
                       (reach a) end handle HOL_ERR _ => NONE
                fun via_rules table = Lib.get_first follow
                  (Option.getOpt (Termtab.lookup table b,[]))
              in
                if Termtab.defined (!visited) b then NONE
                else (visited := Termtab.insert_set b (!visited);
                  if occurs asl t then (replay (); SOME (Thm.ASSUME t))
                  else case via_rules (declarations edges) of
                      SOME th => SOME th
                    | NONE => via_rules (extra more))
              end
          in if is_const target then reach target else NONE end
        (* An installed projection proves that a term is one of its
           subterms. These equations shrink and need no user procedure,
           inversion of a conversion, or second simplifier traversal. *)
        fun key t = if is_comb t then (candidate (); key (rator t))
                    else #Name (dest_thy_constid t)
        fun bucket table id = Option.getOpt (Binarymap.peek (table,id),[])
        fun collect (source,table) =
          let
            val _ = candidate ()
            val rule = #2 (simpLib.source_rewrite source)
            val (l,r) = boolSyntax.dest_eq (concl rule)
          in
            if is_var r andalso closed rule then
              let val id = key l
              in Binarymap.insert (table,id,rule :: bucket table id) end
            else table
          end handle HOL_ERR _ => table
        fun index () =
          List.foldl collect (Binarymap.mkDict KernelSig.id_compare)
            (simpLib.rewrite_source_handles initial)
        fun spelling nodes h =
          let
            val table = projections index
            fun contract t =
              let
                val _ = candidate ()
                fun try rule =
                  let
                    val _ = candidate ()
                    val (l,r) = boolSyntax.dest_eq (concl rule)
                    val _ = scan [] l
                    val _ = scan [] t
                    val raw as (_,(tys,_)) =
                      Term.raw_match [] Term.empty_tmset l t ([],[])
                    val _ = if null tys then () else ignore (scan tys l)
                  in
                    if not (free_in r l) then NONE
                    else
                      let
                        val _ = application ()
                        val _ = replay ()
                        val eq = Drule.INST_TY_TERM (Term.norm_subst raw) rule
                      in
                        (* Distinct variables can coincide at this type. *)
                        if aconv (boolSyntax.lhs (concl eq)) t then SOME eq
                        else NONE
                      end
                  end handle HOL_ERR _ => NONE
              in
                case Lib.get_first try (bucket table (key t)) of
                    NONE => raise Conv.UNCHANGED
                  | SOME th => th
              end handle HOL_ERR _ => raise Conv.UNCHANGED
            (* Allow for lifting the equations at every parent. *)
            val _ = searchBudget.charge_many trial searchBudget.Normalization
                      nodes
            val eq = Conv.DEPTH_CONV contract h
          in Option.map (fn th => (replay (); Thm.EQ_MP (Thm.SYM eq) th))
               (prove (boolSyntax.rhs (concl eq))) end
          handle Conv.UNCHANGED => NONE
        (* On a refusal retain cuts already made, with no change to
           the hypotheses we could not discharge. *)
        val result = ref theorem
        fun discharge (h,()) =
          let
            val _ = candidate ()
            fun proof () =
              let val nodes = scan [] h
              in case prove h of
                    SOME p => SOME p
                  | NONE =>
                      if plain independent then spelling nodes h else NONE
              end
          in
            if occurs given h orelse occurs asl h orelse not (occurs cited h)
            then ()
            else Option.app
              (fn th => (replay (); result := Drule.PROVE_HYP th (!result)))
              (proof ())
          end handle HOL_ERR _ => ()
        val _ = searchBudget.on_refusal trial (K ())
          (fn () => HOLset.foldl discharge () (Thm.hypset theorem))
        val used = searchBudget.usage trial
      in
        room := {candidates=candidates - #candidates used,
                 applications=applications - #applications used,
                 normalization=normalization - #normalization used};
        !result
      end
    (* A callback may reserve part of the reading for what it does
       after AUTO. Do not spend any of its slice on additional cuts. *)
    fun reserved () = List.exists (fn {reserved,...} => reserved ())
      (!(callback_bindings ()))
    fun support budget search goal ctxt =
      let
        val result as (gs,validate) = search goal ctxt
        val cited = Context.Data.get clasetLib.assumed_hypotheses ctxt
      in
        if null cited orelse null (fst goal) orelse not (null gs) orelse
           #candidates (!room) = 0 orelse reserved () then result
        else ([], K (cut budget (clasetLib.reading_budget ctxt)
                       (fst goal) cited (validate [])))
      end
  in support end

(* [closing] is NONE where the goals auto leaves are an answer. Otherwise
   charge the steps that split goals too, as the goals can be more than
   any budget admits. A retry uses the allowance at a tableau depth cut. *)
type closing_retry =
  {paths : goal -> searchBudget.budget option,
   cut : searchBudget.budget -> unit,
   save : goal -> goal list * validation -> unit}

fun auto_driver (early,keep) make_support budget implications state viewed
      {deeper, searched, failures}
      {blast, depth}
      (closing : {rest : tactic, retry : closing_retry option} option)
      ({policy,ss,simplify,commuted_simplify,search_simp,add_safe_simp,
        written_out,...} : simplification_driver) cs =
  let
    val support = make_support ()
    val search_cs = #add search_simp cs
    val final_cs = add_safe_simp cs
    val initial_safe =
      NTactical.DETERM (classicalLib.CS_SAFE_TAC_BEFORE_SEARCH NONE cs)
    fun search_with engines deeper =
      staged_auto_search engines
        {deeper = deeper, searched = searched,
         new_steps = unless_repeated cs failures search_simp}
        {blast = blast, depth = depth} cs search_cs
    val search =
      case closing of
          NONE => support budget
                    (search_with (auto_engines budget implications state)
                       (SOME deeper))
        | SOME {retry, ...} =>
            fn goal => fn ctxt =>
              let val limit = closing_allowance ctxt
                  fun cut () = Option.app (fn r => #cut r limit) retry
                  val engines = allowed_engines limit cut
              in
                searchBudget.on_refusal limit (fn _ => raise ClosingSpent)
                  (fn () =>
                     support limit (search_with engines NONE) goal ctxt)
              end
    val final_safe =
      NTactical.DETERM (classicalLib.CS_SAFE_TAC_BEFORE_READING final_cs)
    val inventory = extensional_inventory ss
    val BoundSimplification {root,...} = state
    val extensional = Tactical.TRY
      (extensional_normalize_with (#charge policy) inventory written_out)
    fun normalize (g as (_,w)) =
      case (closing,!root) of
          (NONE,SOME {paid,input=(_,target),...}) =>
            if not (!paid) andalso Portable.pointer_eq (w,target) andalso
               not (boolSyntax.is_eq w) then
              (#charge policy (); paid := true; Tactical.ALL_TAC g)
            else extensional g
        | _ => extensional g

    (* Isabelle repeatedly selects the first goal on which search succeeds.
       Both search legs solve their selected goal, and the repetition only
       revisits a residue when solving another goal instantiates shared
       schematic variables.  HOL4 kernel subgoals cannot share
       metavariables, so one TRY per subgoal (from THEN) is equivalent. *)
    fun complete simplification =
      keeping_progress true budget (fn attempt =>
        Tactical.EVERY
          [normalize, simplification,
           Tactical.THEN_LT (attempt initial_safe,early make_support),
           attempt (keep search), attempt final_safe])
    fun close_with rest (retry : closing_retry option) simplification
          goal ctxt =
      let
        fun rest_of_changed current =
          if boolSyntax.goal_eq current goal then Tactical.NO_TAC current
          else rest current
        val close = classicalLib.CS_SAFE_CLOSE_TAC (#charge policy)
        fun attempt gs limit =
          let
            val path = intro_paths limit cs (#1 goal) ctxt
            fun solve [] ths = SOME (List.rev ths)
              | solve (g::goals) ths = case path g of
                    SOME th => solve goals (th::ths)
                  | NONE => NONE
          in solve gs [] end
        (* A change to just one sibling can alter both the vocabulary
           for rule transport and the remaining uses of a rewrite. Try
           the whole list once, at the first depth cut. If it does not
           close, the normal traversal continues from the same goal. *)
        fun all paths gs env =
          let
            exception ClosedList of thm list
            val tried = ref false
            fun after g c =
              let
                fun run limit = searchBudget.on_refusal limit (K NONE)
                                  (fn () => attempt gs limit)
              in
                case if !tried then NONE else paths goal of
                    NONE => ()
                  | SOME limit =>
                      (tried := true;
                       case run limit of
                           NONE => ()
                         | SOME ths => raise ClosedList ths);
                close final_cs rest_of_changed g c
              end
            val one = close cs (Tactical.ORELSE (search,after))
          in
            Tactical.ALLGOALS one gs env
            handle ClosedList ths => ([], K ths)
          end
      in
        case retry of
            NONE =>
              Tactical.EVERY
                [normalize, simplification,
                 close cs
                   (Tactical.ORELSE (search, close final_cs rest_of_changed))]
                goal ctxt
          | SOME {paths,save,...} =>
              let val answer = Tactical.THEN
                    (normalize,Tactical.THEN_LT (simplification,all paths))
                    goal ctxt
              in save goal answer; answer end
      end
    val BoundSimplification {rules=SuppliedRuleBinding {pending,...},...} =
      state
    fun script primary simplification =
      case closing of
          NONE => (if primary then requiring_change viewed pending
                   else Tactical.CHANGED_TAC) (complete simplification)
        | SOME {rest,retry} => Tactical.CHANGED_TAC
            (close_with rest retry simplification)
    val plain =
      script true
        (with_extensionality_with (#charge policy) (#heads inventory)
           simplify)
  in
    (* A commuting instance read off the goal is taken where the method
       makes no progress on the goal without it.  The search offers the
       commuted goal where its steps run out (see [simp_wrapper]), but
       auto's search is bounded, and taking the instance as the method's
       first step leaves it the whole bound.  Only the first view takes
       it: the second goes on from what the first left. *)
    case commuted_simplify of
        NONE => plain
      | SOME commuted =>
          otherwise_tried budget
            (script false
               (extensionality_with (#charge policy) (#heads inventory)
                  {first = commuted, after_pointwise = commuted,
                   simplify = simplify}))
            plain
  end

fun callback_bound_rules _ ambient rules [] goal ctxt = (ambient,rules)
  | callback_bound_rules facts ambient (SuppliedRuleBinding supplied)
      controls goal ctxt =
      let
        val resolved = ref []
        val _ = markerLib.LLABEL_RES_THEN
          (fn arguments => (resolved := arguments; Tactical.ALL_TAC))
          controls goal ctxt
        val (ambient,SuppliedRuleBinding additional) =
          prepare_invocation_rules ambient facts (!resolved)
        val rules = SuppliedRuleBinding
          {bundle=simpLib.combine_rewrite_bundles
             [#bundle additional,#bundle supplied],
           pieces= #pieces additional @ #pieces supplied,
           rules= #rules additional @ #rules supplied,
           controls= #controls additional @ #controls supplied,
           originals= #originals additional @ #originals supplied,
           counters= #counters additional @ #counters supplied,
           positions=HOLset.union
             (#positions additional,#positions supplied),
           witnessed= #witnessed additional @ #witnessed supplied,
           pending=ref Disabled}
      in (ambient,rules) end

(* An introduction or elimination used as a logical shortcut must be
   present as a declaration, not just derivable or similarly named. *)
fun has_logical_rule candidate cs accepts theorem =
  let
    val rule = concl theorem
    fun matches ({spec,thm,...} : clasetLib.aesop_rule) =
      (candidate (); accepts spec andalso
       HOLset.isEmpty (Thm.hypset thm) andalso aconv (concl thm) rule)
  in candidate (); List.exists matches
       (clasetLib.rules_for_derived_concl cs rule) end

fun private_trial cs ss ctxt =
  not (clasetLib.has_wrappers cs) andalso
  not (isSome (clasetLib.reading_budget ctxt)) andalso
  null (!(callback_bindings ())) andalso not (#limited (traversal_flags ss))

(* Compare functions one argument at a time. The ordinary extensional
   pass can take a goal past the arity of a cited conditional equation.
   At that arity, another fact can prove its premise pointwise, without
   rewriting either side of the equation we are trying to use. *)
fun pointwise_premise budget cs ss pieces facts w =
  let
    val {candidate,application,normalization} = searchBudget.charger budget
    fun infer f arg = (application (); normalization (); f arg)
    fun extend x th = infer Drule.EXT (infer (GEN x) th)
    fun miss () = raise ERR "pointwise_premise" "no pointwise proof"
    fun require b = if b then () else miss ()
    val scan = scan_rigid candidate
    val inspect = specialization_scan candidate
      (searchBudget.charge_many budget searchBudget.Candidate) []
    val _ = scan w
    val _ = require (own_pieces candidate (#history (traversal_flags ss))
                       pieces)
    val (left,right) = boolSyntax.dest_eq w
    val x = genvar (#1 (dom_rng (type_of left)))
    val target = boolSyntax.mk_eq (mk_comb (left,x),mk_comb (right,x))
    fun extensional {kind,safe,prio} =
      kind = clasetRules.Intro andalso not safe
    val _ = require (has_logical_rule candidate cs extensional
                       boolTheory.EQ_EXT)
    (* Read the application law from the current simpset, not the name
       of the fragment that ordinarily installs it. *)
    fun law source =
      let
        val _ = candidate ()
        val th = #2 (simpLib.source_rewrite source)
        val (l,r) = boolSyntax.dest_eq (concl th)
        val (f,g) = combinSyntax.dest_o (rator l)
        val v = rand l
        val _ = scan (concl th)
      in
        HOLset.isEmpty (Thm.hypset th) andalso
        (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th)) andalso
        List.all is_var [f,g,v] andalso
        not (aconv f g orelse aconv f v orelse aconv g v) andalso
        aconv r (mk_comb (f,mk_comb (g,v)))
      end handle HOL_ERR _ => false
    val apply = Susp.delay (fn () =>
      case List.find law (simpLib.rewrite_source_handles ss) of
          SOME h => Conv.REWR_CONV (#2 (simpLib.source_rewrite h))
        | NONE => miss ())
    fun citation fact =
      let
        val _ = candidate ()
        val th = #theorem (clasetFacts.literal_view fact)
        val _ = require (HOLset.isEmpty (Thm.hypset th) andalso
                         not (clasetFacts.has_schematic_terms fact) andalso
                         null (clasetFacts.fixed_terms fact))
        val _ = inspect (concl th)
      in th end
    fun specialize th =
      if not (boolSyntax.is_forall (concl th)) then th
      else
        let
          val _ = candidate ()
          val v = genvar (type_of (bvar (rand (concl th))))
        in specialize (infer (SPEC v) th) end
    fun by_fact eq fact =
      let
        val body = specialize (citation fact)
        val _ = require (boolSyntax.is_eq (concl body))
        val _ = (scan (concl body); scan eq)
        val result = infer (fn t => Drule.PART_MATCH I body t) eq
      in if aconv (concl result) eq then SOME result else NONE end
      handle HOL_ERR _ => NONE
    fun point l r =
      let
        val _ = require (combinSyntax.is_o l andalso combinSyntax.is_o r)
        val z = genvar (#1 (dom_rng (type_of l)))
        fun read t = infer (Susp.force apply) (mk_comb (t,z))
        val a = read l and b = read r
        val u = boolSyntax.rhs (concl a) and v = boolSyntax.rhs (concl b)
        fun fact pair = Lib.get_first (by_fact (boolSyntax.mk_eq pair)) facts
        val mid =
          case fact (u,v) of
              SOME th => th
            | NONE =>
                case fact (v,u) of
                    SOME th => infer SYM th
                  | NONE => miss ()
      in extend z (infer (TRANS a) (infer (TRANS mid) (infer SYM b))) end
    fun prove h =
      let
        val _ = candidate ()
      in
        if boolSyntax.is_forall h then
          let val _ = normalization ()
              val (v,p) = boolSyntax.dest_forall h
          in infer (GEN v) (prove p) end
        else if boolSyntax.is_imp_only h then
          let val (a,b) = boolSyntax.dest_imp h
          in scan a; infer (DISCH a) (prove b) end
        else (scan h; Lib.uncurry point (boolSyntax.dest_eq h))
      end
    fun use fact =
      let
        val instance = infer (SPEC x) (citation fact)
        val _ = require (boolSyntax.is_imp_only (concl instance))
        val (premise,conclusion) = boolSyntax.dest_imp (concl instance)
        val _ = (scan conclusion; require (aconv conclusion target))
        val proof = prove premise
        val result = extend x (infer (MP instance) proof)
      in if aconv (concl result) w then SOME result else NONE end
      handle HOL_ERR _ => NONE
  in
    case Lib.get_first use facts of
        SOME proof => ([],K proof)
      | NONE => miss ()
  end

(* A private reading must see the actual witnessed fragment and only
   the call's prepared pieces. Check even bare constants: substitution
   can put one at the head of an application with a congruence. *)
fun witnessed_descent candidate ss pieces =
  let
    val {excluded,history,...} = traversal_flags ss
    fun allowed name = (candidate (); name <> witnessed_fragment)
    val _ = if List.all allowed excluded andalso
               own_pieces candidate history pieces then ()
            else raise no_witnessed_rule
    val admitted = admitted_head candidate ss (K false)
    fun check t =
      if is_comb t then (check (rator t); check (rand t))
      else if admitted t then () else raise no_witnessed_rule
    fun inspect t = (scan_rigid candidate t; check t)
  in (admitted,inspect) end

(* A universal assumption can name a witness at the parameter of a
   universal goal. Keep the instances local: the original predicate may
   be lost as soon as a counted rewrite acts on its argument. *)
fun at_parameter budget depth cs ss (SuppliedRuleBinding data) (asl,w) =
  let
    val {candidate,application,normalization} = searchBudget.charger budget
    fun require b = if b then () else raise no_witnessed_rule
    val _ = case #cond_depth (simpLib.traverseconfig_for_ss ss) of
        SOME n => require (n > 0)
      | NONE => ()
    val _ = require (has_logical_rule candidate cs
      (fn {kind,safe,...} => kind = clasetRules.Elim andalso not safe)
      clasetSeedTheory.FORALL_ELIM_THM)
    val inspect = specialization_scan candidate
      (searchBudget.charge_many budget searchBudget.Candidate) []
    val (admitted,descend) = witnessed_descent candidate ss (#pieces data)
    val _ = require (admitted w)
    val _ = inspect w
    val (v,p) = boolSyntax.dest_forall w
    val x = genvar (type_of v)
    (* A goal may contain a name generated in another session. GEN
       must abstract just the occurrences we are about to introduce. *)
    val _ = require (not (Term.free_in x w))
    val body = subst [v |-> x] p
    val _ = descend body
    fun serves (rule : witnessed_rule) =
      (candidate (); not (#fact rule) andalso
       direct_condition (#conditions rule))
    val equations = List.filter serves (#witnessed data)
    fun read (rule : witnessed_rule) =
      List.app (scan_rigid candidate) (concl (#theorem rule) ::
                                      #conditions rule)
    val _ = require (not (null equations))
    val _ = List.app read equations
    fun premise t =
      let
        val _ = inspect t
        val _ = require (not (Term.free_in x t))
      in
        if not (boolSyntax.is_forall t) then SOME (ASSUME t)
        else if type_of (bvar (rand t)) = type_of x then
          (application (); normalization (); SOME (SPEC x (ASSUME t)))
        else NONE
      end
    val given = List.mapPartial premise asl
    val eq = rewrite_at_names candidate normalization equations given body
             handle Conv.UNCHANGED => raise no_witnessed_rule
    val target = boolSyntax.rhs (concl eq)
    val _ = require (not (aconv body target))
    fun matches th = (candidate (); aconv (concl th) target)
    val proof = case List.find matches given of
        SOME th => (normalization (); EQ_MP (SYM eq) th)
      | NONE => raise no_witnessed_rule
    (* Each universal premise used costs one elimination on this path. *)
    val used = List.filter boolSyntax.is_forall (hyp proof)
    val _ = require (not (null used) andalso length used <= depth andalso
                     supported candidate [] asl proof)
    val _ = normalization ()
    val result = GEN x proof
  in ([],K result) end

fun with_pointwise_premise fresh depth cs facts
      (BoundSimplification {rules=rules as SuppliedRuleBinding data,initial,
        own_budget,budget,checkpoint,familiar,...}) (goal as (asl,w))
      ordinary ctxt =
  let
    fun next () = ordinary ctxt
    fun attempt saved trial =
      if !fresh andalso depth > 0 andalso own_budget andalso familiar
         andalso null (#controls data) andalso private_trial cs initial ctxt
      then
        (fresh := false;
         try_proof saved
           (searchBudget.with_at_most budget searchBudget.Application
              witnessed_share trial) next)
      else next ()
  in
    case checkpoint of
        SOME saved =>
          if (case facts of _::_::_ => true | _ => false) andalso
             null (#witnessed data) andalso null (#counters data) andalso
             function_equation w then
            attempt saved (fn () => pointwise_premise budget cs initial
              (#pieces data) facts w)
          else if not (null (#witnessed data)) andalso
                  not (null (#counters data)) andalso not (null asl) andalso
                  boolSyntax.is_forall w andalso not (in_simplification ())
          then attempt saved (fn () =>
                 at_parameter budget depth cs initial rules goal)
          else next ()
      | _ => next ()
  end

(* The views of auto in one reading of the invocation's facts. *)
fun auto_bound (early,mark,last) fresh room extend bounds budget
      (deeper,finish) {closing,facts,views=_} state cs (goal as (given,_)) =
  let
    fun polymorphic fact =
      if clasetFacts.has_schematic_types fact then
        clasetFacts.implication_rule_view fact
      else NONE
    val implications =
      if Option.isSome closing then [] else List.mapPartial polymorphic facts
    (* Both views search with the claset [cs] and leave many of the same
       goals. *)
    val searches =
      {deeper = deeper,
       searched = ref ([] : (Abbrev.goal * (unit -> deeper_search)) list),
       failures = ref []}
    (* A witnessed equation can prove one branch as a rule but not as
       an inserted premise. Keep the last proof made by ALLGOALS, after
       branch_support, not a search or validation to repeat. *)
    val BoundSimplification {own_budget,familiar,initial,checkpoint,
          rules=SuppliedRuleBinding data,...} = state
    fun independent () = own_budget andalso familiar andalso isSome checkpoint
      andalso null (#controls data) andalso null (#counters data)
    fun keep search g ctxt =
      let val result as (left,validate) = search g ctxt
      in
        if null left andalso not (null facts) andalso
           not (null (#witnessed data)) andalso independent () andalso
           not (in_simplification ()) andalso private_trial cs initial ctxt
        then ([],fn ts => let val th = validate ts
                          in last := SOME (th,facts); th end)
        else result
      end
    (* Only after the premise reading has finished. The two readings
       need not have the same assumptions, even for the same conclusion.
       Do not import an external hypothesis into either sequent. *)
    fun complete (result as (gs,validate)) =
      case (!last,gs,checkpoint) of
          (SOME (th,originals),[(asl,w)],SOME saved) =>
            let
              val {candidate,application,...} = searchBudget.charger budget
              (* Insertion validation runs outside this check. It can
                 introduce the support even of an unused implication. *)
              fun closed fact = (candidate (); null (clasetFacts.support fact))
              val local_proof = local_support candidate
              fun trial () =
                if (candidate (); aconv (concl th) w) andalso
                   List.all closed originals andalso local_proof asl th then
                  let val _ = application ()
                      val proof = validate [th]
                  in if local_proof given proof then ([],K proof)
                     else result end
                else result
            in
              if independent () then
                try_proof saved trial (K result)
              else result
            end
        | _ => result
    fun driver viewed closing =
      auto_driver (early,keep)
        (fn () => branch_support room given cs viewed state)
        budget implications state viewed searches bounds closing
        (bound_simplification_driver viewed state) cs
  in
    case closing of
        SOME (register,whole) => (fn ctxt =>
          let
            val remaining = ref NONE
            fun cut limit = remaining := SOME limit
            fun paths g = if whole g then !remaining else NONE
            fun save current answer =
              case !remaining of
                  NONE => ()
                | SOME limit =>
                    register current limit
                      (finish_tableau limit (finish limit) (#blast bounds)
                         cs (#1 current) ctxt answer)
            val retry = if extend then SOME {cut=cut,save=save,paths=paths}
                        else NONE
          in
            complete (closing_view_tactic state
              (fn viewed => fn rest => driver viewed
                 (SOME {rest=rest,retry=retry})) goal ctxt)
          end)
      | NONE =>
          with_pointwise_premise fresh (#depth bounds) cs facts state goal
            (deferred_views mark state (fn viewed => driver viewed NONE) goal)
  end

(* Even closing a child can break THENL or commit an ORELSE in a
   callback. Check the dynamic scope at application, not the identity
   of the simpset: empty and nested bindings count too. *)
fun auto_body_with early close_only bounds budget =
  let
    val room = ref {candidates=witnessed_share, applications=witnessed_share,
                    normalization=witnessed_share}
    val extend = close_only orelse null (!(callback_bindings ()))
    val (start,mark) = early room
    (* A proof cannot outlive the work refunded by a growth retry. *)
    val last = ref NONE
    fun save () =
      let val saved = !last and undo = mark ()
      in fn () => (last := saved; undo ()) end
  in auto_bound (start,save,last) (ref true) room extend bounds budget
       (deeper_searches budget)
  end

fun untouched gs _ = (gs,I)

val auto_body = auto_body_with (K (K untouched,K ignore))

(* [body] runs one reading. A callback shares its caller's budget, so
   even an open answer may need what is left for its continuation. *)
fun CS_of_budget_then finish allocate safe_only body cs ss guard goal ctxt =
  let
    val consumer = if safe_only then clasetLib.SafeFacts
      else clasetLib.SearchFacts
    fun run budget =
      let val body = body budget
      in fn reading => fn state => fn current => fn _ =>
           body reading state current
      end
  in
    case callback_binding_for ss of
        NONE =>
          let
            val budget = allocate ()
            fun invoke () =
              let
                val body = run budget
                fun ordinary observe = process_clasimp_bound_fact_views
                  (K false) true consumer true budget
                  (false, budgeted_decisions ctxt budget)
                  (fn reading => fn state =>
                     (observe state; body reading state))
                  cs ss [] goal ctxt
              in finish budget (cs,ss) [] goal ctxt ordinary end
          in guard budget invoke end
      | SOME {ambient,rules,environment,base_cs,controls,active,...} =>
          let
            val budget = case !active of SOME (b,_) => b | NONE => allocate ()
            fun prepare () = case !active of SOME (_,state) => state
              | NONE =>
                  let
                    val (ambient,rules) = callback_bound_rules
                      (fact_theorems environment) ambient rules controls
                      goal ctxt
                    val state = prepare_bound_rules true
                      (traceUtil.level_of tracer ctxt)
                      (false, budgeted_decisions ctxt budget)
                      budget ambient rules
                  in active := SOME (budget,state); state end
          in guard budget (fn () =>
               bound_fact_views (K false) (K false) true consumer true budget
                 (run budget) base_cs (prepare ()) cs environment goal ctxt)
          end
  end

fun keep_answer _ _ _ _ _ ordinary = ordinary ignore

fun CS_of_budget allocate = CS_of_budget_then keep_answer allocate

fun CS_of_readings name allocate safe_only body cs ss =
  failing_when_spent name (CS_of_budget allocate safe_only body cs ss)

(* [body] on the simplifier without its views, then with them. *)
fun viewed_reading body budget _ state cs =
  deferred_view_tactic state (fn viewed =>
    body budget (bound_simplification_driver viewed state) cs)

fun CS_of_with name allocate safe_only body =
  CS_of_readings name allocate safe_only (viewed_reading body)

fun CS_of name safe_only body =
  CS_of_with name normalization_budget safe_only (fn _ => body)

type force_slice =
  {candidates : int, applications : int, normalization : int}

type force_schedule =
  {best : force_slice, tableau : force_slice, depth : force_slice,
   blast_depth : int, classical_depth : int}

(* The turns are counted in work, so that a call does the same on every
   machine.  The tableau has more of it in a turn, as its steps are cheap.
   Fitted to the calls of the parity corpus (2026-12-25), a candidate takes
   0.02 to 0.07 microseconds, a normalization 1 to 2, and an application of
   a classical engine, with the simplification that follows it, up to
   140. *)
val force_schedule : force_schedule ref =
  ref
    {best =
       {candidates = 5000, applications = 500,
        normalization = 500},
     tableau =
       {candidates = 100000, applications = 500,
        normalization = 5000},
     depth =
       {candidates = 5000, applications = 500,
        normalization = 500},
     blast_depth = 8, classical_depth = 4}

fun force_budget () = searchBudget.create force_limits

fun slice_limits
      ({candidates, applications, normalization} : force_slice) =
  {candidates = SOME candidates, applications = SOME applications,
   normalization = SOME normalization}

fun grow_slice
      ({candidates, applications, normalization} : force_slice) =
  {candidates = candidates * 2,
   applications = applications * 2,
   normalization = normalization * 2}

fun valid_slice
      ({candidates, applications, normalization} : force_slice) =
  candidates > 0 andalso applications > 0 andalso normalization > 0

(* The classical depth search's turn when a call's budget is spent. *)
val last_depth_turn : force_slice =
  {candidates = 5000, applications = 50, normalization = 10000}

(* The classical engines and the simplification share [budget], the call's.
   If the call allocates it ([own_budget]), they do so as if there were no
   tableau: its turns come between theirs, and what it spends is its own.
   So it neither takes a proof from them nor loses one to them.  When the
   budget is spent, the classical engines end after a last turn of the
   depth search, and the tableau goes on alone.  A caller's budget is to
   bound all the work of the call, so the tableau then shares it, and there
   is no last turn.
     [vain] holds the goals on which the tableau has failed in this call,
   with the claset [cs], and [tableau_budget] is what the tableau has. *)
fun force_search schedule {own_budget} {vain, tableau_budget} budget cs
      search_cs finish goal ctxt =
  let
    val {best, tableau, depth, blast_depth, classical_depth} =
      schedule
    val level = traceUtil.level_of tracer ctxt
    val best_budget = searchBudget.child budget (slice_limits best)
    (* Atomic simplification retains its invocation policy and budget;
       yielding engines alone receive the resumable slice budgets. *)
    val best_session =
      classicalLib.CS_FIRST_BEST_SESSION best_budget
        search_cs goal ctxt
    val best_slice = ref best
    val (tableau_goals, tableau_validation) = PAIRS_REDUCED_TAC goal ctxt
    val give_back =
      if own_budget then searchBudget.checkpoint tableau_budget else ignore
    (* the limit of the call that the classical engines ran into *)
    val spent = ref (NONE : exn option)
    val tableau_goal = hd tableau_goals
    fun tableau_failed () =
      (vain := tableau_goal :: !vain; forceScheduler.Exhausted)
    val tableau_slice = ref tableau
    val tableau_current =
      ref
        (NONE :
          (searchBudget.budget *
           (unit ->
             (goal list * validation) blastSearch.budget_outcome))
          option)
    val depth_stages = ref (search_stages classical_depth)
    val depth_slice = ref depth
    val depth_current =
      ref (NONE :
        (searchBudget.budget * classicalLib.depth_session) option)

    (* A resumable engine also reports a wrapper's limit as a yield.
       Refill only a refusal of the slice itself. On a tie with its
       parent, let the exhausted parent issue its own refusal. *)
    fun in_slice parent turn run =
      searchBudget.with_refusals turn (fn owns =>
        let
          fun yielded (kind, used) =
            let val e = searchBudget.LimitReached (kind, used) in
              if not (owns e) then raise e
              else if searchBudget.available parent kind then ()
              else searchBudget.charge parent kind
            end
        in run yielded end)

    (* Extend a yielded turn by its slice, and double the slice. *)
    fun refill turn (slice : force_slice ref) =
      (searchBudget.extend turn searchBudget.Candidate
         (#candidates (!slice));
       searchBudget.extend turn searchBudget.Application
         (#applications (!slice));
       searchBudget.extend turn searchBudget.Normalization
         (#normalization (!slice));
       slice := grow_slice (!slice))

    fun best_turn () =
      in_slice budget best_budget (fn yielded =>
        case classicalLib.RESUME_FIRST_BEST_SESSION best_session of
            classicalLib.BudgetProved {result, ...} =>
              forceScheduler.Proved result
          | classicalLib.BudgetExhausted => forceScheduler.Exhausted
          | classicalLib.BudgetYielded {kind, usage, ...} =>
              (yielded (kind, usage);
               traceUtil.trace level 1
                 (fn () =>
                   "FORCE first-best resumes after a " ^
                   (case kind of
                        searchBudget.Candidate => "candidate"
                      | searchBudget.Application => "application"
                      | searchBudget.Normalization => "normalization") ^
                   " turn");
               refill best_budget best_slice;
               forceScheduler.Yielded)
          | classicalLib.BudgetLimitReached {kind, usage} =>
              raise searchBudget.LimitReached (kind, usage))

    fun tableau_turn () =
      if blast_depth = 0 orelse
         List.exists (boolSyntax.goal_eq tableau_goal) (!vain)
      then forceScheduler.Exhausted
      else
        let
          val (turn, resume) =
            case !tableau_current of
                SOME current => current
              | NONE =>
                  let
                    val turn =
                      searchBudget.child tableau_budget
                        (slice_limits (!tableau_slice))
                    val current =
                      (turn,
                       fn () =>
                         tableauLib.CS_BLAST_DEPTH_RESUMABLE turn
                           cs blast_depth tableau_goal ctxt)
                  in
                    tableau_current := SOME current;
                    current
                  end
          fun play yielded =
            case resume () of
              blastSearch.BudgetFinished
                {result = SOME (goals, validation), ...} =>
                forceScheduler.Proved
                  (goals,
                   tableau_validation o Portable.single o validation)
            | blastSearch.BudgetFinished {result = NONE, ...} =>
                tableau_failed ()
            | blastSearch.BudgetYielded {kind, usage, resume, ...} =>
                (yielded (kind, usage);
                 traceUtil.trace level 1
                   (fn () =>
                     "FORCE tableau depth " ^ Int.toString blast_depth ^
                     " resumes after a bounded turn");
                 refill turn tableau_slice;
                 tableau_current := SOME (turn, resume);
                 forceScheduler.Yielded)
          fun run () = in_slice tableau_budget turn play
        in
          if own_budget then
            searchBudget.on_refusal tableau_budget (fn _ => tableau_failed ())
              run
          else run ()
        end

    fun depth_turn () =
      case !depth_stages of
          [] => forceScheduler.Exhausted
        | bound :: rest =>
            let
              val (turn, session) =
                case !depth_current of
                    SOME current => current
                  | NONE =>
                      let
                        val turn =
                          searchBudget.child budget
                            (slice_limits (!depth_slice))
                        val session =
                          classicalLib.CS_DEPTH_SESSION turn
                            {dup = false} bound search_cs goal ctxt
                        val current = (turn, session)
                      in
                        depth_current := SOME current;
                        current
                      end
            in
              in_slice budget turn (fn yielded =>
                case classicalLib.RESUME_DEPTH_SESSION session of
                  classicalLib.DepthProved {result, ...} =>
                    forceScheduler.Proved result
                | classicalLib.DepthExhausted =>
                    (depth_stages := rest;
                     depth_current := NONE;
                     depth_slice := depth;
                     if null rest then forceScheduler.Exhausted
                     else forceScheduler.Yielded)
                | classicalLib.DepthYielded {kind, usage, ...} =>
                    (yielded (kind, usage);
                     traceUtil.trace level 1
                       (fn () =>
                         "FORCE classical depth " ^
                         Int.toString bound ^
                         " resumes after a bounded turn");
                     refill turn depth_slice;
                     forceScheduler.Yielded))
            end

    (* First-best may spend the call's budget in its first turn, on
       applications whose simplification is dear, where the depth search
       finds a proof a few applications deep.  So when the budget is spent
       the depth search has a short turn more.  Calls that are proved
       before that do not pay for it. *)
    fun last_turn () =
      let
        val {candidates, applications, normalization} = last_depth_turn
        val _ = searchBudget.extend budget searchBudget.Candidate candidates
        val _ =
          searchBudget.extend budget searchBudget.Application applications
        val _ =
          searchBudget.extend budget searchBudget.Normalization
            normalization
        val turn = searchBudget.child budget (slice_limits last_depth_turn)
        fun stages _ [] = forceScheduler.Exhausted
          | stages yielded (bound :: rest) =
              case classicalLib.RESUME_DEPTH_SESSION
                     (classicalLib.CS_DEPTH_SESSION turn {dup = false} bound
                        search_cs goal ctxt) of
                  classicalLib.DepthProved {result, ...} =>
                    forceScheduler.Proved result
                | classicalLib.DepthExhausted => stages yielded rest
                | classicalLib.DepthYielded {kind, usage, ...} =>
                    (yielded (kind, usage); forceScheduler.Exhausted)
      in
        searchBudget.on_refusal budget (K forceScheduler.Exhausted)
          (fn () => in_slice budget turn
            (fn yielded => stages yielded (search_stages classical_depth)))
      end

    fun within_budget turn () =
      if Option.isSome (!spent) then forceScheduler.Exhausted
      else
        searchBudget.on_cutoff budget
          (fn limit => (spent := SOME limit;
                        if own_budget then last_turn ()
                        else forceScheduler.Exhausted)) turn
  in
    case forceScheduler.run
           [within_budget best_turn, tableau_turn,
            within_budget depth_turn] of
        SOME result => (give_back (); result)
      | NONE =>
          case !spent of
              SOME e => raise e
            | NONE =>
                (finish give_back;
                 raise ERR "force_search" "all FORCE search engines exhausted")
  end

(* Simplifying a large context or splitting disjunctions can exhaust
   the search before it uses a common premise. Try to prove that premise
   directly. Even when the witness depends on a case, the two arms can
   prove the same existential without splitting any other assumption. *)
fun force_cases budget left root cs facts (asl,w) =
  let
    val late = isSome root
    val limit = searchBudget.child budget (!left)
    val undo = searchBudget.checkpoint limit
    exception Miss
    exception Spent
    fun require b = if b then () else raise Miss
    (* An unbounded ancestor may have less than a share of counter
       space left. Reserve one unit without recording a refusal. *)
    fun charge kind =
      if searchBudget.reserve limit kind 1 = 1 then () else raise Spent
    fun candidate () = charge searchBudget.Candidate
    fun infer f x = (charge searchBudget.Application;
                     charge searchBudget.Normalization; f x)
    fun inspect () = (candidate ();
                      if late then charge searchBudget.Normalization else ())
    val scan = scan_rigid inspect
    fun clean th = Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th)
    (* Only the live declarations. Do not force a derived index with
       pending updates for an unbounded history of deleted rules. *)
    val rules = Susp.delay (fn () =>
      let fun pay 0 = () | pay n = (candidate (); pay (n-1))
      in pay (clasetLib.rule_count cs); clasetLib.rules_of cs end)
    fun declared kind safe statement =
      let
        fun same (spec : clasetLib.rulespec,(_,th)) =
          (candidate ();
           if #kind spec = kind andalso #safe spec = safe andalso
              HOLset.isEmpty (Thm.hypset th) andalso clean th andalso
              aconv (concl th) statement then SOME th else NONE)
      in Lib.get_first same (Susp.force rules) end
    fun enabled kind safe rule =
      if late then isSome (declared kind safe (concl rule))
      else has_logical_rule candidate cs
             (fn spec => #kind spec = kind andalso #safe spec = safe) rule
    val intro = enabled clasetRules.Intro
    val elim = enabled clasetRules.Elim true
    fun disj t = (candidate (); boolSyntax.is_disj t)
    fun prepare t =
      let val th = infer ASSUME t
      in
        if boolSyntax.is_conj t then
          (require (elim clasetSeedTheory.CONJ_ELIM_THM);
           List.app (fn _ => charge searchBudget.Application)
             (boolSyntax.strip_conj t);
           infer Drule.CONJUNCTS th)
        else [th]
      end
    val given = Susp.delay (fn () =>
      List.concat (map prepare (List.filter (not o disj) asl)))
    fun witness t =
      let
        val _ = require (is_comb t andalso
                         same_const (rator t) boolSyntax.existential)
        val p = rand t
        fun names u = (candidate (); is_comb u andalso aconv (rator u) p)
        fun introduce th =
          let val rule = infer (Drule.ISPECL [p,rand (concl th)])
                           clasetSeedTheory.EXISTS_INTRO_THM
          in infer (Conv.CONV_RULE (Conv.RAND_CONV Drule.ETA_CONV))
               (infer (MP rule) th) end
        fun both u =
          if not (disj u) then NONE
          else
            let val (l,r) = boolSyntax.dest_disj u
                fun arm a = introduce (infer ASSUME a)
            in
              if names l andalso names r andalso elim boolTheory.OR_ELIM_THM
              then SOME (infer (DISJ_CASES (infer ASSUME u) (arm l)) (arm r))
              else NONE
            end
      in
        case List.find (names o concl) (Susp.force given) of
            SOME th => introduce th
          | NONE =>
              case Lib.get_first both asl of
                  SOME th => th
                | NONE => raise Miss
      end
    (* A pointwise implication can also use a premise true everywhere.
       Instantiate it only at the argument named in the goal. *)
    fun universal rule =
      let
        val t = concl rule
        val _ = require (boolSyntax.is_forall t andalso is_comb w andalso
                         is_const (rator w))
        val _ = scan (rator t)
        val ty = fst (dom_rng (fst (dom_rng (type_of (rator t)))))
        (* Open just this binder for sizing. No specialization at the
           goal type until both predicates have been checked. *)
        val x = mk_var ("x",ty)
        val body = if clasetNorm.bound_as_variable then Term.body (rand t)
                   else concl (infer (Thm.Specialize x) rule)
        val _ = scan body
        val (v,b) = boolSyntax.dest_forall t
        val (p,q) = boolSyntax.dest_imp_only b
        fun unary r = is_comb r andalso is_const (rator r) andalso
                      aconv (rand r) v
        val _ = require (unary p andalso unary q andalso
                         same_const (rator q) (rator w))
        val y = rand w
        val _ = scan w
        val _ = require (null (type_vars_in_term y))
        val premise = boolSyntax.mk_forall (v,p)
        val all = if ty = type_of y then premise
                  else (require (Type.is_vartype ty);
                        Term.inst [ty |-> type_of y] premise)
        val thm = case declared clasetRules.Intro false all of
                      SOME th => th
                    | NONE => raise Miss
        val link = infer (Drule.ISPEC y) rule
        val proof = infer (MP link) (infer (Thm.Specialize y) thm)
      in if aconv (concl proof) w then SOME proof else NONE end
      handle HOL_ERR _ => NONE | Miss => NONE
    (* Inserted copies are still assumptions here. Their outer
       validation supplies the actual facts and their hypotheses. *)
    fun use rule =
      let
        val _ = candidate ()
        val t = concl rule
        val (premise,target) = boolSyntax.dest_imp_only t
        val _ = scan t
        val _ = require (aconv target w andalso null (free_vars t) andalso
                         null (type_vars_in_term t))
        val _ = HOLset.app scan (Thm.hypset rule)
        val _ = require (intro false clasetSeedTheory.EXISTS_INTRO_THM)
        val _ = require (not (boolSyntax.is_conj premise) orelse
                         intro true boolTheory.AND_INTRO_THM)
        fun prove_part p =
          if boolSyntax.is_conj p then
            let val (l,r) = boolSyntax.dest_conj p
            in infer (CONJ (prove_part l)) (prove_part r) end
          else witness p
        val proof = infer (MP rule) (prove_part premise)
      in
        if aconv (concl proof) w andalso
           supported candidate (hyp rule) asl proof then SOME proof else NONE
      end handle HOL_ERR _ => NONE | Miss => NONE
    fun attempt () =
      let
        val splits = if late then [] else List.filter disj asl
        val premises =
          if late then [] else List.filter boolSyntax.is_imp_only asl
        val _ = require (not (null facts andalso null premises))
        (* Outside a product of cases, leave citations with external
           hypotheses to the ordinary search. Clarification alone may
           give a proof needing none of that support. *)
        fun closed f =
          (candidate (); HOLset.isEmpty (Thm.hypset (clasetFacts.source f)))
        val _ = if late then require (List.all closed facts)
                else case splits of
                    _::_::_ => ()
                  | _ => require (List.all closed facts andalso
                           not (in_branch candidate asl boolSyntax.F))
        val _ = List.app scan (w::asl)
        (* Prefer identity to a citation with additional hypotheses. *)
        val _ = require (not (in_branch candidate asl w))
        fun fact f =
          let val _ = candidate ()
              val rule = clasetFacts.source f
          in
            if late andalso not (clean rule) then NONE
            else if late andalso boolSyntax.is_forall (concl rule) then
              universal rule
            else use rule
          end
      in
        case Lib.get_first fact facts of
            NONE => if not late andalso not (null premises) andalso
                       elim clasetSeedTheory.IMP_CELIM_THM
                    then Lib.get_first (use o infer ASSUME) premises else NONE
          | proof => proof
      end
    (* A marked rule used to expose the leaf might have imported a
       hypothesis. Check the reconstructed proof before committing it
       in preference to a later reading of the invocation. *)
    fun check th =
      case root of
          NONE => th
        | SOME ((given,target),validate) =>
            let
              fun local_hyp h =
                (candidate (); require (in_branch candidate given h))
              val proof = infer validate [th]
            in
              require (clean proof andalso aconv (concl proof) target);
              HOLset.app local_hyp (Thm.hypset proof);
              proof
            end
    val result = Option.map check (attempt ())
      handle Spent => NONE | Miss => NONE | HOL_ERR _ => NONE
    (* A miss returns its charges to the search, not to this trial. *)
    val remaining = searchBudget.remaining limit
    val _ = left := {candidates=remaining searchBudget.Candidate,
                     applications=remaining searchBudget.Application,
                     normalization=remaining searchBudget.Normalization}
  in case result of NONE => (undo (); NONE) | proof => proof end

fun checked_schedule name =
  let
    val schedule as {best, tableau, depth, blast_depth, classical_depth} =
      !force_schedule
  in
    if valid_slice best andalso valid_slice tableau andalso
       valid_slice depth andalso blast_depth >= 0 andalso
       classical_depth >= 0 then schedule
    else raise ERR name "invalid FORCE schedule"
  end

fun force_driver name own_budget {vain, failures, tableau_budget} budget trial
      ({policy,ss,simplify,search_simp,written_out,...} :
        simplification_driver) cs =
  let
    val schedule = checked_schedule name
    val search_cs = #add search_simp cs
    val clarify =
      NTactical.DETERM
        (classicalLib.CS_CLARIFY_TAC_BEFORE_SEARCH (SOME budget) cs)

    (* Simplify before safe saturation.  In particular, this preserves an
       extensional IMAGE obligation until membership rewrites expose the
       constructor constraints from which tableau search builds a witness. *)
    val safe =
      NTactical.DETERM
        (classicalLib.CS_SAFE_TAC_BEFORE_SEARCH (SOME budget) search_cs)
    val inventory = extensional_inventory ss
    val steps =
      [Tactical.TRY clarify,
       Tactical.TRY
         (extensional_normalize_with (#charge policy) inventory written_out),
       simplify,
       with_extensionality_with (#charge policy) (#heads inventory) simplify,
       Tactical.TRY safe]
    (* Keep the ordinary depth-first order. Only try another premise
       when all engines have failed and no other goal is waiting: a
       partial success could spend the next reading's search budget. *)
    fun script g c =
      let
        val pending = ref 1
        fun track tac goal ctxt =
          let val result as (gs,_) = tac goal ctxt
          in pending := !pending - 1 + length gs; result end
        val exhausted = ref NONE
        val retry = ref NONE
        fun finish give_back =
          if !pending = 1 andalso #classical_depth schedule >= 3 then
            exhausted := SOME give_back
          else ()
        val search =
          unless_repeated cs failures search_simp
            (force_search schedule own_budget
               {vain = vain, tableau_budget = tableau_budget}
               budget cs search_cs finish)
        (* Record the original failed search even if the trial needs
           the validation of its enclosing script. Keep the tableau
           charges until a complete proof earns their return. *)
        fun close goal ctxt =
          search goal ctxt handle e as HOL_ERR _ =>
            case !exhausted of
                NONE => raise e
              | SOME refund =>
                  (retry := SOME (e,refund); Tactical.ALL_TAC goal ctxt)
        val result = Tactical.EVERY (map track (steps @ [close])) g c
      in
        case (result,!retry) of
            (([leaf],v),SOME (e,refund)) =>
              (case trial (SOME (g,v)) leaf c of
                   SOME th => (refund (); ([],K th))
                 | NONE => raise e)
          | _ => result
      end
  in
    fn g => fn c =>
      case trial NONE g c of
          SOME th => ([],K th)
        | NONE => must_close name script g c
  end

(* The simplifier without its views, then with them.  The tableau does not
   simplify, so it is not tried again on a goal it has failed on.  Each
   reading of the call's facts brings its own [state] and [cs], and so
   its own goals that failed, but the tableau's budget is the call's. *)
fun force_readings name (own as {own_budget}) budget =
  let
    val tableau_budget =
      if own_budget then searchBudget.create tableau_limits else budget
    val fresh = ref true
    val pending = ref true
    val left = ref {candidates=SOME witnessed_share,
                    applications=SOME witnessed_share,
                    normalization=SOME witnessed_share}
  in
    fn {closing,facts,views} => fn state => fn cs =>
      let
        val earlier =
          {vain = ref [], failures = ref [], tableau_budget = tableau_budget}
        val BoundSimplification {rules=SuppliedRuleBinding data,initial,
              familiar,checkpoint,...} = state
        fun trial root (g as (asl,_)) c =
          let
            val late = isSome root
            val ready = if late then pending else fresh
            val possible = if late then own_budget andalso not (null facts)
                           else case asl of _::_::_ => true | _ => false
          in
            if !ready andalso possible andalso not (isSome closing) andalso
               null views andalso familiar andalso isSome checkpoint andalso
               null (#controls data) andalso null (#counters data) andalso
               not (in_simplification ()) andalso private_trial cs initial c
            then (ready := false; force_cases budget left root cs facts g)
            else NONE
          end
      in
        deferred_view_tactic state (fn viewed =>
          force_driver name own earlier budget trial
            (bound_simplification_driver viewed state) cs)
      end
  end

fun CS_FORCE_TAC cs ss =
  CS_of_readings "CS_FORCE_TAC" force_budget false
    (force_readings "CS_FORCE_TAC" {own_budget = true}) cs ss

(* [engine] succeeds only by closing the goal. *)
fun search_driver name engine named
      ({policy,ss,search_simp,written_out,...} : simplification_driver) cs =
  let
    val clarify =
      NTactical.DETERM (classicalLib.CS_CLARIFY_TAC_BEFORE_SEARCH NONE cs)
    val inventory = extensional_inventory ss
    val search = engine (#add search_simp cs)
    (* The second reading gives each goal a share of its work.  Where a
       conjunction meets case splits, searching the whole can spend that
       share on the product of the cases and the conjuncts.  Finish the
       safe steps' goals separately there, so each proof earns the next
       its share.  If the first goal still has the original assumptions,
       search the whole instead: another conjunct may refute the line
       immediately.  Do not return an open part for another reading. *)
    fun finish (goal as (asl, w)) ctxt =
      if Option.isSome (clasetLib.reading_budget ctxt) andalso
         boolSyntax.is_conj w then
        let
          exception Together
          val first = ref true
          fun part (child as (assumptions, _)) =
            if !first andalso
               ListPair.allEq (Lib.uncurry aconv) (asl, assumptions) then
              raise Together
            else (first := false; search child)
        in
          must_close name
            (classicalLib.CS_SAFE_CLOSE_TAC (#charge policy) cs part)
            goal ctxt
          handle Together => search goal ctxt
        end
      else classicalLib.CS_SEARCH_APART (#charge policy) cs search goal ctxt
  in
    Tactical.EVERY
      [Tactical.TRY clarify,
       Tactical.TRY
         (extensional_normalize_with (#charge policy) inventory written_out),
       named finish]
  end

(* The readings of a call -- without and with the simplifier's views, then
   with facts or rules in other forms, then with the facts assumed -- are
   each tried when those before have failed, and a search need not end.  So
   their searches take turns, and what is done beside the first has as many
   normalizations again for itself (see [searchTurns]).

   A search can go on for ever and simplify next to nothing: a safe step
   may restate its goal, or give an unknown a larger value each time.  So
   the call has a second budget, for the work of its searches' steps (see
   [classicalLib.cost_at]).  The largest goals that searches prove within
   the normalizations of a call take about half of this. *)
fun search_budget () =
  searchBudget.create
    {candidates = NONE, applications = SOME 2000000, normalization = NONE}

(* Inserting instances of the cited facts puts them ahead of the given
   assumptions. If the copies outweigh the goal itself, try the rewrites
   without the copies first. A search can return here on every turn, so
   offer this once for the written rules and once for their views. *)
fun without_copies (given, _) =
  let
    val count = length given
    val tried = ref []
    fun smaller viewed (goal as (asl, w)) =
      let val extra = length asl - count
      in
        if extra <= 0 orelse Lib.mem viewed (!tried) then NONE
        else
          let val small = (List.drop (asl, extra), w)
          in
            tried := viewed :: !tried;
            if 2 * clasetGoal.goal_size small < clasetGoal.goal_size goal then
              SOME small
            else NONE
          end
      end
  in smaller end

fun searching_in_turns name body =
  failing_when_spent name
    (fn guard => fn goal => fn ctxt =>
       let
         val budget = normalization_budget ()
         val steps = search_budget ()
         (* Keep the first reading's declarations. A turn can stop a
            search and run the body again, but the binder trial belongs
            to the call, once, when a round fails or stops. *)
         val pending = ref NONE
         val first = ref (boolSyntax.is_forall (snd goal) orelse
                          boolSyntax.is_exists (snd goal))
         fun offer trial =
           if !first then (first := false; pending := SOME trial) else ()
         val run = body (without_copies goal,offer) budget
         fun round turns g c =
           run turns g c handle error as HOL_ERR _ =>
             case !pending of
                 NONE => raise error
               | SOME trial =>
                   (pending := NONE; trial goal (fn () => raise error))
       in
         guard steps (fn () => guard budget (fn () =>
           searchTurns.taking_turns
             {charge = searchBudget.charge_many steps searchBudget.Application,
              budget = budget} round goal ctxt))
       end)

(* An existential conclusion whose witnesses the assumptions name is
   closed: the conclusion is matched against the assumptions as a rule's
   existential condition is (see [contextual_witness]), and what no
   assumption states at the witnesses is left to the simplifier, with
   the same assumptions for all (see [safe_simp_conclusions]). Isabelle's
   clarsimp leaves such a goal for an unsafe [exI]:
   [MEM y (MAP f l) ==> ?x. y = f x /\ MEM x l], once [set_map] reads
   the hypothesis, is [MEM a l |- ?x. f a = f x /\ MEM x l].  A step
   that closes the goal or fails loses nothing, so it is a safe one.

   The step is an addition to what CLARSIMP leaves, and one that finds
   no witness leaves it as it was.  So it costs nothing where no
   assumption can name a witness: a conclusion with no existential, or
   one none of whose atoms has the head of an assumption's atom (a
   condition [x IN P] has the head of [P a], see [contextual_witness]),
   is not searched. *)
local
  fun atom_heads (term, heads) =
    case Lib.total boolSyntax.dest_conj term of
        SOME (left, right) => atom_heads (right, atom_heads (left, heads))
      | NONE =>
          let val head = #1 (boolSyntax.strip_comb term)
          in
            if is_var head andalso is_comb term then
              head :: pred_setSyntax.in_tm :: heads
            else head :: heads
          end
  fun same_head head other =
    if is_const head then is_const other andalso same_const head other
    else aconv head other
in
  fun may_name_a_witness (assumptions, conclusion) =
    has_witness_quantifier conclusion andalso
    let
      val heads = List.foldl atom_heads [] assumptions
      val free = Term.FVL [conclusion] Term.empty_tmset
      fun candidate term =
        (is_const term orelse
         (is_var term andalso HOLset.member (free, term))) andalso
        List.exists (same_head term) heads
      (* A witness applied as a predicate matches any atom. *)
      fun witness_applied term =
        is_comb term andalso
        let val head = #1 (boolSyntax.strip_comb term)
        in is_var head andalso not (HOLset.member (free, head)) end
    in
      Lib.can (HolKernel.find_term
                 (fn term => candidate term orelse witness_applied term))
        conclusion
    end
end

fun close_by_assumption_witness budget simp_conclusions
      (goal as (assumptions, _)) ctxt =
  witnessed_by_assumptions budget
    {provable = K true, prove = simp_conclusions assumptions ctxt} goal

fun clarsimp_driver changed budget
      ({own_budget,safe_simplify,simp_conclusions,add_safe_simp,...}
         : simplification_driver) cs =
  let
    val clarify =
      NTactical.DETERM
        (classicalLib.CS_CLARIFY_TAC (add_safe_simp cs))
    fun close goal ctxt =
      if may_name_a_witness goal then
        close_by_assumption_witness budget simp_conclusions goal ctxt
      else raise ERR "clarsimp_driver" "the assumptions name no witness"
    (* Isabelle's clarify succeeds unchanged. Try it even though HOL4's
       deliberately fails on a no-op; CHANGED_TAC guards the whole call. *)
    val script = keeping_progress own_budget budget (fn attempt =>
      Tactical.THEN (Tactical.THEN (safe_simplify, attempt clarify),
                     attempt close))
  in
    changed script
  end

val CS_CLARSIMP_TAC =
  CS_of_with "CS_CLARSIMP_TAC" normalization_budget true
    (clarsimp_driver Tactical.CHANGED_TAC)

(* Opening [!x. ?n. (x = a ==> P x n) /\ Q x n] in clarification
   makes x a caller free. Substitution can then fix n at a value good
   only at a. Search from the binder instead: exI admits the parameter
   and safe saturation keeps its equation while the witness is shared. *)
fun guarded_witness budget w =
  let
    val _ = specialization_scan (#candidate (searchBudget.charger budget))
      (searchBudget.charge_many budget searchBudget.Candidate) [] w
    val (parameters, quantified) = boolSyntax.strip_forall w
    val (witnesses, body) = boolSyntax.strip_exists quantified
    val parts = boolSyntax.strip_conj body
    fun guarded x =
      not (boolSyntax.tmem x witnesses) andalso
      List.exists (one_point_conjunct x) parts andalso
      let
        val mentions = List.filter (free_in x) parts
        fun shared n =
          case List.filter (free_in n) mentions of
              uses as _ :: _ :: _ => List.exists (one_point_conjunct x) uses
            | _ => false
      in List.exists shared witnesses end
  in not (null witnesses) andalso List.exists guarded parameters end

(* A remaining conjunct [U n] may be a rewrite to truth only after
   [n] is fixed. Match an installed equation at the root; do not invoke
   the caller's simplifier or let a rewrite instantiate the witness. If
   a rewrite could have a hidden bound, use the claset alone. *)
fun witness_claset budget ss cs =
  let
    val {candidate,normalization,...} = searchBudget.charger budget
    fun closing w source =
      let
        val _ = candidate ()
        val rule = #2 (simpLib.source_rewrite source)
      in
        if boolSyntax.is_eq (concl rule) andalso
           aconv (boolSyntax.rhs (concl rule)) boolSyntax.T andalso
           HOLset.isEmpty (Thm.hypset rule) then
          (normalization ();
           SOME (Conv.REWR_CONV rule w) handle HOL_ERR _ => NONE)
        else NONE
      end
    fun close (goal as (_,w)) ctxt =
      case Lib.get_first (closing w) (simpLib.rewrite_source_handles ss) of
          SOME eq => Tactic.ACCEPT_TAC (Drule.EQT_ELIM eq) goal ctxt
        | NONE => raise ERR "witness_claset" "no closing rewrite"
  in
    if unbounded_rewrites ss andalso
       visible_maker (#history (traversal_flags ss)) then
      clasetLib.add_unsafe_wrapper
        ("witness",fn step => NTactical.NORELSE (step,NTactical.LIFT close)) cs
    else cs
  end

(* Before searching, try the witnesses the assumptions already give.
   No simplification is needed to prove [?x. P x /\ Q x] from [P c]
   and [Q c]. Where only [Q c] is given, try simplifying [P c] just as
   CLARSIMP does. Opening the existential first would simplify the same
   assumptions again for each conjunct, with an unknown in place of [c]. *)
fun search_bound smaller budget name engine viewed
      (state as BoundSimplification
         {checkpoint,rules=SuppliedRuleBinding data,...}) =
  let
    val driver = bound_simplification_driver viewed state
    val close = close_by_assumption_witness budget (#simp_conclusions driver)
    fun named finish goal ctxt =
      case checkpoint of
          NONE => finish goal ctxt
        | SOME saved =>
            if null (#controls data) andalso null (#counters data) andalso
               may_name_a_witness goal then
              try_proof saved (fn () => close goal ctxt)
                (fn () => finish goal ctxt)
            else finish goal ctxt
    val ordinary = search_driver name engine named driver
    (* Simplify the whole implication before splitting it: opening an
       antecedent can hide the very redex that proves the consequent.
       Safe steps can then expose witnesses for the remaining rewrites. *)
    fun with_rules saved cs =
      let
        val search = ordinary cs
        val simplify = #safe_simplify driver
        val close =
          classicalLib.CS_SAFE_CLOSE_TAC (#charge (#policy driver)) cs simplify
        val prove = Tactical.THEN (simplify, must_close name close)
      in
        fn goal => fn ctxt =>
          if isSome (clasetLib.reading_budget ctxt) then search goal ctxt
          else
            case smaller viewed goal of
                NONE => search goal ctxt
              | SOME small =>
                  try_smaller saved
                    (fn () => keeping_answers_unless (K true)
                       (fn () => prove small ctxt))
                    (fn () => search goal ctxt)
      end
  in
    case checkpoint of
        SOME saved =>
          if null (#controls data) andalso null (#counters data) andalso
             not (null (#rules data)) andalso
             not (#limited (traversal_flags (#ss driver))) then
            with_rules saved
          else ordinary
      | NONE => ordinary
  end

fun clarsimp_bound budget viewed
      (state as BoundSimplification
         {rules=SuppliedRuleBinding {pending,...},...}) =
  clarsimp_driver (requiring_change viewed pending) budget
    (bound_simplification_driver viewed state)

fun restore_normalized_target target validation theorems =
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

(* Public entry points request certified views only for an open raw pass. *)
fun deferred_bound_driver make _ state cs =
  deferred_view_tactic state (fn viewed => make viewed state cs)

(* Do not run any of the user's procedures on the extra branch. Only
   a closed proof valid for the original goal can leave this reading.
   Limit applications too: safe steps can grow at any depth. *)
fun search_readings (smaller,offer) budget name engine reading
      (state as BoundSimplification
         {checkpoint,initial,own_budget,rules=SuppliedRuleBinding data,...})
      cs (goal as (_,w)) ctxt =
  let
    fun attempt original miss =
      case checkpoint of
          NONE => miss ()
        | SOME saved =>
            let
              fun trial () =
                if not (boolSyntax.goal_eq goal original) then miss ()
                else if boolSyntax.is_exists w then
                  (case clasetStep.function_witness
                          (searchBudget.charger budget) cs w of
                       SOME th => ([],K th)
                     | NONE => miss ())
                else if guarded_witness budget w then
                  Tactical.VALID
                    (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED budget
                       {dup=false} 6 (witness_claset budget initial cs))
                    original ctxt
                else miss ()
            in
              if own_budget andalso null (#controls data) andalso
                 null (#counters data) andalso null (#witnessed data) andalso
                 not (in_simplification ()) andalso
                 private_trial cs initial ctxt then
                try_proof saved
                  (searchBudget.with_at_most budget
                     searchBudget.Application 48 trial) miss
              else miss ()
            end
    val _ = offer attempt
  in
    deferred_bound_driver (search_bound smaller budget name engine)
      reading state cs goal ctxt
  end

fun CS_search name engine cs ss =
  searching_in_turns name
    (fn attempts => fn budget => fn turns =>
       CS_of_budget (fn () => budget) false
         (fn _ => search_readings attempts budget name (engine turns)) cs ss
         (fn _ => fn run => run ()))

val fast_search = classicalLib.CS_FAST_TAC_IN_TURNS
val slow_search = classicalLib.CS_SLOW_TAC_IN_TURNS
val best_search = classicalLib.CS_BEST_TAC_IN_TURNS

val CS_FASTFORCE_TAC = CS_search "CS_FASTFORCE_TAC" fast_search
val CS_SLOWSIMP_TAC = CS_search "CS_SLOWSIMP_TAC" slow_search
val CS_BESTSIMP_TAC = CS_search "CS_BESTSIMP_TAC" best_search

(* With no declarations about any of the atoms, a closed recursive
   predicate and its base form an independent component. Settle every
   occurrence by a proof from those citations alone. Simplifying the
   base against the steps can itself generate a growing sequence of
   questions even where the goal only asks about a different predicate.
   Keep the positive fact in full. Its normalized copy can still supply
   a witness to an unrelated condition, which in turn can need a step. *)
fun fold_predicate index budget cs ss rules (asl,w) arguments ctxt =
  let
    val {candidate,normalization,application} = searchBudget.charger budget
    fun miss () = raise ERR "fold_predicate" "no closed reading"
    fun check b = if b then () else miss ()
    val _ = check (own_pieces candidate (#history (traversal_flags ss)) [])
    val scan = specialization_scan candidate
      (searchBudget.charge_many budget searchBudget.Candidate) []
    fun closed th =
      (candidate (); ignore (scan (concl th));
       check (HOLset.isEmpty (Thm.hypset th)))
    val _ = List.app closed arguments
    fun plain th = not (boolSyntax.is_forall (concl th)) andalso
                   predicate_atom (concl th)
    val (facts,rest) = List.partition plain arguments
    val fact = case facts of [f] => f | _ => miss ()
    val root = rator (concl fact)
    val _ = check (null (free_vars (concl fact)) andalso
                   not (same_const root boolSyntax.existential))
    fun active th =
      List.exists (fn (u,sources) =>
        (candidate (); not (null sources) andalso Portable.pointer_eq (th,u)))
        rules
    fun link th =
      case recursive_predicate th of
          SOME (a,b) => (check (aconv a root); b)
        | NONE => miss ()
    fun split (th,(steps,names)) =
      (normalization ();
       case clasetLib.destSimp th of
           SOME eq =>
             (check (boolSyntax.is_eq (concl eq)); (steps,link eq::names))
         | NONE =>
             (check (boolSyntax.is_forall (concl th) andalso
                     aconv (link th) root andalso null (free_vars (concl th)));
              (th::steps,names)))
    val (steps,names) = List.foldr split ([],[]) rest
    val cited = fact::steps
    val _ = check (not (null steps) andalso List.all active cited)
    val heads = HOLset.addList (HOLset.empty KernelSig.id_compare,
      map (#Name o Term.dest_thy_constid) (root::names))
    fun related t = is_const t andalso
                    HOLset.member (heads,#Name (Term.dest_thy_constid t))
    val fresh = isolated_heads false index cs ss ctxt
    fun separate h = (candidate (); check (fresh h))
    val _ = List.app separate asl
    val _ = List.app (fn h => (separate h; check (private_predicate ss h)))
              (root::names)
    fun disjoint t = not (can (find_term related) t)
    val _ = check (disjoint (rand (concl fact)))
    val _ = ignore (scan w)
    val needed = ref false
    val independent = ref (HOLset.empty KernelSig.id_compare)
    val operands = ref []
    fun passive t =
      let val h = rator t and id = #Name (Term.dest_thy_constid (rator t))
      in
        separate h;
        check (private_predicate ss h andalso disjoint t andalso
               not (HOLset.member (!independent,id)));
        independent := HOLset.add (!independent,id);
        operands := rand t :: !operands;
        Thm.REFL t
      end
    fun prove t =
      let
        val _ = (check (is_const (rand t)); needed := true; application ())
        val (_,v) = read_throughout false normalization ss cited [] ([],t) ctxt
        val th = v []
      in check (HOLset.isEmpty (Thm.hypset th)); Drule.EQT_INTRO th end
    fun visit t =
      (normalization ();
       if boolSyntax.is_conj t orelse boolSyntax.is_disj t then
         Thm.MK_COMB (Conv.RAND_CONV visit (rator t),visit (rand t))
       else if boolSyntax.is_imp_only t andalso is_const (rand (rator t))
       then (separate (rand (rator t)); Conv.RAND_CONV visit t)
       else if predicate_atom t andalso aconv (rator t) root then prove t
       else if is_const t then (separate t; Thm.REFL t)
       else if predicate_atom t then passive t else miss ())
    val eq = visit w
    fun touches t = is_const t andalso
      HOLset.member (!independent,#Name (Term.dest_thy_constid t))
    (* A passive predicate occurs just once, positively, and nowhere
       in the citations. Its argument still gets the full traversal. *)
    val _ = check (!needed orelse
                   not (HOLset.isEmpty (!independent)) andalso null names)
    val _ = check (not (List.exists (can (find_term touches))
                          (!operands @ map concl cited)))
    (* A pair of passes over the inserted copies, in the ordinary
       and the premise reading. The original assumptions are constants. *)
    val _ = List.app (fn _ => (candidate (); candidate (); normalization ()))
              cited
    val _ = normalization ()
    val copies = HOLset.addList (Term.empty_tmset,map concl steps)
  in (copies,concl fact,if !needed then SOME eq else NONE) end

(* An order premise can connect the entire rule inventory through the
   order solver. Sometimes even transporting all those declarations
   cannot prove the original sequent. Test the fragment available to
   search, not whether the conjecture holds in the defining theory.
   In particular, never look up definitions outside the supplied rules. *)
fun separate_ranges index budget cs ss question fact ctxt =
  let
    val {candidate,...} = searchBudget.charger budget
    fun miss () = raise ERR "separate_ranges" "no separation"
    fun check b = if b then () else miss ()
    val scan = specialization_scan candidate
      (searchBudget.charge_many budget searchBudget.Candidate) []
    val _ = ignore (scan question)
    val _ = ignore (scan (concl fact))
    val _ = check (HOLset.isEmpty (Thm.hypset fact) andalso
                   null (free_vars (concl fact)))
    fun clause t =
      let val (_,w) = boolSyntax.strip_forall t
      in
        if boolSyntax.is_imp_only w then
          let val (p,q) = boolSyntax.dest_imp_only w
              val (ps,r) = clause q
          in (p::ps,r) end
        else ([],w)
      end
    val (assumptions,goal) = clause question
    val (guards,given) = clause (concl fact)
    (* One order axiom on an otherwise free relation is satisfiable.
       We will satisfy the citation's conclusion for every relation. *)
    fun order t = is_comb t andalso is_var (rand t) andalso
                  orderData.order_predicate (rator t)
    val _ = check (List.exists order guards)
    val (orders,others) = List.partition order assumptions
    val _ = case orders of [_] => () | _ => miss ()
    val _ = check (own_pieces candidate (#history (traversal_flags ss)) [])
    val _ = check (null (splitLib.named_split_thms_of ctxt))
    val fresh = isolated_heads true index cs ss ctxt
    val types = TypeBase.theTypeBase_of ctxt
    (* A datatype supplies facts about its constructors and case
       operator even without a declaration mentioning them. *)
    fun declared h select ty =
      if is_vartype ty then false
      else
        let val {Thy,Tyop,...} = dest_thy_type ty
        in
          case TypeBasePure.prim_get types (Thy,Tyop) of
              NONE => false
            | SOME info => List.exists (fn c => (candidate (); same_const h c))
                             (select info)
        end
    fun opaque h =
      let
        fun cases info = [TypeBasePure.case_const_of info]
        fun special ty =
          if can Type.dom_rng ty then
            let val (a,b) = Type.dom_rng ty
            in declared h cases a orelse special b end
          else declared h TypeBasePure.constructors_of ty
      in
        candidate ();
        is_const h andalso fresh h andalso private_predicate ss h andalso
        not (Lib.mem (#Thy (dest_thy_const h)) ["min","bool"]) andalso
        not (orderData.order_predicate h) andalso not (special (type_of h))
      end
    fun absent h t =
      let fun atom _ a =
            (candidate (); not (is_const a andalso same_const h a))
      in raw_fold {atom=atom,bv=fn _ => fn _ => true,
                   comb=fn _ => fn a => fn b => a andalso b,
                   abs=fn _ => fn _ => fn b => b} 0 t end
    (* A fresh goal operator has a choice of at least two values.
       Interpret any type variables over non-singleton domains. *)
    fun independent t =
      let val (h,args) = strip_comb t
          val ty = type_of t
          val _ = check (not (null args) andalso opaque h andalso
                         absent h (concl fact))
          val _ = check (is_vartype ty orelse ty = Type.bool orelse
                         listSyntax.is_list_type ty orelse ty = numSyntax.num)
      in h end
    (* Give all the other premise predicates the constant value true. *)
    fun premises h g =
      let
        fun positive t =
          let val (p,args) = strip_comb t
          in opaque p andalso not (same_const h p orelse same_const g p)
             andalso List.all is_var args end
      in check (List.all positive others) end
    (* Projection makes a universally quantified equation hold. Give a
       different operator a constant value and vary the goal variable. *)
    fun projection () =
      let
        val (l,r) = boolSyntax.dest_eq given
        val (g,args) = strip_comb l
        val _ = check (is_var r andalso opaque g andalso
                       List.exists (aconv r) args)
        val (left,right) = boolSyntax.dest_eq goal
        val (t,x) = if is_var left then (right,left) else (left,right)
        val _ = check (is_var x)
      in premises (independent t) g end
    (* Otherwise separate the ranges seen at an argument of a predicate.
       If each variable is under an opaque operator, taking those
       operators constant gives that argument just one possible value
       per type instance of the predicate. Let the predicate accept
       precisely that value in this position. *)
    fun separate () =
      let
        val (p,xs) = strip_comb given
        val (q,ys) = strip_comb goal
        val _ = check (opaque p andalso same_const p q andalso
                       length xs = length ys)
        fun fixed t =
          if is_const t then true
          else if not (is_comb t) then false
          else let val (g,args) = strip_comb t
               in is_const g andalso (opaque g orelse List.all fixed args) end
        val params = type_vars_in_term p
        fun grounded x = absent p x andalso fixed x andalso
          List.all (fn ty => Lib.mem ty params) (type_vars_in_term x)
        fun choose (x::xs,y::ys) =
              if grounded x andalso is_comb y then independent y
              else choose (xs,ys)
          | choose _ = miss ()
      in premises (choose (xs,ys)) p end
    val _ = if boolSyntax.is_eq goal then projection () else separate ()
  in () end

(* A fact retry can improve a singleton result only by closing the goal.
   Refute the universal closure of the ORIGINAL question, not of its
   residual: a tactic may have made the residual stronger. Try the
   valuation which falsifies the final variable and sets the rest true.
   No simplification, ambient rules, conversions or solvers here. *)
fun refute_clause budget target =
  let
    val {candidate,normalization,application} = searchBudget.charger budget
    val scan = specialization_scan candidate
      (searchBudget.charge_many budget searchBudget.Candidate) []
    val nodes = scan target
    val (ps,x) = boolSyntax.strip_imp_only target
    fun need b = if b then () else raise ERR "refute_clause" "no witness"
    val _ = need (is_var x andalso not (null ps))
    val vs = free_vars target
    val _ = need (List.all (fn v => type_of v = Type.bool) vs)
    val _ = searchBudget.charge_many budget searchBudget.Candidate
              (nodes * length vs)
    val _ = normalization ()
    val all = boolSyntax.list_mk_forall (vs,target)
    fun assign v = if aconv v x then boolSyntax.F else boolSyntax.T
    fun specialize (v,th) = (normalization (); Thm.SPEC (assign v) th)
    val claim = List.foldl specialize (Thm.ASSUME all) vs
    fun truth t =
      (normalization ();
       if boolSyntax.is_conj t then
         let val (a,b) = boolSyntax.dest_conj t
         in Thm.CONJ (truth a) (truth b) end
       else boolTheory.TRUTH)
    fun step (_,th) =
      let val (p,_) = boolSyntax.dest_imp_only (concl th)
      in application (); Thm.MP th (truth p) end
    val contradiction = List.foldl step claim ps
    val _ = (normalization (); normalization ())
  in Thm.NOT_INTRO (Thm.DISCH all contradiction) end

(* A conditional equation with a variable as an operand can ask about
   itself at every equation in the branch. Before normalizing, try to
   close by the local equations alone, or by one forward application
   with guards taken literally from that branch. No derived equation
   is installed as a rewrite, even temporarily. *)
fun branch_equations budget forward cs base ss pieces facts arguments
      (asl,w) ctxt =
  let
    val {candidate,application,normalization} = searchBudget.charger budget
    fun infer f x = (application (); normalization (); f x)
    fun miss () = raise ERR "branch_equations" "no direct proof"
    fun require b = if b then () else miss ()
    val reserve = searchBudget.charge_many budget searchBudget.Candidate
    val inspect = specialization_scan candidate reserve
    val scan = scan_rigid candidate
    fun same a b = (candidate (); aconv a b)
    fun enabled kind safe = has_logical_rule candidate cs
      (fn spec => #kind spec = kind andalso #safe spec = safe)
    val intro = enabled clasetRules.Intro true
    val elim = enabled clasetRules.Elim true
    fun plain (th,f) =
      (candidate (); Portable.pointer_eq (th,clasetFacts.source f) andalso
       not (is_bounded th) andalso not (markerLib.is_directive th) andalso
       null (clasetFacts.support f) andalso
       not (clasetFacts.has_schematic_terms f) andalso
       null (clasetFacts.fixed_terms f))
    val _ = require (ListPair.allEq plain (arguments,facts))
    fun conditional f =
      let
        val t = concl (clasetFacts.source f)
        val _ = inspect [] t
        val (_,p) = boolSyntax.strip_forall t
        val (_,r) = boolSyntax.dest_imp_only p
        fun flexible e = boolSyntax.is_eq e andalso
          (is_var (boolSyntax.lhand e) orelse is_var (rand e))
      in List.exists flexible (boolSyntax.strip_conj r) end
      handle HOL_ERR _ => false
    val laws = List.filter conditional facts
    val _ = require (not (null laws))
    (* Read only the supplied configuration. Even obtaining an ambient
       default can run unrelated context reducers. A proof here does
       not use a solver or depend on a working-state cache hit. *)
    val {subgoaler,cond_depth=depth,...} = simpLib.traverseconfig_for_ss base
    val _ = require (depth = SOME cond_depth andalso
      (case subgoaler of
           SOME sub => Portable.pointer_eq (sub,witness_subgoaler)
         | NONE => false))
    val _ = require (own_pieces candidate (#history (traversal_flags ss))
                      pieces)
    val _ = List.app scan (w::asl)
    val _ = require (intro boolTheory.EQ_REFL)
    val andI = Susp.delay (fn () => intro boolTheory.AND_INTRO_THM)
    val andE = Susp.delay (fn () => elim clasetSeedTheory.CONJ_ELIM_THM)
    fun parts th =
      if boolSyntax.is_conj (concl th) andalso Susp.force andE then
        parts (infer Thm.CONJUNCT1 th) @ parts (infer Thm.CONJUNCT2 th)
      else [th]
    fun assume t = parts (infer ASSUME t)
    fun atom given t =
      let
        fun exact th = same t (concl th)
        fun replace eq =
          let
            val (v,u) = boolSyntax.dest_eq (concl eq)
            fun use th =
              if not (candidate (); free_in v (concl th)) then NONE
              else
                let val changed = subst [v |-> u] (concl th)
                    val _ = scan changed
                in if same changed t then SOME (infer (Drule.SUBS [eq]) th)
                   else NONE end
          in
            if is_var v andalso not (free_in v u) then Lib.get_first use given
            else NONE
          end
        fun through eq =
          if not (candidate (); boolSyntax.is_eq (concl eq)) then NONE
          else if boolSyntax.is_eq t andalso same (rand t)
                    (boolSyntax.lhand (concl eq)) andalso
                  same (boolSyntax.lhand t) (rand (concl eq)) then
            SOME (infer Thm.SYM eq)
          else case replace eq of
              SOME th => SOME th
            | NONE => if is_var (rand (concl eq)) then replace (infer SYM eq)
                      else NONE
      in
        case List.find exact given of
            SOME th => SOME th
          | NONE => if boolSyntax.is_eq t andalso
                       same (boolSyntax.lhand t) (rand t) then
                      SOME (infer Thm.REFL (rand t))
                    else Lib.get_first through given
      end
    (* Match against the entire guard, not a projection's redex. Use
       only the installed Dest view, not an unsafe rule on a safe pass. *)
    fun apply given t fact =
      let
        val law = #theorem (clasetFacts.schematic_view fact)
        (* The derived-conclusion index stores the canonical rule,
           which need not have the guard of the declaration. *)
        val _ = reserve (clasetLib.rule_count cs)
        fun active ({kind,safe,...} : clasetRules.rulespec,(_,th)) =
          kind = clasetRules.Dest andalso not safe andalso
          HOLset.isEmpty (Thm.hypset th) andalso same (concl th) (concl law)
        val _ = require (List.exists active (clasetLib.rules_of cs))
        fun open_up th =
          if not (boolSyntax.is_forall (concl th)) then th
          else let val x = genvar (type_of (bvar (rand (concl th))))
               in open_up (infer (SPEC x) th) end
        val rule = open_up law
        val _ = scan (concl rule)
        val (guard,result) = boolSyntax.dest_imp_only (concl rule)
        val _ = require (HOLset.isSubset (FVL [result] empty_tmset,
                                          FVL [guard] empty_tmset))
        fun prove p =
          if boolSyntax.is_conj p then
            let val (a,b) = boolSyntax.dest_conj p
            in require (Susp.force andI); infer (Thm.CONJ (prove a)) (prove b)
            end
          else case List.find (same p o concl) given of
              SOME th => th | NONE => miss ()
        fun match [] sub =
              let
                val inst as (_,tys) = Term.norm_subst sub
                val _ = inspect tys (concl rule)
                val step = infer (Drule.INST_TY_TERM inst) rule
                val _ = scan (concl step)
                val premise = prove (boolSyntax.lhand (concl step))
                val derived = parts (infer (MP step) premise)
              in atom (derived @ given) t end
          | match (p::ps) ((s,ids),(tys,tids)) =
              let fun pick h =
                    (candidate (); match ps (Term.raw_match tids ids p
                      (concl h) (s,tys))) handle HOL_ERR _ => NONE
              in Lib.get_first pick given end
      in match (boolSyntax.strip_conj guard) (([],empty_tmset),([],[])) end
      handle HOL_ERR _ => NONE
    (* Only the stock context splitter, with no inherited exclusions or
       strategies. Never call a simpset looper, solver or conversion. *)
    fun split t =
      let
        fun plain (simpLib.FRAGMENT {fragment,has_prepared_rules}) =
              (candidate (); not has_prepared_rules andalso
               not (#has_extensions (simpLib.dest_ssfrag fragment)))
          | plain (simpLib.RULE_EXCLUSIONS _) = true
          | plain _ = false
        (* The fragment alone does not establish that its looper is
           active. Account for every strategy change: the depth and
           subgoaler above, and one setting in each solver list. With
           no other extension, there is no event left for deleting a
           looper or excluding a case. In particular reject the initial
           configuration events of a simpset made by clear_rules. *)
        fun tail n [] = n = 0
          | tail n (simpLib.CONFIGURATION_CHANGE::rest) =
              (candidate (); n > 0 andalso tail (n-1) rest)
          | tail n (entry::rest) = plain entry andalso tail n rest
        fun original (simpLib.CONFIGURATION_CHANGE ::
                      simpLib.FRAGMENT {fragment,has_prepared_rules=false}
                        :: rest) =
              Portable.pointer_eq (fragment,simpLib.split_ss) andalso
              tail 3 rest
          | original (entry::rest) = plain entry andalso original rest
          | original [] = false
        val history = #history (traversal_flags base)
        val _ = require (original history)
        (* The safe list isn't exposed. Removal must add an event
           for a solver absent from the unsafe list. Its name says
           nothing about its behaviour; neither solver is invoked. *)
        val name = #name safe_solver
        val _ = require (case #solvers (simpLib.traverseconfig_for_ss base) of
                             [solver] => #name solver <> name
                           | _ => false)
        val _ = reserve (length history)
        val removed = simpLib.remove_solver name base
        val _ = require (length (#history (simpLib.dest_simpset removed)) >
                         length history)
        val _ = require (List.exists (fn f => (candidate ();
          Portable.pointer_eq (f,simpLib.split_ss))) (simpLib.ssfrags_of ss))
        val _ = require (can (find_term boolSyntax.is_cond) t)
        (* Ask for the boolean group only. Do not prepare splits of
           unrelated datatypes that happen to occur inside the test. *)
        val probe = boolSyntax.mk_cond (boolSyntax.T,boolSyntax.T,boolSyntax.F)
        val groups = infer (splitLib.goal_split_rule_groups_of ctxt) [probe]
        val rules = case List.find (fn (ty,_) => ty = Type.bool) groups of
            SOME (_,rs) => List.filter (not o splitLib.is_asm_rule) rs
          | NONE => miss ()
      in infer (splitLib.SPLIT_RULE_TAC rules ([],t)) ctxt end
    fun close may_split given t =
      if boolSyntax.is_imp_only t then
        let val (p,q) = boolSyntax.dest_imp_only t
        in infer (DISCH p) (close may_split (assume p @ given) q) end
      else if boolSyntax.is_conj t then
        let val (p,q) = boolSyntax.dest_conj t
            val _ = require (Susp.force andI)
        in infer (Thm.CONJ (close may_split given p))
             (close may_split given q) end
      else case atom given t of
          SOME th => th
        | NONE =>
            case if forward andalso not (null given) then
                   Lib.get_first (apply given t) laws else NONE of
                SOME th => th
              | NONE =>
                  if not may_split then miss ()
                  else case split t of
                      ([([],u)],v) =>
                        (scan u; infer v [close false given u])
                    | _ => miss ()
    val th = close true (List.concat (map assume asl)) w
    val _ = require (same (concl th) w andalso supported candidate [] asl th)
  in th end handle Conv.UNCHANGED =>
    raise ERR "branch_equations" "no split"

datatype public_mode = ExplicitProgress | ClosingCall | ProgressCall

(* [start] gives the claset and the simpset the call runs with, from the
   context it is applied in: the context's own for the context entries,
   the caller's for the explicit ones. *)
fun public_bound_using_unchecked citation_depth own_budget budget consumer
      body start theorems
      (goal as (_,target)) ctxt =
  let
    val (mode,(cs,ss)) = start ctxt
    val fold = mode = ProgressCall
    val forward = mode = ClosingCall
    val witness_subgoaler = witness_subgoaler_budgeted ctxt budget
    (* The order in which conjuncts are simplified decides where a rewrite
       with a bound on its uses is used. A directive may add such a rule. *)
    fun controlled th = is_requirement th orelse markerLib.is_directive th
    val subgoaler =
      if List.exists controlled theorems orelse counts_uses ss theorems
      then witness_subgoaler
      else conjuncts_in_turn witness_subgoaler
    fun inspect work =
      let
        val restore = searchBudget.checkpoint budget
        val limit = searchBudget.child budget
          {candidates=SOME witnessed_share,applications=SOME witnessed_share,
           normalization=SOME witnessed_share}
        fun decline () = (restore (); NONE)
        (* Indexing the ambient declarations has a separate scan on
           the private candidate account. Only a complete index can
           be shared, never the proofs or the invocation's limits. *)
        val index = searchBudget.child budget
          {candidates=SOME normalization_limit,applications=NONE,
           normalization=NONE}
        fun trial () =
          SOME (work (#candidate (searchBudget.charger index)) limit)
          handle HOL_ERR _ => decline ()
        fun attempt () =
          searchBudget.on_cutoff limit (fn _ => decline ()) trial
      in searchBudget.on_cutoff index (fn _ => decline ()) attempt end
    fun root () =
      if List.all is_const (#1 goal) andalso not (in_simplification ()) andalso
         private_trial cs ss ctxt then SOME (target,theorems)
      else NONE
    fun make defer base =
      let
        (* The first reading owns the proof. A premise reading of
           this same invocation can use it without doing the trial
           again. A different sum spelling starts afresh. *)
        val plan = ref NONE
        val separated = ref NONE
        val refuted = ref false
        (* With the occurrences in the goal settled, the only top-level
           redex for the predicate is the inserted base itself. Leave its
           recursive side condition to the solvers. Keep the steps as
           rewrites, including under a different rule's condition: an
           existential witness can name the predicate even if that rule
           does not mention it. Don't touch transport or nested calls. *)
        val settled = ref NONE
        fun outer [p] t = aconv t p
          | outer [g,p] t = is_read_at g andalso aconv t p
          | outer _ _ = false
        fun limit (p : Traverse.simp_prover_ctxt) t =
          case !settled of
              SOME h =>
                if predicate_atom t andalso same_const h (rator t) andalso
                   outer (#stack p) t andalso isSome (goal_simpset ()) then
                  Thm.REFL t
                else subgoaler p t
            | NONE => subgoaler p t
        fun runtime guard decisions =
          simpLib.set_subgoaler
            (guard root (if fold then limit else subgoaler)) o
          budgeted_decisions ctxt budget (K I) decisions
        fun factor (bound as BoundSimplification data) current env g c =
          let
            val SuppliedRuleBinding rules = #rules data
            fun first () =
              not (isSome (clasetLib.reading_budget c)) andalso
              clasetLib.fact_reading env c = clasetLib.FactRules andalso
              isSome (root ()) andalso #familiar data andalso
              isSome (#checkpoint data) andalso null (#controls rules)
              andalso null (#counters rules) andalso null (#witnessed rules)
            fun plain () = #stripped (strip_decisions ss)
            fun test fact =
              let
                fun check charge limit =
                  separate_ranges charge limit cs (plain ()) target fact ctxt
                val result = case clasetFacts.facts env of
                    [f] => Portable.pointer_eq
                             (fact,#theorem (clasetFacts.literal_view f))
                           andalso isSome (inspect check)
                  | _ => false
              in separated := SOME result; result end
            fun certificate charge trial =
              let
                val {candidate,...} = searchBudget.charger trial
                fun need p = if p then () else raise ERR "certificate" "miss"
                fun literal (th,f) =
                  (candidate ();
                   HOLset.isEmpty (Thm.hypset th) andalso
                   Portable.pointer_eq
                     (th,#theorem (clasetFacts.literal_view f)))
                val _ = need (ListPair.allEq literal
                                (theorems,clasetFacts.facts env))
                val no = refute_clause trial target
                val base = plain ()
                val _ = need (transparent_base base)
                fun closed th =
                  (charge (); need (HOLset.isEmpty (Thm.hypset th)))
                val _ = List.app closed (linarithData.arith_facts_of ctxt)
                val _ = List.app (closed o #2)
                          (#1 (simpLib.rewrite_sources base []))
                val _ = List.app (fn (_,(_,th)) => closed th)
                          (clasetLib.rules_of cs)
              in no end
            fun separate FactTurn =
                  !refuted orelse
                  ((fold orelse (not own_budget andalso
                                 consumer = clasetLib.SafeFacts)) andalso
                   null (fst goal) andalso boolSyntax.is_imp_only target
                   andalso not (null theorems)
                   andalso first () andalso isSome (inspect certificate)
                   andalso (refuted := true; true))
              | separate DeclarationTurn =
                  case (!separated,theorems) of
                      (SOME result,_) => result
                    | (NONE,[fact]) =>
                        fold andalso consumer = clasetLib.SearchFacts
                        andalso null (fst goal)
                        andalso boolSyntax.is_forall target
                        andalso first () andalso test fact
                    | _ => false
            val run = bound_fact_views separate defer true consumer own_budget
              budget (fn reading => fn state => fn cs => fn _ =>
                body reading state cs) cs bound current env
            fun prepare charge limit =
              fold_predicate charge limit cs (plain ()) (#rules rules)
                goal theorems ctxt
            val _ = if fold andalso not (isSome (!plan)) andalso
                       (boolSyntax.is_conj target orelse
                        boolSyntax.is_disj target) andalso
                       (case theorems of _::_::_ => true | _ => false) andalso
                       first () andalso has_conditional_reading (#rules rules)
                    then plan := inspect prepare else ()
            fun apply (copies,fact,proof) =
              let
                fun keep a = is_const a orelse not (HOLset.member (copies,a))
                val rest = List.filter keep (fst g)
                fun given a = is_const a orelse aconv fact a
                fun reduced w =
                  let val _ = settled := SOME (rator fact)
                  in Portable.finally (fn () => settled := NONE)
                       (fn () => run (rest,w) c) () end
              in
                if not (List.all given rest andalso aconv target (snd g))
                then run g c
                else case proof of
                    NONE => reduced target
                  | SOME eq =>
                      let
                        val w = boolSyntax.rhs (concl eq)
                        val (gs,v) = reduced w
                        val finish = restore_normalized_target w v
                      in (gs,Thm.EQ_MP (Thm.SYM eq) o finish) end
              end
            fun usual () = case !plan of SOME p => apply p | NONE => run g c
            fun cited () =
              let
                val depth = !citation_depth
                fun backward _ limit =
                  clasetStep.cited_intros depth limit cs current
                    theorems goal c
              in
                if depth > 0 andalso forward andalso
                   consumer = clasetLib.SearchFacts andalso
                   (case theorems of _::_::_ => true | _ => false)
                then (citation_depth := 0; inspect backward)
                else NONE
              end
            fun direct _ limit = branch_equations limit
              (forward andalso consumer = clasetLib.SearchFacts)
              current ss (#initial data) (#pieces rules)
              (clasetFacts.facts env) theorems goal c
          in
            if own_budget andalso not (null theorems) andalso
               not (in_simplification ()) andalso
               private_trial current ss c
               andalso clasetLib.fact_reading env c = clasetLib.FactRules
               andalso #familiar data andalso isSome (#checkpoint data)
               andalso null (#controls rules) andalso null (#counters rules)
               andalso null (#witnessed rules)
            then case inspect direct of
                SOME proof => ([],K proof)
              | NONE => (case cited () of
                             SOME proof => ([],K proof)
                           | NONE => usual ())
            else usual ()
          end
      in
        process_clasimp_bound_args consumer own_budget budget
          (null theorems andalso null (!(callback_bindings ())), runtime)
          factor cs base theorems
      end
    val (goals,validation) =
      sum_reading false own_budget budget ss theorems make goal ctxt
  in (goals,restore_normalized_target target validation) end

(* The call's plain theorems enter the goal as assumptions, so a driver
   that spends them and leaves the caller's goal as it was has changed
   the goal it was given: the call is held to the caller's goal. *)
fun public_bound_using_checked fresh own_budget budget consumer body
      start theorems =
  Tactical.CHANGED_TAC
    (public_bound_using_unchecked fresh own_budget budget consumer body
       start theorems)

fun public_bound_using_budgeted budget =
  public_bound_using_checked (ref 0) false budget

(* A limit met in a side condition, which the simplifier reads as a
   condition it cannot prove, is raised once the call is over, unless the
   call proved its goal all the same. *)
fun public_bound_using_callers budget consumer body start theorems
      goal ctxt =
  searchBudget.with_cutoffs budget (fn refused =>
    let
      fun unless_refused result =
        case refused () of SOME limit => raise limit | NONE => result ()
    in
      (case public_bound_using_budgeted budget consumer body start theorems
              goal ctxt of
           proof as ([], _) => proof
         | answer => unless_refused (fn () => answer))
      handle e as HOL_ERR _ => unless_refused (fn () => raise e)
    end)

fun public_bound_using_then name allocate consumer depth make_body finish
      start arguments =
  failing_when_spent name
    (fn guard => fn goal => fn ctxt =>
       let
         val budget = allocate ()
         fun invoke () =
           let
             val citation_depth = ref (depth ())
             val body = make_body budget
             val input as (_,base) = start ctxt
             fun ordinary observe =
               public_bound_using_checked citation_depth true
               budget consumer
               (fn reading => fn state => (observe state; body reading state))
               (K input) arguments goal ctxt
           in finish budget base arguments goal ctxt ordinary end
       in guard budget invoke end)

(* Only the context's own progress tactics can fold cited predicates.
   Explicit simpsets may have their own solvers and loopers. *)
fun context_base ctxt = (clasetLib.the_claset_of ctxt,clasimp_ss_of ctxt)
fun in_context ctxt = (ClosingCall,context_base ctxt)
fun progress_context ctxt = (ProgressCall,context_base ctxt)
fun explicit mode cs ss _ = (mode,(cs,ss))

(* Use only the first certificate step of linear arithmetic. Even a
   foreign atom_facts sees natural numbers, so do not augment or split.
   On the linear skeleton below, decomposition and direct addition stay
   on the stock carrier. Replay also looks for injections under atoms:
   require their rewrites to start at a constant the skeleton lacks. *)
fun numeric_replay candidate ctxt =
  let
    fun outward ({injection, rewrites, ...} : linarithData.derived_injection) =
      let
        val _ = candidate ()
        val {inj,from_ty,to_ty,...} = injection
        fun rooted th =
          let val left = (candidate (); boolSyntax.lhs (Thm.concl th))
          in is_comb left andalso aconv (rator left) inj end
      in
        is_const inj andalso null (type_vars_in_term inj) andalso
        Type.dom_rng (type_of inj) = (from_ty,to_ty)
        andalso to_ty <> numSyntax.num andalso to_ty <> Type.bool
        andalso not (can Type.dom_rng to_ty) andalso List.all rooted rewrites
      end
  in
    candidate ();
    case linarithData.instance_for numSyntax.num of
        SOME i => Portable.pointer_eq (i, linarithNum.instance) andalso
                  not (traceUtil.enabled
                         (traceUtil.level_of linarithData.tracer ctxt) 1)
                  andalso List.all outward (linarithData.derived_injections ())
      | NONE => false
  end

fun numeric_bound t = numSyntax.is_leq t orelse numSyntax.is_less t

(* Even under a function, normalizing an atom can evaluate an arbitrary
   power at the witness. Name all atoms, variables included, before
   replay. Only numerals, successor, addition and literal scaling remain.
   Specialize the names in the proof, hypotheses included, before
   bringing in any original [arith] theorems. *)
fun bound_prover budget ctxt scan assumptions given =
  let
    val {candidate,application,normalization} = searchBudget.charger budget
    val names = ref Termtab.empty
    val restore = ref []
    fun name t =
      case Termtab.lookup (!names) t of
          SOME v => v
        | NONE =>
            let val v = mk_var ("n" ^ Int.toString (Termtab.size (!names)),
                                numSyntax.num)
            in
              names := Termtab.update (t,v) (!names);
              restore := (v |-> t) :: !restore; v
            end
    fun linear t =
      if numSyntax.is_numeral t then t
      else if numSyntax.is_suc t then mk_comb (rator t,linear (rand t))
      else if numSyntax.is_plus t orelse
              (numSyntax.is_mult t andalso
               (numSyntax.is_numeral (rand t) orelse
                numSyntax.is_numeral (boolSyntax.lhand t))) then binary t
      else name t
    and binary t =
      list_mk_comb (rator (rator t),
                    [linear (boolSyntax.lhand t),linear (rand t)])
    fun skeleton t = (scan t; normalization (); binary t)
    val level = traceUtil.level_of linarithData.tracer ctxt
    val support = HOLset.fromList Term.compare assumptions
    fun usable t = (candidate (); numeric_bound t)
    fun supported th = usable (concl th) andalso
      (searchBudget.charge_many budget searchBudget.Candidate
         (HOLset.numItems (Thm.hypset th));
       HOLset.isSubset (Thm.hypset th,support))
    val facts = List.filter supported given
    val inputs =
      map skeleton (List.filter usable assumptions @ map concl facts)
    val plans = ref Termtab.empty
    (* Normalizing even a single true comparison can evaluate a large
       product at the witness. Don't do it until every condition has a
       match or a certificate. No split or schematic replay is needed. *)
    fun plan t =
      let
        val target = skeleton t
        val certificate = linarithReplay.registered_refutation level budget
          inputs target
        fun replay tac () =
          let
            val _ = application ()
            val (_,proof) = tac (inputs,target) ctxt
            val _ = normalization ()
            val th = proof []
            val _ = normalization ()
          in Thm.INST (!restore) th end
      in
        case linarithSolve.finish certificate of
            NONE => NONE
          | SOME tac =>
              (plans := Termtab.update (t,replay tac) (!plans);
               normalization (); SOME (Thm.ASSUME t))
      end
    (* By now the witness and every conjunct have been reconstructed.
       Replay only the bounds used by that proof. Discharge [arith]
       facts afterwards: one may itself be a bound we could prove. *)
    fun finish proof =
      let
        (* Scan before replay: even a last refused lookup must not
           waste the normalization of all the preceding products. *)
        fun needed (t,rest) =
          if (candidate (); HOLset.member (support,t)) then rest
          else valOf (Termtab.lookup (!plans) t) :: rest
        val work = HOLset.foldl needed [] (Thm.hypset proof)
        val _ = List.app (fn _ => candidate ()) facts
        fun supply make th =
          let val bound = make ()
          in normalization (); Drule.PROVE_HYP bound th end
        fun discharge th result =
          if HOLset.member (Thm.hypset result,concl th) then
            (normalization (); Drule.PROVE_HYP th result)
          else result
      in
        Lib.rev_itlist discharge facts (Lib.rev_itlist supply work proof)
      end
  in (plan,finish) end

(* Simplifying a witness can destroy the common form of two statements.
   Search the unsimplified sequent for one direct logical proof. Each
   existential introduction uses the witness from an elimination with
   the same conjuncts, including multiplicity. No new terms to simplify. *)
fun stated_witness budget cs (asl,w) =
  let
    val candidate = #candidate (searchBudget.charger budget)
    fun enabled kind safe = has_logical_rule candidate cs
      (fn spec => #kind spec = kind andalso #safe spec = safe)
    val intro = enabled clasetRules.Intro
    val elim = enabled clasetRules.Elim true
    val logical = Susp.delay (fn () =>
      intro false clasetSeedTheory.EXISTS_INTRO_THM andalso
      elim clasetSeedTheory.EXISTS_ELIM_THM andalso
      intro true boolTheory.AND_INTRO_THM andalso
      elim clasetSeedTheory.CONJ_ELIM_THM)
    fun fail () = raise ERR "stated_witness" "not a reordered assumption"
    (* Compare below the binders without opening them until replay.
       Give each type a local number. Trying all pairs of conjuncts
       must not repeatedly compare large types of small atoms. *)
    val types = ref (Redblackmap.mkDict Type.compare)
    fun inspect ty =
      (candidate ();
       if Type.is_vartype ty then ()
       else List.app inspect (#Args (Type.dest_thy_typeid ty)))
    fun number ty =
      case Redblackmap.peek (!types,ty) of
          SOME n => n
        | NONE =>
            let val n = Redblackmap.numItems (!types)
            in
              inspect ty;
              types := Redblackmap.insert (!types,ty,n);
              n
            end
    datatype shape = Name of int * term | Index of int
                   | Abs of int * term * shape | App of shape * shape
    fun shape visit = raw_fold
      {atom = fn _ => fn t => (visit (); Name (number (type_of t),t)),
       bv = fn _ => fn i => (visit (); Index i),
       comb = fn _ => fn f => fn x => App (f,x),
       abs = fn _ => fn v => fn b => Abs (number (type_of v),v,b)} 0
    fun bind pair bound =
      if clasetNorm.bound_as_variable then pair::bound else bound
    fun same_var [] t u = fst (dest_var t) = fst (dest_var u)
      | same_var ((v,w)::bound) t u =
          if aconv t v then aconv u w
          else not (aconv u w) andalso same_var bound t u
    fun same bound (Name (s,t)) (Name (r,u)) =
          s = r andalso
          (if is_var t then is_var u andalso same_var bound t u
           else is_const u andalso same_const t u)
      | same _ (Index i) (Index j) = i = j
      | same bound (Abs (s,v,b)) (Abs (t,w,c)) =
          s = t andalso same (bind (v,w) bound) b c
      | same bound (App (f,x)) (App (g,y)) =
          same bound f g andalso same bound x y
      | same _ _ _ = false
    (* A sibling may have very few atoms but large types. Admit their
       comparison on the same terms as the two existential bodies. *)
    fun alike t u =
      Portable.pointer_eq (t,u) orelse
      same [] (shape candidate t) (shape candidate u)
    fun parts (t as App (App (Name (_,c),l),r)) rest =
          if is_const c andalso same_const c boolSyntax.conjunction
          then parts l (parts r rest)
          else t::rest
      | parts t rest = t::rest
    fun conjuncts (Abs (ty,v,b)) = (ty,v,parts b [])
      | conjuncts _ = fail ()
    fun take bound (p,q::qs) =
          (candidate ();
           if same bound p q then qs else q::take bound (p,qs))
      | take _ (_,[]) = fail ()
    (* Inspect the target once. A candidate covers a pair of atoms,
       one from the target and one from the sources. The credit is
       shared by all sources, not renewed on a failed comparison. *)
    fun paired t =
      let
        val n = ref 0
        fun next () = if !n = 0 then candidate () else n := !n - 1
        val (s,v,ps) = conjuncts
          (shape (fn () => (candidate (); n := !n + 1)) (rand t))
        val _ = case ps of _::_::_ => () | _ => fail ()
        fun matches a =
          let val (u,w,qs) = conjuncts (shape next (rand a))
          in s = u andalso null (List.foldl (take (bind (v,w) [])) qs ps) end
      in (!n,matches) end
    fun apply f (n,make) = (n+1,fn () => f (make ()))
    fun sources t make rest =
      (candidate ();
       if boolSyntax.is_conj t then
         let
           val (l,r) = boolSyntax.dest_conj t
         in sources l (apply Thm.CONJUNCT1 make)
              (sources r (apply Thm.CONJUNCT2 make) rest) end
       else (t,make)::rest)
    fun assumed (t,rest) = sources t (1,fn () => ASSUME t) rest
    fun witness sources t =
      let
        val _ = if Susp.force logical then () else fail ()
        val (width,matches) = paired t
        fun prove (a,(n,make)) =
          let
            (* Charge the substitution by width as well as both binder
               operations, AC replay, lifting and EQ_MP. *)
            fun replay () =
              let
                val (x,b) = boolSyntax.dest_exists t
                val body = Term.beta_conv (mk_comb (rand a,x))
                val eq = Drule.CONJUNCTS_AC (body,b)
              in EQ_MP (Drule.EXISTS_EQ x eq) (make ()) end
          in
            candidate ();
            if boolSyntax.is_exists a andalso matches a
            then SOME (n+5+width,replay)
            else NONE
          end handle HOL_ERR _ => NONE
      in
        case Lib.get_first prove sources of SOME th => th | NONE => fail ()
      end
    val used = ref false
    fun close sources t =
      (candidate ();
       if boolSyntax.is_exists t andalso not (null sources) then
         let val proof = witness sources t in used := true; proof end
       else if boolSyntax.is_imp_only t then
         let val (a,r) = boolSyntax.dest_imp_only t
             val rhs = close (assumed (a,sources)) r
         in apply (Thm.DISCH a) rhs end
       else if boolSyntax.is_conj t then
         let val (l,r) = boolSyntax.dest_conj t
             val (n,left) = close sources l and (m,right) = close sources r
         in (n+m+1,fn () => Thm.CONJ (left ()) (right ())) end
       else if boolSyntax.is_disj t andalso
               intro true clasetSeedTheory.DISJ_CINTRO_THM then
         let
           val seen = !used
           val (l,r) = boolSyntax.dest_disj t
         in
           apply (fn th => Thm.DISJ1 th r) (close sources l)
           handle HOL_ERR _ =>
             (used := seen; apply (Thm.DISJ2 l) (close sources r))
         end
       else if aconv t boolSyntax.T andalso intro true boolTheory.TRUTH then
         (1,fn () => boolTheory.TRUTH)
       else if boolSyntax.is_eq t andalso intro true boolTheory.EQ_REFL
               andalso alike (boolSyntax.lhand t) (rand t) then
         (1,fn () => Thm.REFL (rand t))
       else case List.find (fn (u,_) => (candidate (); alike t u)) sources of
           SOME (_,proof) => proof
         | NONE => fail ())
    fun needed t =
      (candidate ();
       boolSyntax.is_exists t orelse
       (boolSyntax.is_imp_only t andalso needed (rand t)) orelse
       ((boolSyntax.is_conj t orelse boolSyntax.is_disj t) andalso
        (needed (boolSyntax.lhand t) orelse needed (rand t))))
    fun gather [] rest = List.foldl assumed [] rest
      | gather (h::hs) rest = (candidate (); gather hs (h::rest))
  in
    if not (needed w) then fail ()
    else let val plan = close (gather asl []) w
         in if !used then plan else fail () end
  end

(* Search can simplify a conjunct away using its neighbour, leaving
   the two bodies of an existential permutation different. After a
   failed search the original goal is still available. Spend at most
   one goal's share of the remaining simplification work, counting both
   the scan and the logical replay against that share. *)
fun search_witness ({left,original,...} : whole_budgets) cs ss
      (goal as (asl,w)) ctxt =
  if !left <= 0 orelse
     not (case original of
              SOME {input=(given,target),scanned,...} =>
                !scanned andalso Portable.pointer_eq (target,w) andalso
                Portable.pointer_eq (given,asl)
            | NONE => false) orelse
     not (private_trial cs ss ctxt) orelse
     simpset_counts_uses ss then Tactical.NO_TAC goal ctxt
  else
    let
      val room = Int.min (goal_allowance,!left)
      val budget = searchBudget.create
        {candidates=SOME room, applications=NONE, normalization=NONE}
      fun spent () =
        let val {candidates,applications,...} = searchBudget.usage budget
        in candidates + applications end
      fun trial () =
        let
          val (units,proof) = stated_witness budget cs goal
          val _ = searchBudget.with_at_most budget searchBudget.Application
                    (room - spent ())
                    (searchBudget.charge_many budget searchBudget.Application)
                    units
        in ([],K (proof ())) end
    in
      Portable.finally (fn () => left := !left - spent ())
        (searchBudget.on_refusal budget (fn _ => Tactical.NO_TAC goal ctxt))
        trial
    end

(* An assumption can name the witness needed for an earlier bound. Try
   CLARSIMP's matcher on the one goal left by all ordinary readings. The
   allowance comes out of the invocation's remainder. Unlike [left_with],
   even after meeting a growing rewrite, a refusal here must never cause
   the invocation to restart: the original answer is already complete. *)
fun finish_bounds depth budget (cs,ss) arguments ctxt
      (answer as (goals,validate)) =
  let
    val {candidate,application,normalization} = searchBudget.charger budget
    fun scan t = ignore (gen_find_term (fn _ => (candidate (); NONE)) t)
    (* Do not reinstate either introduction if the caller removed it. *)
    val enabled = has_logical_rule candidate cs
      (fn spec => #kind spec = clasetRules.Intro)
    fun trial (goal as (asl,w)) () =
      let
        val _ = normalization ()
        val _ = candidate ()
        val _ = if private_trial cs ss ctxt andalso
                   enabled clasetSeedTheory.EXISTS_INTRO_THM andalso
                   enabled boolTheory.AND_INTRO_THM andalso
                   numeric_replay candidate ctxt then ()
                else raise ERR "finish_bounds" "not a private numeric trial"
        fun count () = #candidates (searchBudget.usage budget)
        val start = count ()
        val binders = ref 0 and conjunctions = ref 0
        fun visit (_,t) =
          (candidate ();
           if same_const t boolSyntax.existential then binders := !binders + 1
           else if same_const t boolSyntax.conjunction then
             conjunctions := !conjunctions + 1
           else ();
           NONE)
        val _ = ignore (gen_find_term visit w)
        val size = count () - start
        val _ = List.app scan asl
        val total = count () - start
        (* Reserve the repeated walks before opening binders or running
           pull_existentials. Each inner existential can cross every
           conjunction. Ordering the conditions can compare every pair
           under the growing list of known names. *)
        val reserve = searchBudget.charge_many budget searchBudget.Candidate
        val _ = reserve (size * !binders)
        val _ = reserve (!conjunctions * !conjunctions * !binders)
        val (prefix,body) = boolSyntax.strip_exists w
        val _ = reserve (size * (!binders - length prefix) * !conjunctions)
        val _ = if boolSyntax.is_conj body andalso
                   List.exists numeric_bound (boolSyntax.strip_conj body)
                then () else raise ERR "finish_bounds" "no bound"
        (* The matcher's free_varsl uses repeated insertion. *)
        val _ = HOLset.app (fn _ => reserve total)
          (Term.FVL (w::asl) Term.empty_tmset)
        (* Read the facts from this simpset, never by constructing
           or consulting the ambient one in an explicit call. *)
        fun installed reducer =
          (candidate (); linarithLib.reducer_facts reducer)
        val _ = candidate ()
        val procs = #dprocs (simpLib.traversedata_for_ss ss)
        val given =
          case Lib.get_first installed procs of
              SOME facts => facts
            | NONE => raise ERR "finish_bounds" "no arithmetic procedure"
        val (prove,finish) = bound_prover budget ctxt scan asl given
        val _ = List.app (fn _ => application ()) asl
        val (_,proof) = witnessed_by_assumptions budget
          {provable=numeric_bound,prove=prove} goal
        val _ = normalization ()
        val theorem = finish (proof [])
      in ([],fn _ => validate [theorem]) end
  in
    case goals of
        [g as (_::_,w)] =>
          if depth > 0 andalso null arguments andalso is_comb w andalso
             same_const (rator w) boolSyntax.existential then
            let val result = outcome budget (fn () =>
                  witnessed_allowance budget witnessed_share witnessed_share
                    (searchBudget.with_at_most budget searchBudget.Application
                       witnessed_share (trial g)))
            in if proved result then answer_of result else answer end
          else answer
      | _ => answer
  end

(* This is one root conversion, paid at the normal root slot.  Unlike
   the function-equation conversion it has to wait until the unsolved
   sequent has been through the ordinary simplifier and search.  Charge
   all the logical steps of its replay in advance. *)
fun auto_answer depth budget (base as (cs,ss)) arguments (goal as (_,w))
      ctxt ordinary =
  let
    fun run observe =
      finish_bounds depth budget base arguments ctxt (ordinary observe)
    fun trial () =
      let val (units,proof) = stated_witness budget cs goal
      in
        searchBudget.charge_many budget searchBudget.Application units;
        ([],K (proof ()))
      end
  in
    if depth <= 0 orelse not (null arguments) orelse
       not (boolSyntax.is_exists w orelse boolSyntax.is_imp_only w orelse
            boolSyntax.is_conj w orelse boolSyntax.is_disj w) orelse
       not (null (!(callback_bindings ()))) orelse
       isSome (clasetLib.reading_budget ctxt)
    then if null arguments then run ignore
         else with_final_rewrite
           (isolated_argument (fn () => depth > 0 andalso
              not (clasetLib.has_wrappers cs)) goal arguments)
           true budget ss goal ctxt run
    else
      let
        val paid = ref false and scanned = ref false
        fun install (BoundSimplification {root,...}) =
          root := SOME {input=goal,paid=paid,scanned=scanned}
        val answer as (goals,_) = run install
      in
        if null goals orelse not (!paid andalso !scanned) orelse
           not (private_trial cs ss ctxt) orelse simpset_counts_uses ss
        then answer
        else
          let val result = outcome budget (fn () =>
                witnessed_allowance budget witnessed_share 0
                  (searchBudget.with_at_most budget searchBudget.Application
                     witnessed_share trial))
          in if proved result then answer_of result else answer end
      end
  end

(* Only inspect an abstraction if it spells out an atomic predicate
   from the conclusion of a citation. Compare with a small exemplar:
   opening an arbitrary body can force suspended substitutions before
   a traversal has a chance to poll its budget. *)
fun scan_cited candidate inputs =
  let
    val scan = scan_rigid candidate
    fun matches t rule =
      let val _ = candidate ()
          val q = rand rule
      in
        is_comb q andalso
        let val p = rator q
        in
          (is_const p orelse is_var p) andalso
          let
            val _ = scan p
            val x = mk_var ("x", #1 (dom_rng (type_of p)))
            val _ = scan x
            val _ = candidate ()
          in aconv t (mk_abs (x,mk_comb (p,x))) end
        end
      end
    fun check t =
      if List.exists (matches t) inputs then ()
      else raise ERR "scan_cited" "unknown abstraction"
  in scan_applications candidate check end

fun citation_offsets candidate history =
  active_conversions candidate history successor_ss offset_rules

(* Only an early trial can still cut the hypotheses of marked rules.
   Check the resulting proof against the actual branch before reusing it. *)
fun solve_siblings support limit (cs,ss,pieces,facts) (gs,v) ctxt =
  let
    val {candidate,application,normalization} = searchBudget.charger limit
    val scan = scan_rigid candidate
    val history = #history (traversal_flags ss)
    val _ = if own_pieces candidate history pieces then ()
            else raise ERR "solve_siblings" "prepared rewrites"
    val given = if isSome support then
                  Context.Data.get clasetLib.assumed_hypotheses ctxt
                else []
    val path = intro_paths limit cs given ctxt
    val offsets = Susp.delay (fn () => citation_offsets candidate history)
    fun offset conv t =
      (candidate ();
       if has_offset t then (application (); normalization (); conv t)
       else raise Conv.UNCHANGED)
    fun premise fact =
      let
        val _ = candidate ()
        val th = #theorem (clasetFacts.literal_view fact)
        val w = concl th
      in
        if HOLset.isEmpty (Thm.hypset th) andalso boolSyntax.is_imp_only w
        then
          (scan w;
           if has_application has_offset w then
             case Susp.force offsets of
                 [] => th
               | rules =>
                   let val step = offset (Conv.FIRST_CONV (map #2 rules))
                   in
                     normalization (); Conv.CONV_RULE (Conv.DEPTH_CONV step) th
                   end
           else th)
        else raise ERR "solve_siblings" "not a closed implication"
      end
    val rules = map premise facts
    val inputs = map concl rules
    fun discharge (th,result) =
      (candidate ();
       if HOLset.member (Thm.hypset result,concl th) then
         (application (); normalization (); Drule.PROVE_HYP th result)
       else result)
    val answers = ref Termtab.empty
    val inspect = scan_cited candidate inputs
    (* Bound comparisons before testing for a repeated question and
       saving the list as a key for another reading. *)
    fun same w (asl,t) =
      (candidate (); List.app scan asl; inspect t; aconv w t)
    val _ = case (support,gs) of
        (SOME _,(_,w)::_) =>
          if List.all (same w) gs then ()
          else raise ERR "solve_siblings" "different questions"
      | _ => ()
    fun prove (asl,w) =
      let
        val eligible = ((List.app scan asl; inspect w; true)
                        handle HOL_ERR _ => false)
        fun try () =
          case (List.app (fn _ => candidate ()) inputs;
                path (inputs @ asl,w)) of
              NONE => NONE
            | SOME th =>
                let
                  val raw = List.foldl discharge th rules
                  val proof = case support of
                      NONE => raw
                    | SOME cut =>
                        let val (_,validate) = cut (fn _ => fn _ => ([],K raw))
                                                (asl,w) ctxt
                        in validate [] end
                in
                  if supported candidate [] asl proof then
                    (answers := Termtab.update (w,proof) (!answers);
                     SOME proof)
                  else NONE
                end
      in
        if not eligible then NONE
        else case Termtab.lookup (!answers) w of
            SOME th => if supported candidate [] asl th then SOME th
                       else try ()
          | NONE => try ()
      end
    (* A growing path on one branch must not take the whole trial. *)
    val _ = List.app (fn _ => candidate ()) gs
    fun close g _ =
      let
        val left = valOf (searchBudget.remaining limit searchBudget.Candidate)
        fun attempt () = searchBudget.with_at_most limit
          searchBudget.Candidate (left div 2) prove g
      in
        case searchBudget.on_refusal limit (K NONE) attempt of
            SOME th => ([],K th)
          | NONE => Tactical.ALL_TAC g ctxt
      end
    val (next,finish) = Tactical.ALLGOALS close gs ctxt
  in (next,v o finish) end

(* Before repeating the search with transported facts, ask for their
   ground antecedents. A proved answer can reach a transported Dest
   through the ordinary forward net. No assumption becomes a rule. *)
fun via_sources budget cs ss pieces views goal ctxt =
  let
    val {candidate,...} = searchBudget.charger budget
    fun miss () = raise ERR "via_sources" "no proof by matching"
    val _ = if own_pieces candidate (#history (traversal_flags ss)) pieces
            then () else miss ()
    fun source ({theorem,source,...}:clasetFacts.view) =
      let
        val _ = candidate ()
        val _ = if HOLset.isEmpty (Thm.hypset theorem) andalso
                   boolSyntax.is_imp_only (concl source) then () else miss ()
        val w = concl theorem
        val (p,_) = boolSyntax.dest_imp_only w
        val _ = scan_rigid candidate w
      in
        if null (free_vars p) andalso null (type_vars_in_term p)
        then SOME (p,w) else NONE
      end handle HOL_ERR _ => NONE
    val inputs = List.mapPartial source views
    val _ = if null inputs then miss () else ()
    val _ = List.app (scan_rigid candidate) (fst goal)
    val _ = scan_cited candidate (map #2 inputs) (snd goal)
    fun put ((p,_),s) = (candidate (); Termtab.insert_set p s)
    val sources = List.foldl put Termtab.empty inputs
  in
    case intro_paths_from sources budget cs [] ctxt goal of
        SOME th => if supported candidate [] (fst goal) th then ([],K th)
                   else miss ()
      | NONE => miss ()
  end

(* A membership rule names a witness for [?s. a IN s /\ ...].
   Specialize the written rule before simplifying away the set. Only
   the other conjunct needs the membership conversion, at a parameter
   independent of the example. *)
fun member_witness budget cs ss argument (asl,w) =
  let
    open boolSyntax
    val {candidate,application,normalization} = searchBudget.charger budget
    val reserve = searchBudget.charge_many budget searchBudget.Candidate
    fun infer f x = (application (); normalization (); f x)
    val visit = clasetNorm.visit_suspended
      {node=candidate, inference=fn () => (application (); normalization ()),
       binder=fn ty => ignore (specialization_scan candidate reserve []
                                 (mk_var ("f",ty)))}
    fun inspect t = (visit t; specialization_scan candidate reserve [] t)
    fun miss () = raise ERR "member_witness" "no guarded membership"
    fun require b = if b then () else miss ()
    fun same a b = (candidate (); aconv a b)
    val _ = inspect w
    val _ = inspect (concl argument)
    fun closed th = HOLset.isEmpty (Thm.hypset th) andalso
      (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
    val (given,target,finish) =
      if is_imp_only w then
        let val (a,b) = dest_imp_only w in (a::asl,b,infer (DISCH a)) end
      else (asl,w,I)
    val (s,body) = dest_exists target
    val (example,property) = dest_conj body
    val (a,set) = pred_setSyntax.dest_in example
    val _ = require ((is_var a orelse is_const a) andalso same set s)
    val (z,q) = dest_forall property
    val (p,r) = dest_imp_only q
    val (item,collection) = pred_setSyntax.dest_in p
    val _ = require (same item z andalso same collection s andalso
                     not (free_in s r))
    val _ = candidate ()
    val (backwards,safe,rule) =
      case infer clasetLib.destIntro argument of
          SOME th => (false,false,th)
        | NONE =>
            (case infer clasetLib.destDest argument of
                 SOME th => (true,false,th)
               | NONE => (case infer clasetLib.destSIntro argument of
                              SOME th => (false,true,th) | NONE => miss ()))
    val _ = require (closed rule)
    val _ = inspect (concl rule)
    val _ = require (null (free_vars (concl rule)))
    val law = infer (SPEC a) rule
    val (l,h) = dest_imp_only (concl law)
    val (guard,m) = if backwards then (dest_neg h,dest_neg l) else (l,h)
    val (x,b) = pred_setSyntax.dest_in m
    val _ = require (same x a andalso null (free_vars b))
    val (v,test) = case dest_builder b of SOME pair => pair | NONE => miss ()
    fun atom t =
      let val (head,args) = strip_comb t
      in is_const head andalso not (null args) andalso List.all (same v) args
      end
    val (left,right) = dest_conj test
    val _ = require (atom left andalso atom right)
    val _ = require (in_branch candidate given guard)
    val _ = require (own_pieces candidate (#history (traversal_flags ss)) [])
    val _ = reserve (clasetLib.rule_count cs)
    val rules = clasetLib.rules_of cs
    fun active kind safe th =
      let fun accepts (spec:clasetLib.rulespec,(_,other)) =
            (candidate (); #kind spec = kind andalso #safe spec = safe andalso
             HOLset.isEmpty (Thm.hypset other) andalso
             same (concl other) (concl th))
      in require (List.exists accepts rules) end
    val _ = active (if backwards then clasetRules.Dest else clasetRules.Intro)
              safe rule
    val _ = active clasetRules.Intro false clasetSeedTheory.EXISTS_INTRO_THM
    val _ = active clasetRules.Intro true boolTheory.AND_INTRO_THM
    val _ = active clasetRules.Elim true clasetSeedTheory.CONJ_ELIM_THM
    (* Use the actual application equation, not the name or key of a
       conversion. Restore its membership spelling for SET_SPEC_CONV. *)
    fun source handle' =
      let
        val _ = candidate ()
        val th = #2 (simpLib.source_rewrite handle')
        val (set,v) = dest_comb (lhs (concl th))
        val (head,f) = dest_comb set
        val _ = require (same_const head pred_setSyntax.gspec_tm andalso
                         is_var f andalso is_var v andalso closed th)
        val _ = inspect (concl th)
        val apply = infer (fn xs => Drule.ISPECL xs
                              pred_setTheory.SPECIFICATION) [set,v]
        val eq = infer (TRANS apply) th
        val statement = infer (GEN f) (infer (GEN v) eq)
      in if same (concl statement) (concl pred_setTheory.GSPECIFICATION)
         then SOME statement else NONE end
      handle HOL_ERR _ => NONE
    val spec = case Lib.get_first source (simpLib.rewrite_source_handles ss) of
                   SOME th => th | NONE => miss ()
    val premise = infer ASSUME guard
    val first = if not backwards then infer (MP law) premise
      else let val denied = infer (MP law) (infer ASSUME l)
               val absurd = infer (MP (infer NOT_ELIM denied)) premise
           in infer (CCONTR m) absurd end
    val member = subst [s |-> b] p
    val eq = infer (fn t => PGspec.SET_SPEC_CONV spec t) member
    val both = infer (EQ_MP eq) (infer ASSUME member)
    val part = if same (fst (dest_conj (concl both))) r then CONJUNCT1
               else CONJUNCT2
    val proof = infer part both
    val _ = require (same (concl proof) r)
    val second = infer (GEN z) (infer (DISCH member) proof)
    val answer = finish (infer (EXISTS (target,b)) (infer (CONJ first) second))
    val _ = require (same (concl answer) w andalso
                     local_support candidate asl answer)
  in ([],K answer) end

fun auto_depth name bounds start arguments goal ctxt =
  let
    (* Keep the invocation's own declarations and literal facts, not
       views prepared under the assumptions of a closing branch. *)
    val saved = ref NONE
    fun prepare budget =
      let
        (* Growth can restart the invocation on a fresh account. *)
        val _ = saved := NONE
        val tried = ref false
        val cached = ref NONE
        val limit = searchBudget.child budget
          {candidates=SOME witnessed_share, applications=SOME witnessed_share,
           normalization=SOME witnessed_share}
        val {candidate,...} = searchBudget.charger limit
        fun early room make_support (gs as (_,w)::_::_) c =
              let
                fun skip () = untouched gs c
                fun trial input =
                  let
                    val _ = tried := true
                    val rest = !room
                    val restore = searchBudget.checkpoint budget
                    val undo = searchBudget.checkpoint limit
                    fun miss () = (undo (); restore (); room := rest; skip ())
                    fun run () =
                      let
                        (* A miss must not prime the ordinary discharger's
                           declaration indices at the trial's expense. *)
                        val cut = make_support () budget
                        val result as (left,_) =
                          solve_siblings (SOME cut) limit input (gs,I) c
                      in
                        (* With external hypotheses a different search
                           order can use them in another branch. Only
                           commit such trials on a complete proof. *)
                        case left of
                            [] => result
                          | [_] =>
                              if null (Context.Data.get
                                         clasetLib.assumed_hypotheses c)
                              then (cached := SOME (gs,result); result)
                              else miss ()
                          | _ => miss ()
                      end handle HOL_ERR _ => miss ()
                  in searchBudget.on_cutoff limit (fn _ => miss ()) run end
                fun same (x,y) = (candidate (); boolSyntax.goal_eq x y)
              in
                case (!cached,!saved) of
                    (SOME (original,result),_) =>
                      searchBudget.on_cutoff limit (fn _ => skip ())
                        (fn () => if ListPair.allEq same (original,gs)
                                  then result else skip ())
                  | (NONE,SOME (input,_)) =>
                      if !tried orelse #depth bounds <= 0 orelse
                         #blast bounds <= 0 orelse
                         isSome (clasetLib.reading_budget c) orelse
                         not (is_comb w andalso is_const (rator w) andalso
                              same_const (rator w) boolSyntax.existential)
                      then skip () else trial input
                  | _ => skip ()
              end
          | early _ _ gs c = untouched gs c
        (* Give back the child's debits before its parent's. A proof
           built with refunded work must not outlive the raw pass. *)
        fun mark () =
          let
            val undo = searchBudget.checkpoint limit
            val attempted = !tried and prior = !cached
          in fn () => (undo (); tried := attempted; cached := prior) end
        val fresh = ref true
        val body = auto_body_with (fn room => (early room,mark))
                     false bounds budget
        fun act (reading as {closing,facts,views}) state cs =
          let
            val BoundSimplification {rules=SuppliedRuleBinding data,initial,
              own_budget,checkpoint,familiar,...} = state
          in
            if isSome closing orelse (null facts andalso null arguments)
               orelse not own_budget orelse not familiar orelse
               not (isSome checkpoint) orelse
               not (null (#controls data) andalso null (#witnessed data)
                    andalso null (#counters data)) orelse
               in_simplification () orelse not (private_trial cs initial ctxt)
            then body reading state cs
            else if null facts then
              (case arguments of
                   [arg] => (fn g as (_,w) => fn c =>
                     let fun next () = body reading state cs g c
                         fun ready () = !fresh andalso #depth bounds >= 2
                           andalso #blast bounds > 0 andalso null views
                           andalso null (#pieces data) andalso
                           (boolSyntax.is_exists w orelse
                            boolSyntax.is_imp_only w andalso
                            boolSyntax.is_exists (rand w)) andalso
                           null (Context.Data.get
                             clasetLib.assumed_hypotheses c)
                     in
                       if not (ready ()) then next ()
                       else (fresh := false;
                         try_proof (valOf checkpoint)
                           (searchBudget.with_at_most budget
                              searchBudget.Application witnessed_share
                              (fn () => member_witness budget cs initial
                                 arg g)) next)
                     end)
                 | _ => body reading state cs)
            else
              (if isSome (!saved) then ()
               else saved := SOME ((cs,initial,#pieces data,facts),limit);
               fn g => fn c =>
                 let fun next () = body reading state cs g c
                 in
                   if null views orelse #depth bounds <= 0 orelse
                      #blast bounds <= 0 orelse
                      isSome (clasetLib.reading_budget c) then next ()
                   else try_proof (valOf checkpoint)
                     (searchBudget.with_at_most budget
                        searchBudget.Application witnessed_share
                        (fn () => via_sources budget cs initial
                           (#pieces data) views g c)) next
                 end)
          end
      in act end
    fun finish budget base args original context ordinary =
      let val answer = auto_answer (#depth bounds) budget base args original
                         context ordinary
      in
        case (answer,!saved) of
            ((_::_::_,_),SOME (input,limit)) =>
              if #depth bounds > 0 andalso #blast bounds > 0 then
                searchBudget.on_cutoff limit (K answer)
                  (fn () => solve_siblings NONE limit input answer context
                            handle HOL_ERR _ => answer)
              else answer
          | _ => answer
      end
  in
    public_bound_using_then name normalization_budget clasetLib.SearchFacts
      (K 0) prepare finish start arguments goal ctxt
  end

fun cs_auto name close_only bounds cs ss =
  let
    val tactic = failing_when_spent name
      (CS_of_budget_then (auto_answer (#depth bounds)) normalization_budget
         false (auto_body close_only bounds) cs ss)
  in if close_only then must_close name tactic else tactic end

val CS_AUTO_TAC = cs_auto "CS_AUTO_TAC" false
val CS_AUTO_CLOSE_TAC = cs_auto "CS_AUTO_CLOSE_TAC" true

fun force name =
  public_bound_using_then name force_budget clasetLib.SearchFacts
    (fn () => #classical_depth (checked_schedule name))
    (force_readings "FORCE_TAC" {own_budget = true}) keep_answer

fun search name engine start arguments =
  searching_in_turns name
    (fn (smaller,offer) => fn budget =>
       let
         (* One backward reading for the call, not one per turn. *)
         val citation_depth = ref 4
         fun run turns (reading as {closing=_,facts,views=_}) =
           let
             (* The binder trial cannot discharge inserted facts from
                outside the interpretation of the arguments. *)
             fun independent trial =
               if null facts then offer trial else ()
           in
             search_readings (smaller,independent) budget name (engine turns)
               reading
           end
       in
         fn turns => public_bound_using_checked citation_depth true budget
           clasetLib.SearchFacts (run turns) start arguments
       end)

(* An inserted copy of a witnessed fact can spend the counted rewrites
   needed on the conclusion. Try the conclusion first with just those
   rewrites, using their installed bounds. No conversions, solvers or
   witnesses of the ordinary reading run in this trial. *)
fun counted_conclusion budget ss (SuppliedRuleBinding data) w ctxt =
  let
    val {candidate,normalization,...} = searchBudget.charger budget
    fun require b =
      if b then () else raise ERR "counted_conclusion" "not isolated"
    val (_,inspect) = witnessed_descent candidate ss (#pieces data)
    val guard = boolSyntax.lhs (concl clasetMarkerTheory.OffTrial_def)
    fun source origin =
      let
        val _ = candidate ()
        val th = #2 (simpLib.source_rewrite origin)
        val (p,eq) = boolSyntax.dest_imp_only (concl th)
        val _ = require (is_const p andalso aconv p guard andalso
                         HOLset.isEmpty (Thm.hypset th))
        val (l,r) = boolSyntax.dest_eq eq
      in inspect l; inspect r; normalization () end
    fun rule (th,sources) =
      (candidate (); require (is_bounded th); List.app source sources)
    val _ = inspect w
    val _ = List.app rule (#rules data)
    val plain = simpLib.++ (simpLib.empty_ss,off_trial_ss)
    val plain = case #cond_depth (simpLib.traverseconfig_for_ss ss) of
        NONE => plain
      | SOME n => simpLib.set_cond_depth n plain
    val rules = simpLib.install_rewrite_bundle (#bundle data) [] plain
    val simplify = simpLib.GEN_SIMP_TAC_CHILD_FIRST
      (Traverse.charge_only normalization) {safe=true} rules []
  in Tactical.THEN (simplify,Tactic.REFL_TAC) ([],w) ctxt end

fun clarsimp_readings budget =
  let
    val first = ref true
    val ordinary = deferred_bound_driver (clarsimp_bound budget)
    fun run reading
          (state as BoundSimplification
             {rules=rules as SuppliedRuleBinding data,initial,checkpoint,
              familiar,...}) cs goal ctxt =
      let
        fun next () = ordinary reading state cs goal ctxt
        fun trial () = with_own_trials (fn () =>
          counted_conclusion budget initial rules (snd goal) ctxt)
      in
        if not (!first) then next ()
        else
          (first := false;
           case checkpoint of
               SOME saved =>
                 if familiar andalso null (#controls data) andalso
                    not (null (#witnessed data)) andalso
                    not (null (#counters data)) andalso
                    boolSyntax.is_eq (snd goal) andalso
                    not (in_simplification ()) andalso
                    private_trial cs initial ctxt
                 then try_proof saved trial next else next ()
             | NONE => next ())
      end
  in run end

fun clarsimp name =
  public_bound_using_then name normalization_budget clasetLib.SafeFacts
    (K 0) clarsimp_readings
    (fn budget => fn (cs,ss) => fn args => fn goal => fn ctxt => fn run =>
       case isolated_argument (fn () => not (clasetLib.has_wrappers cs))
                              goal args of
           NONE => run ignore
         | arg => with_final_rewrite arg true budget ss goal ctxt run)

fun CS_AUTO_USING_TAC bounds cs ss =
  auto_depth "CS_AUTO_USING_TAC" bounds (explicit ExplicitProgress cs ss)
fun CS_FORCE_USING_TAC cs ss =
  force "CS_FORCE_USING_TAC" (explicit ClosingCall cs ss)
fun CS_FASTFORCE_USING_TAC cs ss =
  search "CS_FASTFORCE_USING_TAC" fast_search (explicit ClosingCall cs ss)
fun CS_SLOWSIMP_USING_TAC cs ss =
  search "CS_SLOWSIMP_USING_TAC" slow_search (explicit ClosingCall cs ss)
fun CS_BESTSIMP_USING_TAC cs ss =
  search "CS_BESTSIMP_USING_TAC" best_search (explicit ClosingCall cs ss)
fun CS_CLARSIMP_USING_TAC cs ss =
  clarsimp "CS_CLARSIMP_USING_TAC" (explicit ExplicitProgress cs ss)

fun AUTO_DEPTH_TAC bounds = auto_depth "AUTO_DEPTH_TAC" bounds progress_context

fun AUTO_TAC theorems =
  auto_depth "AUTO_TAC" {blast=4,depth=2} progress_context theorems

fun FORCE_TAC theorems = force "FORCE_TAC" in_context theorems

fun FORCE_TAC_BUDGETED budget theorems goal ctxt =
  public_bound_using_callers budget clasetLib.SearchFacts
    (force_readings "FORCE_TAC" {own_budget = false} budget)
    in_context theorems goal ctxt

val FASTFORCE_TAC = search "FASTFORCE_TAC" fast_search in_context
val SLOWSIMP_TAC = search "SLOWSIMP_TAC" slow_search in_context
val BESTSIMP_TAC = search "BESTSIMP_TAC" best_search in_context
val CLARSIMP_TAC = clarsimp "CLARSIMP_TAC" progress_context

fun CLARSIMP_TAC_BUDGETED budget =
  public_bound_using_callers budget clasetLib.SafeFacts
    (deferred_bound_driver (clarsimp_bound budget)) in_context

end
