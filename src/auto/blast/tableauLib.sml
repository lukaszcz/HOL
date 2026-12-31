structure tableauLib :> tableauLib =
struct

open Abbrev HolKernel

type proof = blastSearch.proof
type branch = blastSearch.branch
type try_result =
  {fullTrace : branch list list,
   result : proof option}

val depth_limit = blastSearch.depth_limit

(* The safe elimination rules the tableau engine needs to decompose a
   negated implication or a negated universal.  Both have one minor
   premise, so they have equal weight and merging replays them in
   declaration order. *)
val blast_selims =
  clasetLib.add_selims
    [("blast_not_imp", clasetSeedTheory.NOT_IMP_CELIM_THM),
     ("blast_not_forall", clasetSeedTheory.NOT_FORALL_CELIM_THM)]
    clasetLib.empty_cs

(* The rules declared [notableau]: they stay in the claset, for the
   classical tactics, but are not offered to the tableau. *)
val notableau_data =
  thmTable.register
    {settype = "notableau", initial_value = Symtab.empty,
     apply_delta = thmTable.apply_delta,
     apply_to_global = thmTable.apply_delta}

(* The claset the tableau searches: the given one with the elimination
   rules above, and without the rules declared [notableau].  It is made
   once for each claset and declaration table: a search asked of several
   goals, as clasimp's tableau stage is, hands the same claset in again. *)
val tableau_claset_of =
  memoUtil.per_thread_function (fn () =>
    memoUtil.keyed_memo
      (fn (cs, hidden) => fn (cs', hidden') =>
         Portable.pointer_eq (cs, cs') andalso
         Portable.pointer_eq (hidden, hidden'))
      (fn (cs, hidden) =>
         Symtab.fold
           (fn (name, theorem) => clasetLib.remove_declaration name theorem)
           hidden
           (clasetLib.merge_cs (cs, blast_selims))))

(* A claset the search is given: the tableau's, made already, or one the
   tableau's is made from. *)
datatype given = Ready of clasetLib.claset | Given of clasetLib.claset

fun tableau_claset ctxt (Ready cs) = cs
  | tableau_claset ctxt (Given cs) =
      tableau_claset_of (cs, #get_global_value_of notableau_data ctxt)

(* A tactic given facts searches its claset with the facts' rules added,
   and the claset above is made afresh for that claset at every call.  It
   is made once instead, for the claset the facts are added to, with the
   elimination rules numbered [tableau_gap] below its next free index:
   the facts' rules, numbered from that index, then rank between the
   claset's rules and the tableau's own as they do when added first. *)
val tableau_gap = 4096

(* Made ahead, the claset takes the facts' rules after the tableau's
   elimination rules are declared and the [notableau] rules taken out,
   where the claset above takes them before.  The two agree when no
   fact's rule meets those rules: a declaration is checked only against
   the rules of its own statement, and a net retrieves in the order its
   rules went in, so a fact's rule must have neither the statement nor
   the nets of one of them.  An unsafe rule's nets are not a safe rule's,
   and those rules are all safe.  A fact is an unsafe rule given as one;
   a destruction rule the claset makes of an implication, whose
   statement holds a negated implication or universal, as an
   elimination rule's does, only if the implication's does; or an
   assumption, as a fact with no type variable stays if it is no
   implication.  The claset made ahead is used when every fact is one of
   these, under no statement of those rules, and when the elimination
   rules go into the claset as they do into the claset with the facts:
   each declared, and with no warning, as no rule of the claset has the
   name or the statement of one.  It is made only when it is used. *)
type prepared =
  {keys : term list, usable : bool,
   claset : clasetLib.claset Portable.HOLSusp.susp}

val tableau_entries =
  List.concat
    (map
       (fn (_, (name, theorem)) =>
          clasetLib.declaration_entries name theorem blast_selims)
       (clasetLib.rules_of blast_selims))

val prepared_of =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 4
      (fn (cs, hidden) => fn (cs', hidden') =>
         Portable.pointer_eq (cs, cs') andalso
         Portable.pointer_eq (hidden, hidden'))
      (fn (cs, hidden) =>
         let
           val hidden_entries =
             Symtab.fold
               (fn (name, theorem) => fn rest =>
                  clasetLib.declaration_entries name theorem cs @ rest)
               hidden []
         in
           {keys = map #2 (tableau_entries @ hidden_entries),
            usable =
              clasetLib.merges_freely (cs, blast_selims) andalso
              List.all (fn ({safe, ...} : clasetLib.rulespec, _) => safe)
                hidden_entries,
            claset =
              Portable.HOLSusp.delay
                (fn () =>
                   Symtab.fold
                     (fn (name, theorem) =>
                        clasetLib.remove_declaration name theorem)
                     hidden
                     (clasetLib.merge_cs_below tableau_gap
                        (cs, blast_selims)))}
         end))

fun negated_step tm =
  boolSyntax.is_neg tm andalso
  let val negated = boolSyntax.dest_neg tm
  in boolSyntax.is_imp_only negated orelse boolSyntax.is_forall negated end

fun admissible keys theorem =
  case clasetLib.marker_of theorem of
      SOME {spec = SOME (spec as {kind, safe = false, ...}),
            payload = clasetLib.Theorem rule, ...} =>
        (case kind of
             clasetRules.Intro => true
           | clasetRules.Elim => true
           | clasetRules.Dest => true
           | _ => false) andalso
        (let val key = clasetRules.declared_key spec rule
         in
           not (List.exists (fn known => Term.compare (known, key) = EQUAL)
                  keys)
         end
         handle HOL_ERR _ => false)
    | SOME _ => false
    | NONE =>
        let val statement = concl theorem
        in
          List.null (type_vars_in_term statement) andalso
          not (Lib.can (find_term negated_step) statement)
        end

fun prepare ctxt facts cs =
  let
    val {keys, usable, claset} =
      prepared_of (cs, #get_global_value_of notableau_data ctxt)
  in
    if usable andalso length facts < tableau_gap andalso
       List.all (admissible keys) facts
    then (Portable.HOLSusp.force claset, Ready)
    else (cs, Given)
  end

(* Every tactic here closes the goal or fails, so it reads every set
   former. *)
val invoke_with =
  clasetFormer.with_prepared_claset prepare clasetFormer.Everywhere
    clasetLib.TableauFacts
fun invoke body theorems goal ctxt =
  invoke_with body (clasetLib.the_claset_of ctxt) theorems goal ctxt

fun add_time elapsed accumulated =
  accumulated := Time.+ (!accumulated, elapsed)

(* Iterative deepening performs independent fixed-depth searches.  The
   last run is kept for per-run reporting; sums over runs are named
   cumulative.  Cumulative branch and inference counts are not comparable
   with the ntried column of Table 1 in Paulson's blast report. *)
type run_statistics =
  {fixed_depth_runs : int ref,
   final_fixed_depth : blastSearch.statistics option ref,
   cumulative_inferences_performed : int ref,
   cumulative_branches_created : int ref,
   cumulative_branches_closed : int ref,
   cumulative_choices_pruned : int ref}

fun new_run_statistics () : run_statistics =
  {fixed_depth_runs = ref 0,
   final_fixed_depth = ref NONE,
   cumulative_inferences_performed = ref 0,
   cumulative_branches_created = ref 0,
   cumulative_branches_closed = ref 0,
   cumulative_choices_pruned = ref 0}

fun add_statistics (summary : run_statistics)
      (statistics : blastSearch.statistics) =
  (#fixed_depth_runs summary := !(#fixed_depth_runs summary) + 1;
   #final_fixed_depth summary := SOME statistics;
   #cumulative_inferences_performed summary :=
     !(#cumulative_inferences_performed summary) +
     #inferences_performed statistics;
   #cumulative_branches_created summary :=
     !(#cumulative_branches_created summary) +
     #branches_created statistics;
   #cumulative_branches_closed summary :=
     !(#cumulative_branches_closed summary) +
     #branches_closed statistics;
   #cumulative_choices_pruned summary :=
     !(#cumulative_choices_pruned summary) +
     #choices_pruned statistics)

fun statistics_text (summary : run_statistics) =
  let
    val final_text =
      case !(#final_fixed_depth summary) of
          NONE => "final fixed-depth run none"
        | SOME statistics =>
            "final fixed-depth configured depth " ^
            Int.toString (#configured_depth statistics) ^
            "; final fixed-depth maximum resource cost " ^
            Int.toString (#maximum_resource_cost statistics) ^
            "; final fixed-depth inferences performed " ^
            Int.toString (#inferences_performed statistics) ^
            "; final fixed-depth branches created " ^
            Int.toString (#branches_created statistics) ^
            "; final fixed-depth branches closed " ^
            Int.toString (#branches_closed statistics) ^
            "; final fixed-depth choices pruned " ^
            Int.toString (#choices_pruned statistics)
  in
    "fixed-depth runs " ^
    Int.toString (!(#fixed_depth_runs summary)) ^ "; " ^ final_text ^
    "; cumulative inferences performed " ^
    Int.toString (!(#cumulative_inferences_performed summary)) ^
    "; cumulative branches created " ^
    Int.toString (!(#cumulative_branches_created summary)) ^
    "; cumulative branches closed " ^
    Int.toString (!(#cumulative_branches_closed summary)) ^
    "; cumulative choices pruned " ^
    Int.toString (!(#cumulative_choices_pruned summary))
  end

fun stats (proof : proof) summary search_time reconstruction_time =
  Feedback.HOL_MESG
    ("Blast stats: depth " ^ Int.toString (#depth proof) ^
     "; " ^ statistics_text summary ^
     "; search " ^ Time.toString search_time ^ "s" ^
     "; reconstruction " ^
     Time.toString reconstruction_time ^ "s")

fun failed_stats summary search_time reconstruction_time =
  Feedback.HOL_MESG
    ("Blast stats: no proof; " ^ statistics_text summary ^
     "; search " ^ Time.toString search_time ^ "s" ^
     "; reconstruction " ^
     Time.toString reconstruction_time ^ "s")

(* [next_depth] is given the statistics of the search that failed. *)
fun run_depths given initial_depth next_depth goal ctxt =
  let
    val cs = tableau_claset ctxt given
    (* Counters and timing are collected and reported only at blast.trace
       level 2 or above. *)
    val summary =
      if traceUtil.enabled (traceUtil.level_of blastRule.tracer ctxt) 2 then
        SOME {statistics = new_run_statistics (), started = Time.now (),
              reconstruction_time = ref Time.zeroTime}
      else NONE

    val reconstruct = blastReconstruct.reconstructWith ctxt goal
    val reconstruct =
      case summary of
          NONE => reconstruct
        | SOME {reconstruction_time, ...} =>
            fn proof =>
              let
                val started = Time.now ()
                val result = reconstruct proof
                val elapsed = Time.- (Time.now (), started)
                val _ = add_time elapsed reconstruction_time
              in
                result
              end

    fun accept proof =
      case reconstruct proof of
          SOME tactic_result => (proof, tactic_result)
        | NONE => raise blastSearch.PROOF_FAILED

    val crossed = blastRule.crossed_goal goal
    fun search NONE = NONE
      | search (SOME depth) =
          let
            val report =
              blastSearch.searchGoalForReplay ctxt cs depth crossed accept
            val _ =
              case summary of
                  NONE => ()
                | SOME {statistics, ...} => add_statistics statistics
                    (#statistics report)
          in
            case #result report of
                NONE => search (next_depth (#statistics report))
              | result => result
          end

    val result = search initial_depth
    val _ =
      case summary of
          NONE => ()
        | SOME {statistics, started, reconstruction_time} =>
            let
              val total_time = Time.- (Time.now (), started)
              val search_time = Time.- (total_time, !reconstruction_time)
            in
              case result of
                  SOME (proof, _) =>
                    stats proof statistics search_time (!reconstruction_time)
                | NONE =>
                    failed_stats statistics search_time (!reconstruction_time)
            end
  in
    case result of
        SOME (_, tactic_result) => tactic_result
      | NONE =>
          raise mk_HOL_ERR "tableauLib" "run_depths"
            "blast search found no reconstructible proof"
  end

fun fixed_depth given depth = run_depths given (SOME depth) (fn _ => NONE)

fun CS_BLAST_DEPTH_NOTING_TAC failed cs depth =
  run_depths (Given cs) (SOME depth)
    (fn statistics => (failed := SOME statistics; NONE))

fun CS_BLAST_DEPTH_TAC cs depth goal ctxt =
  fixed_depth (Given cs) depth goal ctxt

(* A tactic's search of the goal at a depth. *)
fun resumable_search_with run budget base_cs goal ctxt =
  let
    val cs = tableau_claset ctxt (Given base_cs)
    val crossed = blastRule.crossed_goal goal
    fun accept proof =
      case blastReconstruct.reconstructWith ctxt goal proof of
          SOME tactic_result => tactic_result
        | NONE => raise blastSearch.PROOF_FAILED
  in
    fn depth =>
      run ctxt budget cs depth crossed accept
  end

val resumable_search =
  resumable_search_with blastSearch.searchGoalResumableForReplay

fun CS_BLAST_DEPTH_RESUMABLE budget cs depth goal ctxt =
  resumable_search budget cs goal ctxt depth

(* A search the depth did not cut has tried all there is. *)
fun deeper cuts budget cs depth goal ctxt =
  let
    val search_at =
      case cuts of
          NONE => SOME o resumable_search budget cs goal ctxt
        | SOME table => resumable_search_with (blastSearch.searchDeeper table)
                         budget cs goal ctxt
    fun search depth =
      let
        fun continue outcome =
          case outcome of
              blastSearch.BudgetFinished
                {result = NONE,
                 statistics = {cut_by_depth = true, ...}} =>
                search (depth + 1)
            | blastSearch.BudgetFinished _ => outcome
            | blastSearch.BudgetYielded
                {kind, usage, trail_assignments, resume} =>
                blastSearch.BudgetYielded
                  {kind = kind, usage = usage,
                   trail_assignments = trail_assignments,
                   resume = fn () => continue (resume ())}
      in
        case search_at depth of
            NONE => search (depth + 1)
          | SOME result => continue result
      end
  in
    search (depth + 1)
  end

val CS_BLAST_DEEPER_RESUMABLE = deeper NONE
val CS_BLAST_DEEPER_SHARING = deeper o SOME

(* At depth zero every visit to the unsafe queue would set the cut
   flag, as would a refused safe step or split retry. Without a cut we
   would only repeat the same safe search at every greater depth.
   If any branch closed, preserve retries: reconstruction can have
   rejected a script whose next instance uses fresh names. *)
fun next_through limit
      ({configured_depth, branches_closed, cut_by_depth, ...}
       : blastSearch.statistics) =
  if configured_depth >= limit orelse
     (configured_depth = 0 andalso branches_closed = 0 andalso
      not cut_by_depth) then NONE
  else SOME (configured_depth + 1)

(* Read global configuration when the tactic runs, like classicalLib's
   public tactics, rather than when its tactic value is constructed. *)
fun BLAST_DEPTH_TAC depth theorems goal ctxt =
  invoke (fn made => fn cs => fixed_depth (made cs) depth) theorems goal ctxt

(* A safe split on each of [p ==> q1], ..., [p ==> qn] can leave
   the very same [~p] to close in exponentially many branches before
   the tableau ever tries an unsafe rule. For a conjunction, look for
   a factored proof: project the assumptions once, prove each needed
   antecedent once, and use modus ponens at the leaves. An existential
   introduction can take its witness directly from an application.
   No unification or chaining: a miss, including a different choice
   of implication being needed, leaves the entire tableau to try. *)
fun factored budget cs (asl, w) =
  let
    open boolSyntax
    exception Miss
    val restore = searchBudget.checkpoint budget
    val {candidate, application, normalization} = searchBudget.charger budget
    val steps = ref 0
    val force = Portable.HOLSusp.force
    val delay = Portable.HOLSusp.delay
    (* Do not start replay until all leaves have proofs. *)
    fun step build = delay (fn () =>
      (application (); steps := !steps + 1; normalization (); build ()))
    val rules = delay (fn () =>
      (searchBudget.charge_many budget searchBudget.Candidate
         (clasetLib.rule_count cs);
       clasetLib.rules_of cs))
    fun declared kind safe theorem =
      let
        val t = concl theorem
        fun same (spec : clasetLib.rulespec, (_, thm)) =
          (candidate (); #kind spec = kind andalso #safe spec = safe andalso
           HOLset.isEmpty (Thm.hypset thm) andalso aconv (concl thm) t)
      in
        if List.exists same (force rules) then () else raise Miss
      end
    (* Bound the expanded keys before Termtab can compare them. Follow
       applications one edge at a time: opening an abstraction could
       first force a whole suspended substitution. The ordinary search
       handles binders, including long-form existential predicates. *)
    fun inspect_type ty =
      (candidate ();
       if Type.is_vartype ty then ()
       else List.app inspect_type (#Args (Type.dest_thy_typeid ty)))
    fun inspect tm =
      (candidate ();
       if is_abs tm then raise Miss
       else if is_comb tm then
         let val (f,x) = dest_comb tm in inspect f; inspect x end
       else inspect_type (type_of tm))
    fun get table key =
      (candidate ();
       case Termtab.lookup (!table) key of
           SOME value => value
         | NONE => raise Miss)
    fun put table key value =
      (candidate (); table := Termtab.update (key, value) (!table))
    val atoms = ref Termtab.empty
    val witnesses = ref Termtab.empty
    val links = ref Termtab.empty
    val proved = ref Termtab.empty
    val shared = ref false
    fun index tm proof =
      (candidate ();
       if is_conj tm then
         let
           val (l, r) = dest_conj tm
           fun project take = step (fn () => take (force proof))
         in index l (project CONJUNCT1); index r (project CONJUNCT2) end
       else
         (put atoms tm proof;
          if is_comb tm then put witnesses (rator tm) (rand tm, proof)
          else ();
          if is_imp_only tm then
            let val (p, q) = dest_imp_only tm in put links q (p, proof) end
          else ()))
    fun given tm = index tm (delay (fn () =>
      (normalization (); ASSUME tm)))
    fun witness tm =
      if not (is_comb tm andalso same_const (rator tm) existential) then
        raise Miss
      else
        let
          val pred = rand tm
          val (x, proof) = get witnesses pred
        in
          step (fn () =>
            let
              val intro =
                Drule.ISPECL [pred, x] clasetSeedTheory.EXISTS_INTRO_THM
              val th = MP intro (force proof)
              val _ = normalization ()
            in EQ_MP (Conv.RAND_CONV Drule.ETA_CONV (concl th)) th end)
        end
    fun assemble leaf tm =
      (candidate ();
       if is_conj tm then
         let
           val (l, r) = dest_conj tm
           val left = assemble leaf l
           val right = assemble leaf r
         in step (fn () => CONJ (force left) (force right)) end
       else (get atoms tm handle Miss => leaf tm))
    fun consequence tm =
      let
        val (p, proof) = get links tm
        val premise =
          (get proved p before shared := true) handle Miss =>
            let val th = assemble witness p
            in put proved p th; th end
      in step (fn () => MP (force proof) (force premise)) end
    fun attempt () =
      let
        val _ = inspect w
        val _ = List.app (fn tm => (inspect tm; given tm)) asl
        val proof = assemble consequence w
        val _ = if !shared then () else raise Miss
        val _ = declared clasetRules.Intro true boolTheory.AND_INTRO_THM
        val _ = declared clasetRules.Elim true clasetSeedTheory.CONJ_ELIM_THM
        val _ = declared clasetRules.Elim true clasetSeedTheory.IMP_CELIM_THM
        val _ = declared clasetRules.Intro false
                  clasetSeedTheory.EXISTS_INTRO_THM
        val th = force proof
      in
        searchWork.note_rule_applications (!steps);
        SOME ([], fn [] => th | _ => raise Fail "factored: closed goal")
      end handle Miss => NONE | HOL_ERR _ => NONE
  in
    (* Use the same candidate share as a witnessed rewrite trial. *)
    case searchBudget.on_cutoff budget (fn _ => NONE)
           (fn () => searchBudget.with_at_most budget searchBudget.Candidate
                       10000 attempt ()) of
        NONE => (restore (); NONE)
      | result => result
  end

(* A universal such as [!x. P x ==> ?y. R x y] can be needed many
   times, each time at a different instance of P. Opening it as a
   formula guesses the instance before it knows which P will be used.
   For a conjunction under existential binders, try it as an unsafe
   destruction rule, leaving the other assumptions as formulas.
   Use just the logical rules for this trial,
   and only where they are present in the actual tableau claset. *)
local
exception Miss
val generator_basis =
  let
    open clasetSeedTheory clasetRules
    fun add (kind, safe, name, theorem) =
      clasetLib.add_rule {kind = kind, safe = safe, prio = NONE}
        (name, theorem)
  in
    Lib.itlist add
      [(Elim, true, "imp", IMP_CELIM_THM),
       (Elim, true, "exists", EXISTS_ELIM_THM),
       (Elim, true, "conj", CONJ_ELIM_THM),
       (Intro, true, "and", boolTheory.AND_INTRO_THM),
       (Elim, false, "all", FORALL_ELIM_THM),
       (Intro, false, "witness", EXISTS_INTRO_THM)] clasetLib.empty_cs
  end

in
fun require true = () | require false = raise Miss

fun small_input () =
  let
    (* Bound the input before opening binders, copying the rule or
       comparing terms. Reject redexes, including paired applications,
       and bound variables used as functions. Their expansion can be
       far larger than the term presented to the search. *)
    val room = ref 1024
    fun tick () = (require (!room > 0); room := !room - 1)
    fun inspect_type ty =
      (tick ();
       if Type.is_vartype ty then ()
       else List.app inspect_type (#Args (Type.dest_thy_typeid ty)))
    val inspect = Term.raw_fold
      {atom = fn _ => fn t =>
         (tick (); require (not (clasetNet.reads_pairs t));
          inspect_type (type_of t); false),
       bv = fn _ => fn _ => (tick (); true),
       comb = fn _ => fn f => fn _ => (tick (); require (not f); false),
       abs = fn _ => fn _ => fn _ => (tick (); true)} 0
  in inspect end

fun present rules (spec : clasetLib.rulespec, (_, th)) =
  List.exists
    (fn (other : clasetLib.rulespec, (_, rule)) =>
       #kind spec = #kind other andalso #safe spec = #safe other andalso
       HOLset.isEmpty (Thm.hypset rule) andalso
       aconv (concl th) (concl rule)) rules

fun short_search ctxt trial limit goal =
  let
    val polls = ref 131072
    fun stop () = (polls := !polls - 1; !polls < 0)
    fun accept (proof : proof) =
      if length (#script proof) > 256 then NONE
      else blastReconstruct.reconstructWith ctxt goal proof
    val report = blastSearch.searchGoalMeasured ctxt
      {debug = false, stop = stop} trial limit goal accept
  in
    case #result report of
        SOME (SOME result) => result
      | _ => raise Miss
  end

fun generated cs limit (goal as (asl, w)) ctxt =
  let
    open boolSyntax
    val inspect = small_input ()
    val _ = inspect w
    val _ = require (is_conj (#2 (strip_exists w)))
    val _ = List.app (ignore o inspect) asl
    (* Only try a generator whose atomic guard already has a seed. *)
    fun eligible tm =
      let
        val (x, body) = dest_forall tm
        val (guard, result) = dest_imp_only body
        val (p, arg) = dest_comb guard
      in
        (is_const p orelse is_var p) andalso aconv x arg andalso
        not (List.exists (same_const p)
               [negation, universal, existential, exists1]) andalso
        is_exists result andalso
        List.exists (fn t => is_comb t andalso aconv (rator t) p) asl
      end handle HOL_ERR _ => false
    val (h, others) = Lib.pluck eligible asl
    val rest = List.filter (not o aconv h) others
    val _ = require (clasetLib.rule_count cs <= 1024)
    val rules = clasetLib.rules_of cs
    val _ = require (List.all (present rules)
                      (clasetLib.rules_of generator_basis))
    (* Rule replay can keep the eta-contracted hypothesis. Cite it in
       that spelling; [assuming] restores the original goal's spelling. *)
    val eq = Conv.QCONV (Conv.DEPTH_CONV Drule.ETA_CONV) h
    val rule = ASSUME (rhs (concl eq))
    val trial = clasetLib.add_derived_rule
      {kind = clasetRules.Dest, safe = false, prio = NONE}
      ("generator", rule) generator_basis
    (* One order at the configured ceiling, not a second deepening.
       Bound all cooperative work and replay only the first short script.
       A refusal, like a cutoff, leaves the ordinary search intact. *)
    fun search _ ctxt = short_search ctxt trial limit (rest, w)
    val (goals, validate) = clasetLib.assuming [rule] search goal ctxt
    val _ = require (null goals)
    val th = validate []
    val _ = require (aconv (concl th) w andalso
                     List.all (fn t => tmem t asl) (hyp th))
  in
    SOME ([], fn [] => th | _ => raise Fail "generated: closed goal")
  end handle Miss => NONE | HOL_ERR _ => NONE

(* An introduction of [a IN {f x | P x}] has already been read as
   [?x. a = f x /\ P x]. If its guard holds, the rule supplies both
   the set and a proof of membership. Try that set for [?s. a IN s /\
   (!y. b y IN s ==> Q y)]. Only the second conjunct needs a search.
   For a plain comprehension, [P x] is the conclusion; a destruction
   from [~P x] to the negated guard gives the same evidence. Neither
   rule changes its reading in the ordinary tableau. *)
val pair_rules = List.filter
  (fn (spec : clasetLib.rulespec, _) => #kind spec = clasetRules.Dest)
  (clasetLib.iff_rules "pair" pairTheory.CLOSED_PAIR_EQ)

fun comprehension cs limit (assumptions, goal) ctxt =
  let
    open boolSyntax
    val inspect = small_input ()
    val _ = inspect goal
    val (asl, w, finish) =
      if is_imp_only goal then
        let val (a,b) = dest_imp_only goal
        in (a::assumptions, b, DISCH a) end
      else (assumptions, goal, Lib.I)
    val (set, body) = dest_exists w
    val (member, property) = dest_conj body
    val (item, s) = dest_IN member
    val (args, implication) = strip_forall property
    val (premise, result) = dest_imp_only implication
    val (example, s') = dest_IN premise
    val _ = require (aconv s set andalso aconv s' set andalso
                     not (tmem set args) andalso
                     not (List.exists (free_in set) [item, example, result]))
    (* Ask only for a projection. The image and example have distinct
       variables. A rule can repeat a parameter on the concrete side
       of the equation. Every tuple must name all its binders, lest an
       unmatched variable coincide with one from another scope. *)
    fun tuple repeat vars t =
      let
        fun visit t seen =
          if pairSyntax.is_pair t then
            let val (a,b) = pairSyntax.dest_pair t
            in visit b (visit a seen) end
          else if repeat andalso tmem t seen then seen
          else (require (tmem t vars andalso not (tmem t seen)); t::seen)
      in require (length (visit t []) = length vars) end
    fun argument t =
      is_var t orelse pairSyntax.is_pair t andalso
        let val (a,b) = pairSyntax.dest_pair t
        in argument a andalso argument b end
    fun atom accept t =
      let val (head, xs) = strip_comb t
      in is_const head andalso List.all accept xs andalso
         not (is_eq t orelse is_neg t orelse is_imp_only t orelse
              is_disj t orelse is_conj t orelse is_forall t orelse
              is_exists t orelse clasetNorm.is_membership t)
      end
    val _ = tuple false args example
    fun plain t =
      if is_comb t then plain (rator t) andalso plain (rand t)
      else not (is_abs t)
    val _ = require (atom is_var result andalso plain item)
    val _ = List.app (ignore o inspect) assumptions
    val _ = require (clasetLib.rule_count cs <= 1024)
    val rules = clasetLib.rules_of cs
    val _ = require (List.all (present rules)
                      (clasetLib.rules_of generator_basis))
    fun offer more ({kind,safe,...} : clasetLib.rulespec, (_, th)) =
      if not (kind = clasetRules.Intro orelse
              more andalso kind = clasetRules.Dest) orelse safe orelse
         not (HOLset.isEmpty (Thm.hypset th)) then NONE
      else
        let
          val _ = small_input () (concl th)
          val (vars, rule) = strip_forall (concl th)
          val (a,b) = dest_imp_only rule
          val backwards = kind = clasetRules.Dest
          val (guard, conclusion) =
            if backwards then (dest_neg b, dest_neg a) else (a,b)
          val atomic = atom (if more then argument else is_var)
          val _ = require (atomic guard)
          fun projection image condition =
            let val parts = strip_conj condition
                val (rename, tys) = match_term image example
            in require (null tys andalso List.all atomic parts andalso
                        tmem result (map (subst rename) parts)) end
          fun image_set () =
            let
              val (bound, pair) = strip_exists conclusion
              val (eq, condition) = dest_conj pair
              val (pattern, image) = dest_eq eq
              val _ = require (not (List.exists
                        (fn v => free_in v pattern) bound))
              val _ = tuple more vars pattern
              val _ = tuple false bound image
              val _ = projection image condition
              val x = variant (free_varsl [image, condition] @ bound)
                        (mk_var ("x",type_of item))
            in
              (pattern, mk_abs (x, list_mk_exists
                (bound, mk_conj (mk_eq (x, image), condition))))
            end
          (* A plain comprehension has no image equality: its predicate
             is already the conclusion, applied to the rule variable. *)
          val (pattern,pred) =
            if is_exists conclusion then image_set ()
            else case vars of
                     [v] => (require (more andalso is_var example andalso
                                      is_conj conclusion);
                             projection v conclusion;
                             (v, mk_abs (v,conclusion)))
                   | _ => raise Miss
          val _ = require (null (free_vars pred))
          val (sigma, types) = match_term pattern item
          val premise = subst sigma guard
          val _ = require (null types andalso tmem premise asl)
          val instance = Drule.SPECL (map (subst sigma) vars) th
          val first =
            if backwards then
              let val denied = fst (dest_imp_only (concl instance))
                  val contra = MP instance (ASSUME denied)
              in CCONTR (dest_neg denied)
                   (MP (NOT_ELIM contra) (ASSUME premise)) end
            else MP instance (ASSUME premise)
          val eq = clasetNorm.goal_reduce_conv (mk_IN (item, pred))
        in SOME (pred, EQ_MP (SYM eq) first) end
        handle Miss => NONE | HOL_ERR _ => NONE
    (* Keep the first linear introduction: a different set, even one
       with the same projection, can cost more to verify. *)
    val (pred, first) =
      case Lib.get_first (offer false) rules of
          SOME r => r
        | NONE => (case Lib.get_first (offer true) rules of
                       SOME r => r | NONE => raise Miss)
    fun add (r as (spec, named), trial) =
      if present rules r then clasetLib.add_rule spec named trial else trial
    val trial = List.foldl add generator_basis pair_rules
    val question = subst [set |-> pred] property
    val (goals, validate) = short_search ctxt trial (limit-1) ([], question)
    val _ = require (null goals)
    val th = finish (Thm.EXISTS (w, pred) (CONJ first (validate [])))
    val _ = require (aconv (concl th) goal andalso
                     List.all (fn h => tmem h assumptions) (hyp th))
  in
    SOME ([], fn [] => th | _ => raise Fail "comprehension: closed goal")
  end handle Miss => NONE | HOL_ERR _ => NONE
end

fun deepening private made cs (goal as (_, w)) ctxt =
  let
    val limit = !depth_limit
    val initial = if limit < 0 then NONE else SOME 0
    val given = made cs
    val shared =
      if not private orelse limit < 1 orelse not (boolSyntax.is_conj w)
      then NONE
      else Option.mapPartial
             (fn budget => factored budget (tableau_claset ctxt given) goal)
             (clasetLib.reading_budget ctxt)
    (* Never spend a bounded reading on a speculative tableau. Its
       support, too, should come from this goal alone. *)
    val trial =
      if private andalso limit > 0 andalso is_comb w andalso
         (same_const (rator w) boolSyntax.existential orelse
          boolSyntax.is_imp_only w andalso
          boolSyntax.is_exists (rand w)) andalso
         not (isSome (clasetLib.reading_budget ctxt)) andalso
         null (Context.Data.get clasetLib.assumed_hypotheses ctxt)
      then
        let val active = tableau_claset ctxt given
            val generator =
              if boolSyntax.is_exists w then generated active limit goal ctxt
              else NONE
        in case generator of
               SOME result => SOME ("a guarded generator", result)
             | NONE => Option.map (fn r => ("a set comprehension", r))
                         (comprehension active limit goal ctxt)
        end
      else NONE
    fun solved how result =
      (traceUtil.trace (traceUtil.level_of blastRule.tracer ctxt) 2
         (fn () => "Blast: proved by " ^ how);
       result)
  in
    case (shared, trial) of
        (SOME result, _) => solved "sharing implication premises" result
      | (_, SOME (how, result)) => solved how result
      | _ => run_depths given initial (next_through limit) goal ctxt
  end

(* A trial in an enclosing reading could prove one subgoal but spend
   the allowance needed for its siblings. Only use our own reading. *)
fun CS_BLAST_TAC cs theorems goal ctxt =
  invoke_with (deepening (not (isSome (clasetLib.reading_budget ctxt))))
    cs theorems goal ctxt

fun BLAST_TAC theorems goal ctxt =
  CS_BLAST_TAC (clasetLib.the_claset_of ctxt) theorems goal ctxt

fun tryIt depth theorems goal =
  let
    val answer = ref (NONE : try_result option)
    fun inspect made cs prepared_goal ctxt =
      (answer := SOME
         (blastSearch.debugGoal ctxt (tableau_claset ctxt (made cs)) depth
            prepared_goal);
       Tactical.ALL_TAC prepared_goal ctxt)
    val _ = invoke inspect theorems goal (Context.snapshot())
  in
    valOf (!answer)
  end

end
