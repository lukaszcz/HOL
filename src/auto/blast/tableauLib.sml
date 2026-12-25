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
  memoUtil.keyed_memo
    (fn (cs, hidden) => fn (cs', hidden') =>
       Portable.pointer_eq (cs, cs') andalso
       Portable.pointer_eq (hidden, hidden'))
    (fn (cs, hidden) =>
       Symtab.fold
         (fn (name, theorem) => clasetLib.remove_declaration name theorem)
         hidden
         (clasetLib.merge_cs (cs, blast_selims)))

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
       end)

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
fun search_depths given initial_depth next_depth goal ctxt =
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

    fun search NONE = NONE
      | search (SOME depth) =
          let
            val report =
              blastSearch.searchGoalForReplay ctxt cs depth goal accept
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

(* A goal's leading universals and implications are taken apart as the
   search's introductions take them apart -- safe steps that instantiate
   nothing -- but once for the whole search rather than again at every
   depth.  The search queues an introduced premise ahead of the formulas
   already on the branch, the latest first; it starts from the goal's
   assumptions the oldest first ([blastRule.initialBranch]), so the
   premises go to the oldest end, in the order the introductions queue
   them. *)
fun subgoal_part (goal as (_, w)) =
  if boolSyntax.is_forall w then Tactic.GEN_TAC goal
  else if boolSyntax.is_imp_only w then Tactic.DISCH_TAC goal
  else Tactical.NO_TAC goal

fun subgoal_parts (goal as (assumptions, _)) =
  let
    fun queued (taken, w) _ =
      let
        val (premises, earlier) =
          Lib.split_after (length taken - length assumptions) taken
      in
        ([(earlier @ List.rev premises, w)],
         fn [theorem] => theorem
          | _ => raise mk_HOL_ERR "tableauLib" "subgoal_parts"
                   "one theorem expected")
      end
  in
    Tactical.THEN (Tactical.REPEAT subgoal_part, queued) goal
  end

fun run_depths given initial_depth next_depth =
  Tactical.THEN
    (subgoal_parts, search_depths given initial_depth next_depth)

fun fixed_depth given depth = run_depths given (SOME depth) (fn _ => NONE)

fun CS_BLAST_DEPTH_NOTING_TAC cut cs depth =
  run_depths (Given cs) (SOME depth)
    (fn {cut_by_depth, ...} : blastSearch.statistics =>
       (cut := cut_by_depth; NONE))

fun CS_BLAST_DEPTH_TAC cs depth goal ctxt =
  fixed_depth (Given cs) depth goal ctxt

fun CS_BLAST_DEPTH_RESUMABLE budget base_cs depth goal ctxt =
  let
    val cs = tableau_claset ctxt (Given base_cs)
    fun accept proof =
      case blastReconstruct.reconstructWith ctxt goal proof of
          SOME tactic_result => tactic_result
        | NONE => raise blastSearch.PROOF_FAILED
  in
    blastSearch.searchGoalResumableForReplay ctxt budget cs depth goal accept
  end

(* A search the depth did not cut has tried all there is. *)
fun CS_BLAST_DEEPER_RESUMABLE budget cs depth goal ctxt =
  let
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
        continue (CS_BLAST_DEPTH_RESUMABLE budget cs depth goal ctxt)
      end
  in
    search (depth + 1)
  end

fun next_through limit ({configured_depth, ...} : blastSearch.statistics) =
  if configured_depth >= limit then NONE else SOME (configured_depth + 1)

(* Read global configuration when the tactic runs, like classicalLib's
   public tactics, rather than when its tactic value is constructed. *)
fun BLAST_DEPTH_TAC depth theorems goal ctxt =
  invoke (fn made => fn cs => fixed_depth (made cs) depth) theorems goal ctxt

fun deepening made cs goal ctxt =
  let
    val limit = !depth_limit
    val initial = if limit < 0 then NONE else SOME 0
  in
    run_depths (made cs) initial (next_through limit) goal ctxt
  end

fun BLAST_TAC theorems = invoke deepening theorems

fun CS_BLAST_TAC cs = invoke_with deepening cs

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
