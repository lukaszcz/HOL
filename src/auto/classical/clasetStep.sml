structure clasetStep :> clasetStep =
struct

open Abbrev HolKernel boolSyntax

val Fld = FunctionalRecordUpdate.U
val $$ = FunctionalRecordUpdate.$$

type node = clasetGoal.node
type goalpos = int

datatype rule_variant = datatype clasetReplay.rule_variant
datatype step_kind = datatype clasetReplay.step_kind
datatype hyp_subst_side = datatype clasetReplay.hyp_subst_side

type created = clasetReplay.created
val no_created : created = {terms = [], types = []}

type step_record = clasetReplay.step_record
type step = node * goalpos -> (step_record * node) seq.seq

val kind_of = clasetReplay.kind_of
val created_of = clasetReplay.created_of
val validation_of = clasetReplay.validation_of

fun normalize_term store tm = clasetMeta.norm store tm

fun closing_equal_normalized store left right =
  aconv left (normalize_term store right)

fun closing_equal store left =
  closing_equal_normalized store (normalize_term store left)

val normalize_rule_thm = clasetNorm.normalize_rule_thm

fun split_imp_prefix function_name arity tm =
  clasetNorm.split_imp_prefix ("clasetStep", function_name) arity tm

val normalize_assumption_thm = clasetNorm.normalize_assumption_thm
val normalize_assumption = clasetNorm.normalize_assumption

val align_conclusion = clasetNorm.align_conclusion

fun assumption_thm asm target =
  let
    val (_, theorem) = normalize_assumption asm
  in
    align_conclusion target theorem
      handle HOL_ERR _ =>
        raise mk_HOL_ERR "clasetStep" "assumption_thm"
          "the assumption does not close the target"
  end

fun supplied_major_thm store major target =
  let
    val instantiated = clasetMeta.instantiate_thm store (ASSUME major)
    val (_, theorem) = normalize_assumption_thm instantiated
  in
    case total (align_conclusion target) theorem of
        SOME result => result
      | NONE =>
          let
            val major' = normalize_term store major
            val (_, theorem') = normalize_assumption major'
          in
            align_conclusion target theorem'
              handle HOL_ERR _ =>
                raise mk_HOL_ERR "clasetStep" "supplied_major_thm"
                  "the selected assumption misses the major premise"
          end
  end

val nth1 = clasetNorm.nth1 ("clasetStep", "nth1")
val delete_nth = clasetNorm.delete_nth ("clasetStep", "delete_nth")

fun numbered values =
  let
    fun recurse _ [] = []
      | recurse pos (value :: rest) =
          (pos, value) :: recurse (pos + 1) rest
  in
    recurse 1 values
  end

(* Scan failed occurrences in one pull and suspend only after a result. *)
fun map_numbered_results try values =
  let
    fun next pos [] = seq.empty
      | next pos (value :: rest) =
          case try (pos, value) of
              NONE => next (pos + 1) rest
            | SOME result =>
                seq.cons result (seq.delay (fn () => next (pos + 1) rest))
  in
    seq.delay (fn () => next 1 values)
  end

(* An assumption list holds its newest assumption first, and Isabelle's
   assume_tac and contr_tac try the premises of a subgoal oldest first
   (Thm.biresolution's [tryasms]): where several assumptions close a
   subgoal by instantiating an unknown, the instance taken is the one the
   oldest of them gives, so the positions are offered from the last. *)
fun map_oldest_first in_order try values =
  let
    fun next [] = seq.empty
      | next ((pos, value) :: rest) =
          case try (pos, value) of
              NONE => next rest
            | SOME result =>
                seq.cons result (seq.delay (fn () => next rest))
  in
    seq.delay
      (fn () => next (in_order (List.rev (Lib.enumerate 1 values))))
  end

fun map_numbered_results_oldest_first try = map_oldest_first Lib.I try

(* The assumptions that may close [wanted], in that order, but for a
   membership in an unknown set those that are memberships first.  Any
   other meets it only read through the definition of [IN], as [Q (f y)]
   states that [f y] is in [Q]; Isabelle's unifier doesn't read it so. *)
fun map_closing_assumptions wanted =
  map_oldest_first
    (if clasetNorm.unknown_membership wanted then
       op @ o List.partition (clasetNorm.is_membership o #2)
     else Lib.I)

datatype direct =
  Direct of
    {kind : step_kind,
     created : created,
     result : goal list * validation,
     children : clasetGoal.cgoal list option,
     action : clasetReplay.replay_action,
     closed : direct option list,
     (* The children's atoms as they stood, from the goal's
        ([clasetGoal.update_written]). *)
     written : term list -> term list,
     (* What the search notes at the goal for this step
        ([clasetGoal.opened_offered], [clasetGoal.loose_taken]). *)
     noted : node -> int -> node * (node -> node),
     store : clasetMeta.store}

fun upd_direct z =
  let
    fun from kind created result children action closed written
             noted store =
      {kind = kind, created = created, result = result,
       children = children, action = action, closed = closed,
       written = written, noted = noted, store = store}
    fun from' store noted written closed action children result
              created kind =
      from kind created result children action closed written noted store
    fun to f {kind, created, result, children, action, closed, written,
              noted, store} =
      f kind created result children action closed written noted store
  in
    FunctionalRecordUpdate.makeUpdate9 (from, from', to)
  end z

fun direct_with_action action (Direct fields) =
  Direct (upd_direct fields (Fld #action action) $$)

fun direct_result (Direct {result, ...}) = result
fun direct_store (Direct {store, ...}) = store
fun direct_kind (Direct {kind, ...}) = kind
fun direct_created (Direct {created, ...}) = created
fun direct_children (Direct {children, ...}) = children
fun direct_action (Direct {action, ...}) = action
fun direct_closed (Direct {closed, ...}) = closed
fun direct_written (Direct {written, ...}) = written
fun direct_noted (Direct {noted, ...}) = noted

fun before_step note node pos = (note node pos, Lib.I)
fun nothing_noted node (_ : int) = (node, Lib.I)

fun also_noted note (Direct (fields as {noted, ...})) =
  let fun both node pos =
        let val (parent, finish) = noted node pos
        in (note parent pos, finish) end
  in Direct (upd_direct fields (Fld #noted both) $$) end

(* Install the run only if the wrapper actually selects this result. *)
fun continuing cs offset run (Direct (fields as {noted, ...})) =
  let fun both node pos =
        let
          val (parent, finish) = noted node pos
          fun carry next = clasetGoal.with_packing cs run (finish next)
                             (pos + offset)
        in (parent, carry) end
  in Direct (upd_direct fields (Fld #noted both) $$) end

fun tactic_direct_in ctxt kind node pos tactic =
  let
    val rendered = clasetGoal.render node pos
    val result as (goals, _) =
      clasetNorm.aligned_result (tactic rendered ctxt)
  in
    SOME
      (Direct
        {kind = kind, created = no_created, result = result, children = NONE,
         action = clasetReplay.fixed_action_on rendered result,
         closed = map (fn _ => NONE) goals,
         written = I, noted = nothing_noted, store = clasetGoal.store node})
  end
  handle HOL_ERR _ => NONE

fun first_nonempty [] _ = seq.empty
  | first_nonempty (step :: rest) input =
      seq.delay
        (fn () =>
          case seq.cases (step input) of
              NONE => first_nonempty rest input
            | SOME (value, tail) => seq.cons value tail)

fun list_seq thunk = seq.delay (fn () => seq.fromList (thunk ()))

type closing_goal =
  {input : node * goalpos, asl : term list, store : clasetMeta.store,
   normalized_w : term, positioned : (int * term * term) list,
   indexed : (int * term) list Termtab.table Portable.HOLSusp.susp}

(* Normalize assumptions in positional order. Once an assumption closes
   the goal, neither the caller taking just that result nor the remaining
   assumption alternatives need the full list for a fallback method. *)
fun assumption_results store normalized_w asl fallback =
  let
    fun result (asm_pos, asm) =
      let
        fun validation [] =
              assumption_thm asm normalized_w
          | validation _ =
              raise mk_HOL_ERR "clasetStep" "assumption_results"
                "assumption validation received child theorems"
      in
        Direct
          {kind = Assumption asm_pos, created = no_created,
           result = ([], validation),
           children = SOME [],
           action = clasetReplay.assumption_action asm_pos,
           closed = [], written = I, noted = nothing_noted, store = store}
      end
    fun alternatives _ [] = seq.empty
      | alternatives pos (asm :: rest) =
          if aconv (normalize_term store asm) normalized_w then
            matched pos asm rest
          else alternatives (pos + 1) rest
    and matched pos asm rest =
      seq.cons (result (pos, asm))
        (seq.delay (fn () => alternatives (pos + 1) rest))

    fun scan _ [] missed = fallback (List.rev missed)
      | scan pos (asm :: rest) missed =
          let val normalized = normalize_term store asm
          in
            if aconv normalized normalized_w then
              matched pos asm rest
            else
              scan (pos + 1) rest ((pos, asm, normalized) :: missed)
          end
  in
    scan 1 asl []
  end

fun assumption_lookup _ indexed (_ :: _ :: _) =
      Termtab.lookup_list (Portable.HOLSusp.force indexed)
  | assumption_lookup positioned _ _ =
      fn term =>
        List.mapPartial
          (fn (pos, asm, normalized) =>
            if aconv normalized term then SOME (pos, asm) else NONE)
          positioned

fun contradiction_results
      ({store, normalized_w, positioned, indexed, ...} : closing_goal) =
  seq.delay
    (fn () =>
      let
        val negatives =
          List.filter (fn (_, _, normalized) => is_neg normalized)
            positioned
        val lookup = assumption_lookup positioned indexed negatives

        fun results (neg_pos, neg_tm, normalized_neg) =
          let
            val positive = dest_neg normalized_neg
            fun make (pos_pos, pos_tm) =
              let
                fun validation [] =
                      let
                        val nthm = assumption_thm neg_tm normalized_neg
                        val pthm = assumption_thm pos_tm positive
                        val false_thm = MP (NOT_ELIM nthm) pthm
                      in
                        Drule.CONTR normalized_w false_thm
                      end
                  | validation _ =
                      raise mk_HOL_ERR "clasetStep"
                        "contradiction_results"
                        "contradiction validation has children"
              in
                Direct
                  {kind = Contradiction (neg_pos, pos_pos),
                   created = no_created, result = ([], validation),
                   children = SOME [],
                   action =
                     clasetReplay.contradiction_action
                       (neg_pos, pos_pos),
                   closed = [], written = I, noted = nothing_noted,
                   store = store}
              end
          in
            seq.map make (seq.fromList (lookup positive))
          end
      in
        seq.bind (seq.fromList negatives) results
      end)

fun mp_results
      ({input = (node, pos), asl, store, normalized_w, positioned, indexed}
       : closing_goal) =
  seq.delay
    (fn () =>
      let
        val {params, ...} = clasetGoal.goal_at node pos
        val implications =
          List.mapPartial
            (fn (imp_pos, imp_tm, normalized_imp) =>
              Option.map
                (fn sides => (imp_pos, imp_tm, normalized_imp, sides))
                (total dest_imp_only normalized_imp))
            positioned
        val lookup = assumption_lookup positioned indexed implications

        fun results
            (imp_pos, imp_tm, normalized_imp, (antecedent, consequent)) =
          let
            fun make_matches [] = seq.empty
              | make_matches matches =
                  let
                    val child_asl = consequent :: delete_nth asl imp_pos
                    val child = (child_asl, normalized_w)
                    val child_cgoal =
                      {params = params, asl = child_asl, w = normalized_w}
                    fun make (ante_pos, ante_tm) =
                      let
                        fun validation [child_thm] =
                              let
                                val ithm =
                                  assumption_thm imp_tm normalized_imp
                                val athm =
                                  assumption_thm ante_tm antecedent
                                val consequent_thm = MP ithm athm
                                val result =
                                  Drule.PROVE_HYP
                                    consequent_thm child_thm
                              in
                                clasetNorm.restate_as normalized_w
                                  result
                              end
                          | validation _ =
                              raise mk_HOL_ERR "clasetStep" "mp_results"
                                "modus ponens validation arity"
                      in
                        Direct
                          {kind =
                             ModusPonens
                               {implication = imp_pos,
                                antecedent = ante_pos},
                           created = no_created,
                           result = ([child], validation),
                           children = SOME [child_cgoal],
                           action =
                             clasetReplay.mp_action
                               {implication = imp_pos,
                                antecedent = ante_pos},
                           closed = [NONE], written = I, noted = nothing_noted,
                           store = store}
                      end
                  in
                    seq.map make (seq.fromList matches)
                  end
          in
            make_matches (lookup antecedent)
          end
      in
        seq.bind (seq.fromList implications) results
      end)

fun closing_results methods (input as (node, pos)) =
  seq.delay
    (fn () =>
      let
        val (asl, w) = clasetGoal.render node pos
      in
        if null asl then seq.empty
        else
          let
            val store = clasetGoal.store node
            val normalized_w = normalize_term store w
            fun fallback positioned =
              first_nonempty methods
                {input = input, asl = asl, store = store,
                 normalized_w = normalized_w, positioned = positioned,
                 indexed = Portable.HOLSusp.delay (fn () =>
                   List.foldr
                     (fn ((pos, asm, normalized), table) =>
                       Termtab.cons_list (normalized, (pos, asm)) table)
                     Termtab.empty positioned)}
          in
            assumption_results store normalized_w asl fallback
          end
      end)

val assumption_only = closing_results []

val assume_or_contradiction =
  closing_results [contradiction_results]

val assume_or_eq_mp =
  closing_results [contradiction_results, mp_results]

fun tag_equal
  ({weight = weight1, index = index1, ...} : clasetLib.tag,
   {weight = weight2, index = index2, ...} : clasetLib.tag) =
  weight1 = weight2 andalso index1 = index2

fun dedup_tagged [] = []
  | dedup_tagged ((entry as ((tag, _), _)) :: rest) =
      let
        fun drop_same [] = []
          | drop_same ((next as ((tag', _), _)) :: tail) =
              if tag_equal (tag, tag') then drop_same tail
              else next :: tail
      in
        entry :: dedup_tagged (drop_same rest)
      end

(* The index is keyed on the rules as stated, and [x IN P] and [P x] are
   one proposition indexed two ways: a rule stated about [IN] sits under
   that constant, where an applied goal atom never reaches it, and a rule
   stated applied sits under its own head, where a membership goal atom
   never reaches it.  So each lookup is made in both spellings as well as
   as posed; the unifier decides what actually matches, and
   [clasetLib.prepared_classical_candidates] sorts the answers together.
   A rule that mixes the
   two spellings in one conclusion is still reached only as it is
   written.

   The crossing answers only where the spelling is forced, an
   application of a variable, so over a compound set -- [x IN f p]
   against [f p x] -- it leaves both forms alone and neither of them
   reaches the other.  [crossed_conv] and [applied_conv] are the two
   total spellings; asking for both is what makes "both spellings" true
   there.  A membership in an unknown set is asked for as one
   ([clasetNorm.lookup_applied_conv]); see [held_back_results] for its
   applied spelling.  [clasetGoal.lookup_spellings] supplies the
   forms. *)
fun candidates derive store mode part forms =
  dedup_tagged
    (clasetLib.prepared_classical_candidates
      {unify = mode = clasetUnify.Unify, derive = derive,
       query_metas = HOLset.fromList Term.compare o clasetMeta.metas_of store,
       schematic = clasetMeta.is_meta,
       flexible_type = clasetMeta.is_tymeta} part forms)

(* Most attempts fail to unify, so the rule is freshened as terms, as the
   kernel's [INST_TYPE] and [SPEC] would state it, and the theorem is made
   only for an attempt that [settle_rule] finishes. *)
fun freshen_prepared node pos
      ({theorem, types, variables, ...} : clasetLib.prepared_form) =
  let
    val store0 = clasetGoal.store node
    val params = #params (clasetGoal.goal_at node pos)

    fun add_type (ty, (substitution, metas, store)) =
      let val (meta, store') = clasetMeta.new_tymeta store
      in
        ({redex = ty, residue = meta} :: substitution,
         meta :: metas, store')
      end

    val (type_substitution, rev_types, store1) =
      List.foldl add_type ([], [], store0) types

    fun add_term (variable, (metas, store)) =
      let
        val (meta, store') =
          clasetMeta.new_meta
            {allow = params,
             ty = type_subst type_substitution (type_of variable)}
            store
      in
        (meta :: metas, store')
      end

    val (rev_terms, store2) = List.foldl add_term ([], store1) variables
    val terms = List.rev rev_terms
    fun specialize (term, quantified) =
      beta_conv (mk_comb (rand quantified, term))
    val (premises, conclusion) =
      strip_imp_only
        (List.foldl specialize
           (Term.inst type_substitution (concl theorem)) terms)
  in
    {core =
       Portable.HOLSusp.delay
         (fn () =>
           Drule.SPECL terms (INST_TYPE type_substitution theorem)),
     hyps = map (Term.inst type_substitution) (hyp theorem),
     premises = premises, conclusion = conclusion,
     metas = {terms = terms, types = List.rev rev_types},
     store = store2}
  end

(* Preparation is shared across major premises. Each application still
   gets fresh rule metavariables and starts with the parent store. *)
fun prepare_rule is_elim theorem =
  Portable.HOLSusp.delay
    (fn () =>
      let
        val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
      in
        clasetLib.prepare_form (clasetRules.canonical_rule_of kind theorem)
      end)

fun prepared_entry (_, SOME prepared) = prepared
  | prepared_entry ((_, (is_elim, theorem)), NONE) =
      prepare_rule is_elim theorem

fun same_term_meta left right =
  is_var left andalso is_var right andalso
  fst (dest_var left) = fst (dest_var right)

fun unresolved_in_premises store
  ({terms, types} : clasetUnify.rule_metas) premises =
  let
    fun created_term meta =
      List.exists (fn created => same_term_meta created meta) terms
    fun created_type ty =
      List.exists (fn created => clasetMeta.same_tymeta created ty) types
    fun unresolved premise =
      let val normalized = normalize_term store premise
      in
        (not (null terms) andalso
         List.exists created_term
           (clasetMeta.metas_of_normalized store normalized)) orelse
        (not (null types) andalso
         List.exists created_type (type_vars_in_term normalized))
      end
  in
    not (null terms andalso null types) andalso List.exists unresolved premises
  end

fun ground_created store
  ({terms, types} : clasetUnify.rule_metas) =
  let
    fun ground_type (meta, current) =
      let val normalized = clasetMeta.norm_type current meta
      in
        if clasetMeta.same_tymeta meta normalized then
          (case clasetMeta.bind_ty (meta, Type.bool) current of
               SOME next => next
             | NONE => current)
        else current
      end
    val typed_store = List.foldl ground_type store types

    fun ground_term (meta, current) =
      let val normalized = clasetMeta.walk current meta
      in
        if same_term_meta meta normalized then
          let
            val arbitrary =
              mk_arb (clasetMeta.norm_type current (type_of meta))
          in
            case clasetMeta.bind (meta, arbitrary) current of
                SOME next => next
              | NONE => current
          end
        else current
      end
  in
    List.foldl ground_term typed_store terms
  end

(* The backward and the forward rule paths finish an application the same
   way: refuse a safe step that left premise variables unfixed, ground what
   the match created, instantiate the rule and discharge the hypotheses it
   carries against the goal's assumptions, or keep one the context
   assumes ([clasetGoal.context]).  Keeping it here is what stops
   the two grounding policies from drifting apart.  [note_skip] is their
   only difference -- only the backward path traces the refusal. *)
fun settle_rule mode core metas (asl, context) note_skip residual_terms
    store =
  let
    val _ =
      case mode of
          clasetUnify.Match =>
            if unresolved_in_premises store metas residual_terms
            then (note_skip (); raise Match)
            else ()
        | clasetUnify.Unify => ()
    val final_store =
      case mode of
          clasetUnify.Match => ground_created store metas
        | clasetUnify.Unify => store
    val instantiated =
      clasetMeta.instantiate_thm final_store (Portable.HOLSusp.force core)
    val normalized_rule0 = normalize_rule_thm instantiated

    fun matching_assumption _ [] = NONE
      | matching_assumption hypothesis assumptions =
          List.find (closing_equal final_store hypothesis) assumptions

    fun align_hypothesis (hypothesis, current) =
      case matching_assumption hypothesis asl of
          NONE =>
            if Option.isSome (matching_assumption hypothesis context)
            then current
            else raise Match
        | SOME assumption =>
            Drule.PROVE_HYP
              (assumption_thm assumption hypothesis) current
  in
    (final_store,
     List.foldl align_hypothesis normalized_rule0 (hyp normalized_rule0))
  end

fun cgoal_render store ({asl, w, ...} : clasetGoal.cgoal) =
  (map (normalize_term store) asl, normalize_term store w)

fun rule_validation normalized_rule supplied rebuilds target child_thms =
  if length child_thms <> length rebuilds then
    raise mk_HOL_ERR "clasetStep" "rule_validation"
      "rule validation arity"
  else
    let
      val premise_thms =
        ListPair.map
          (fn (data, theorem) =>
            clasetReplay.rebuild_exact_prefix data theorem)
          (rebuilds, child_thms)
      val result =
        Drule.LIST_MP (supplied @ premise_thms) normalized_rule
    in
      align_conclusion target result
    end

(* The rebuild of a child that took its premise's whole prefix: the child's
   last parameters are the premise's bound variables. *)
fun full_prefix_rebuild (({params, ...} : clasetGoal.cgoal), premise) =
  let
    val (bounds, body) = strip_forall premise
    val fresh = List.drop (params, length params - length bounds)
    val substitution =
      ListPair.map (fn (bound, variable) =>
        {redex = bound, residue = variable}) (bounds, fresh)
    val (antecedents, _) = strip_imp_only (Term.subst substitution body)
  in
    {fresh = fresh, assumptions = antecedents, premise = premise}
  end

fun replay_theorem normalized_rule store =
  clasetMeta.instantiate_thm store normalized_rule

fun theorem_equal left right =
  Portable.pointer_eq (left, right) orelse
  (aconv (concl left) (concl right) andalso
   HOLset.equal (hypset left, hypset right))

(* The derived-conclusion index supplies declarations in claset order.
   Replay needs the first matching hypotheses and variant; the search
   needs the premises the declaration postponed, which a swapped form
   does not keep in place. *)
fun rule_origin cs duplicated theorem =
  let
    fun matches NONE = false
      | matches (SOME variant) = theorem_equal theorem variant
    fun inspect ({spec, thm = original, info, ...} : clasetLib.aesop_rule) =
      let
        val {rl = (plain, swapped), dup_rl = (duplicate, dup_swapped),
             postponed, opened} = info
        fun opens select =
          case opened of
              NONE => false
            | SOME forms => theorem_equal theorem (select forms)
        val made =
          case #kind spec of clasetRules.Dest => MakeElim | _ => Plain
      in
        if not duplicated andalso theorem_equal theorem plain then
          SOME (original, made, postponed)
        else if not duplicated andalso matches swapped then
          SOME (original, Swapped, [])
        else if theorem_equal theorem duplicate then
          SOME (original, Duplicate, postponed)
        else if matches dup_swapped then SOME (original, Duplicate, [])
        else if duplicated andalso theorem_equal theorem plain then
          SOME (original, made, postponed)
        else if opens #rule then SOME (original, Plain, postponed)
        else if opens #dup_rule then SOME (original, Duplicate, postponed)
        else NONE
      end
    fun search [] = (theorem, if duplicated then Duplicate else Plain, [])
      | search (rule :: rest) =
          (case inspect rule of
               SOME result => result
             | NONE => search rest)
  in
    search (clasetLib.rules_for_derived_concl cs (concl theorem))
  end

(* A rule's replay origin is independent of the selected major premise.
   Resolve it on the first successful application and reuse it for the
   rest of this rule's alternatives. *)
fun replay_origin shared cs duplicated theorem =
  let fun origin () = rule_origin cs duplicated theorem
  in
    if shared then
      let val cached = Portable.HOLSusp.delay origin
      in fn () => Portable.HOLSusp.force cached end
    else origin
  end

(* A Match step that would leave premise variables unfixed is refused, and
   the refusal is noted at the trace level given.  The safe cascades, which
   run in a context, read classical.trace only when a refusal is noted, off
   the cascade's path.  Rules supplied by aesop note it at aesop.trace.
   Unify steps never refuse; the forward path refuses silently, noting
   nothing. *)
fun refusal_message () = "skipping safe rule with unfixed premise variables"

fun level_note level () = traceUtil.trace level 1 refusal_message

fun skip_note ctxt () =
  level_note (traceUtil.level_of clasetReplay.tracer ctxt) ()

fun no_note () = ()

(* The head of a formula or of what it negates, with its arguments. *)
fun head_and_args tm = strip_comb (if is_neg tm then dest_neg tm else tm)

(* A formula that is an unknown applied to arguments, [?P ?x], or the
   negation of one. *)
fun applied_unknown tm =
  let val (head, args) = head_and_args tm
  in not (null args) andalso clasetMeta.is_meta head end

(* The same where the unknown may be the whole formula. *)
fun is_unknown tm = clasetMeta.is_meta (#1 (head_and_args tm))

(* The unknowns [?P] of the applied ones inside the formula [met] that the
   unknowns [terms] of a rule stand for. *)
fun taken_out store terms met =
  let
    (* Most values have a constant at their head, which tells before they
       are normalized. *)
    fun applied meta =
      if type_of meta = Type.bool andalso
         is_unknown (clasetMeta.walk store meta)
      then
        let val value = normalize_term store meta
        in if applied_unknown value then SOME value else NONE end
      else NONE
    val values = List.mapPartial applied terms
  in
    if null values then []
    else
      let
        val whole = normalize_term store met
        fun inside value =
          not (aconv value whole) andalso
          can (find_term (aconv value)) whole
      in
        map (#1 o head_and_args) (List.filter inside values)
      end
  end

(* A rule that leaves premises may have an unknown formula stand for an
   applied unknown inside the formula it meets, as the rules for [<=>] do at
   [?P (?p DIV n) <=> c].  The goals it leaves are then about [?P], for which
   anything will do: almost every formula there answers it, in as many ways
   as there are values of [?p], and none of that need say anything about the
   goal.  Behind it any rule fits [?P ?k], giving [?P] the form of what it
   concludes, and what it leaves is again about unknowns.  Such steps are
   loose, and a search leaves them out first
   ([clasetGoal.may_leave_out_loose]).  Another step that takes [?P] out of
   what the first has left is not a loose step again. *)
fun loosened_by node pos {store, created, met} =
  let
    val known = clasetGoal.loosened node pos
    fun again unknown = op_mem aconv unknown known
  in
    case taken_out store created met of
        [] =>
          if not (null known) andalso is_unknown met andalso
             not (is_unknown (normalize_term store met))
          then [#1 (head_and_args met)]
          else []
      | unknowns => if List.all again unknowns then [] else unknowns
  end

(* Two rigid, matching predicates have to agree even at the type
   parameters hidden by their common boolean result. Rule variables will
   be freshened; a goal type variable is fixed unless marked. *)
fun incompatible_types pair =
  let
    (* Do not unfold an entire shared type just to avoid a call to
       the unifier. Leave large comparisons to the usual path. *)
    exception Large
    val remaining = ref 64
    fun clash (left, right) =
      if !remaining = 0 then raise Large
      else (remaining := !remaining - 1;
        if Portable.pointer_eq (left,right) orelse is_vartype left
        then false
        else if is_vartype right then not (clasetMeta.is_tymeta right)
        else
          let
            val {Tyop = a, Args = xs, ...} = Type.dest_thy_typeid left
            val {Tyop = b, Args = ys, ...} = Type.dest_thy_typeid right
          in a <> b orelse ListPair.exists clash (xs, ys) end)
  in clash pair handle Large => false end

fun disjoint_heads (a, b) =
  is_const a andalso is_const b andalso not (same_const a b) andalso
  not (clasetNet.reads_pairs a orelse clasetNet.reads_pairs b orelse
       same_const a IN_tm orelse same_const b IN_tm)

(* A sum with an unknown summand can match successors. Leave that
   pair of heads alone, without inspecting unrelated assumptions. *)
fun incompatible_sides (l,r) =
  let
    val a = fst (strip_comb l)
    val b = fst (strip_comb r)
    fun offset x y = same_const x numSyntax.plus_tm andalso
                     same_const y numSyntax.suc_tm
  in disjoint_heads (a,b) andalso not (offset a b orelse offset b a) end

fun incompatible_formula fresh (pattern, formula) =
  if is_neg pattern andalso is_neg formula then
    incompatible_formula fresh (rand pattern, rand formula)
  else
    let
      val (a, _) = strip_comb pattern
      val (b, _) = strip_comb formula
      fun repeated () =
        let val (x, y) = dest_eq pattern
        in
          is_var x andalso aconv x y andalso fresh x andalso
          incompatible_sides (dest_eq formula)
        end
    in
      if same_const a b then
        not (clasetNet.reads_pairs a) andalso
        not (clasetNorm.is_membership pattern) andalso
        (incompatible_types (type_of a, type_of b) orelse
         is_eq pattern andalso is_eq formula andalso repeated ())
      else is_eq pattern andalso disjoint_heads (a,b)
    end

fun try_rule_admitting admit note_skip mode imitate origin node pos
    (tag, (is_elim, theorem)) prepared assumption =
  let
    val (asl, w) = clasetGoal.render node pos
    val written = clasetGoal.written_spellings node pos
    val form = Portable.HOLSusp.force prepared
    val _ =
      if isSome written then ()
      else
        let
          val (prems, result) = strip_imp_only (#body form)
          val check = case assumption of
              NONE => (result, w)
            | SOME (_, major) => (hd prems, major)
          fun fresh x = tmem x (#variables form) andalso
            (not is_elim orelse not (free_in x result))
        in if incompatible_formula fresh check then raise Match else () end
    val fresh = freshen_prepared node pos form
    val config = {mode = mode, rule_metas = #metas fresh, imitate = imitate}
    (* The formula as it is, or else as it stood before a pair in it was
       reduced, and whether it is the latter. *)
    fun meet store pattern (formula, stood) =
      case clasetUnify.unify store config (pattern, formula) of
          SOME met => (met, false)
        | NONE =>
            let
              fun first [] = raise Match
                | first (form :: forms) =
                    case clasetUnify.unify store config (pattern, form) of
                        SOME met => (met, true)
                      | NONE => first forms
            in
              case written of
                  NONE => raise Match
                | SOME forms => first (stood forms)
            end
    val (store1, conclusion_stood) =
      meet (#store fresh) (#conclusion fresh) (w, #conclusion)
    val (consumed, supplied, remaining, (store2, stood)) =
      if is_elim then
        let
          val (assumption_pos, major) = valOf assumption
          val rule_major = hd (#premises fresh)
          fun stood ({assumptions, ...} : clasetGoal.spellings) =
            List.nth (assumptions, assumption_pos - 1)
        in
          (SOME assumption_pos, [major], tl (#premises fresh),
           meet store1 rule_major (major, stood))
        end
      else (NONE, [], #premises fresh, (store1, conclusion_stood))
    val residual_terms = remaining @ #hyps fresh
    val met = case supplied of [major] => major | _ => w
    val loosened =
      if clasetGoal.is_search node andalso not (null residual_terms) then
        loosened_by node pos
          {store = store2, created = #terms (#metas fresh), met = met}
      else []
    val _ =
      if not (admit {store = store2, created = #metas fresh,
                     residual = residual_terms}) orelse
         not (null loosened) andalso clasetGoal.may_leave_out_loose node pos
      then raise Match
      else ()
    val (final_store, normalized_rule) =
      settle_rule mode (#core fresh) (#metas fresh)
        (asl, clasetGoal.context node) note_skip
        residual_terms store2
    val (all_premises, _) =
      split_imp_prefix "try_rule" (length (#premises fresh))
        (concl normalized_rule)
    val normalized_premises =
      if is_elim then
        (case all_premises of
             _ :: premises => premises
           | [] =>
               raise mk_HOL_ERR "clasetStep" "try_rule"
                 "an elimination rule has no major premise")
      else all_premises
    (* A Match step binds only the rule's own unknowns, and [settle_rule]
       has grounded every one of them into [normalized_rule], so nothing
       the children hold can mention them.  The children keep the store
       they had: carried on, those dead bindings would make every later
       store lookup and normalization of the branch pay for them. *)
    val working =
      case mode of
          clasetUnify.Match => node
        | clasetUnify.Unify => clasetGoal.extend_store final_store node
    val (children, child_store) =
      clasetGoal.children working
        {pos = pos, premises = normalized_premises, consumed = consumed}
    val child_goals = map (cgoal_render child_store) children
    val supplied_thms =
      case (is_elim, assumption) of
          (true, SOME (_, major)) =>
            [supplied_major_thm final_store major (hd all_premises)]
        | _ => []
    val target = normalize_term child_store w
    fun validation child_thms =
      rule_validation normalized_rule supplied_thms
        (ListPair.map full_prefix_rebuild (children, normalized_premises))
        target child_thms
    val old_params = #params (clasetGoal.goal_at node pos)
    fun child_eigens ({params, ...} : clasetGoal.cgoal) =
      (* Both child constructors append fresh parameters to the input. *)
      if Portable.pointer_eq (params, old_params) then []
      else map (fst o dest_var) (List.drop (params, length old_params))
    val new_eigens = map child_eigens children
    val created = #metas fresh
    val (original, variant, postponed) = origin ()

    (* The prefixes the children took, read as [clasetGoal.children] read
       them, against the store the search had then. *)
    fun replay_instance store =
      {theorem = replay_theorem normalized_rule store, elim = is_elim,
       consumed = consumed, parameters = old_params,
       eigenvariables = new_eigens,
       prefixes =
         map (clasetReplay.exact_prefix_descriptor o
              normalize_term final_store)
           normalized_premises}
    val action = clasetReplay.rule_action replay_instance
  in
    (Direct
       {kind =
          RuleApplication
            {original = original, theorem = theorem,
             variant = variant, elim = is_elim},
        created = created,
        result = (child_goals, validation), children = SOME children,
        action = action,
        closed = map (fn _ => NONE) children,
        written =
          clasetGoal.without_written node pos {met_as_written = stood}
            (case assumption of
                 SOME (_, major) => major
               | NONE => w),
        noted =
          if null loosened then nothing_noted
          else before_step (clasetGoal.loose_taken loosened),
        store = child_store},
     (* The major premise is consumed, and so is not a child. *)
     if is_elim then map (fn position => position - 1) postponed
     else postponed)
  end
  handle Match => raise Match
       | HOL_ERR _ => raise Match
       | Empty => raise Match

val empty_rule_metas : clasetUnify.rule_metas = {terms = [], types = []}
val unify_config =
  {mode = clasetUnify.Unify, rule_metas = empty_rule_metas,
   imitate = clasetUnify.NoImitation}

type unifying_assumption_context =
  {asl : term list, w : term, store : clasetMeta.store}

fun prepare_unifying_assumption node pos : unifying_assumption_context =
  let
    val (asl, w) = clasetGoal.render node pos
  in
    {asl = asl, w = w, store = clasetGoal.store node}
  end

fun unifying_assumption_candidate
      ({w, store = initial_store, ...} : unifying_assumption_context)
      (asm_pos, asm) =
  case clasetUnify.unify initial_store unify_config (w, asm) of
          NONE => NONE
        | SOME store =>
            let
              fun validation [] =
                    assumption_thm (normalize_term store asm)
                      (normalize_term store w)
                | validation _ =
                    raise mk_HOL_ERR "clasetStep"
                      "unifying_assumption_results"
                      "assumption validation has children"
            in
              SOME
                (Direct
                  {kind = Assumption asm_pos, created = no_created,
                   result = ([], validation),
                   children = SOME [],
                   action = clasetReplay.assumption_action asm_pos,
                   closed = [], written = I, noted = nothing_noted,
                   store = store})
            end

(* [clasetRules.bound_first_order] moves an equation premise that
   reflexivity closes behind a premise stated after it.  Where it was
   stated, an assumption may state it, and name what the later premises
   need: [inj_onD]'s [f x = f y] against [f a = f b].  So the
   applications that close it there by an assumption, oldest assumption
   first, come before the one that leaves it for last.  An equation the
   goal has already settled is closed on sight wherever it stands. *)
fun postponed_first (direct, []) = seq.result direct
  | postponed_first
      (direct as
         Direct
           (fields as
              {result = (goals, validation), children, closed, store,
               ...}),
       postponed) =
      let
        val origin = ("clasetStep", "postponed_first")
        fun close_at index closing =
          let
            fun combined theorems =
              validation
                (List.take (theorems, index) @
                 #2 (direct_result closing) [] ::
                 List.drop (theorems, index))
          in
            Direct
              (upd_direct fields
                 (Fld #result
                    (clasetNorm.delete_nth origin goals (index + 1),
                     combined))
                 (Fld #children
                    (Option.map
                       (fn values =>
                         clasetNorm.delete_nth origin values (index + 1))
                       children))
                 (Fld #closed
                    (clasetNorm.splice_nth origin closed (index + 1)
                       [SOME closing]))
                 (Fld #store (direct_store closing)) $$)
          end
        fun closings index =
          let val (asl, w) = List.nth (goals, index)
          in
            if null (clasetGoal.marked_terms [w]) then seq.empty
            else
              seq.map (close_at index)
                (map_numbered_results_oldest_first
                   (unifying_assumption_candidate
                      {asl = asl, w = w, store = store})
                   asl)
          end
      in
        seq.append (seq.flatten (seq.fromList (map closings postponed)))
          (seq.result direct)
      end

(* The major premise is the last immediate one and comes fixed from the
   caller; the earlier premises are resolved against the assumptions here.
   Committing to their first unifier would hide every conclusion but one of
   a rule with several premises, so each earlier premise contributes all of
   its choices and the combinations are enumerated lazily: a caller that
   inspects only the leading alternatives pays for those alone.  Each
   result carries the assumption it adds, for the duplicate filter in
   [forward_rule_results]. *)
fun try_forward charge mode {source, prepared} immediate positioned node pos
    (major_pos, major) =
  let
    val (asl, w) = clasetGoal.render node pos
    val fresh = freshen_prepared node pos (Portable.HOLSusp.force prepared)
    val all_premises = #premises fresh
    val _ =
      if immediate > 0 andalso immediate <= length all_premises then ()
      else raise Match
    val immediate_premises = List.take (all_premises, immediate)
    val major_premise = List.last immediate_premises
    val config = {mode = mode, rule_metas = #metas fresh,
                  imitate = clasetUnify.NoImitation}
    val _ = charge ()
    val major_store =
      case clasetUnify.unify (#store fresh) config
        (major_premise, major)
      of
          NONE => raise Match
        | SOME store => store
    val earlier = List.take (immediate_premises, immediate - 1)
    val residual_terms =
      List.drop (all_premises, immediate) @
      [#conclusion fresh] @ #hyps fresh

    fun build (positions, matched_store) =
      let
        val (final_store, normalized_rule) =
          settle_rule mode (#core fresh) (#metas fresh)
            (asl, clasetGoal.context node) no_note
            residual_terms matched_store
        val (normalized_premises, _) =
          strip_imp_only (concl normalized_rule)
        val supplied =
          ListPair.map
            (fn (premise, position) =>
              supplied_major_thm final_store (nth1 asl position) premise)
            (List.take (normalized_premises, immediate), positions)
        val forward = Drule.LIST_MP supplied normalized_rule
        val added = concl forward
        val parent = clasetGoal.goal_at node pos
        val child = clasetGoal.cons_assumption added parent
        val child_goal = cgoal_render final_store child
        val target = normalize_term final_store w

        fun validation [child_thm] =
              let val result = Drule.PROVE_HYP forward child_thm
              in align_conclusion target result end
          | validation _ =
              raise mk_HOL_ERR "clasetStep" "try_forward"
                "forward validation arity"

        fun replay_instance store =
          {theorem = replay_theorem normalized_rule store,
           immediate = immediate,
           assumptions = positions}
      in
        (added,
         Direct
           {kind =
              RuleApplication
                {original = source, theorem = source,
                 variant = MakeElim, elim = true},
            created = #metas fresh,
            result = ([child_goal], validation),
            children = SOME [child],
            action = clasetReplay.forward_rule_action replay_instance,
            closed = [NONE], written = I, noted = nothing_noted,
            store = final_store})
      end
    (* The stack is the multi-premise cursor.  Charge before removing a
       candidate from its frame, so a cutoff resumes at that comparison.
       Exact matches precede unification matches. *)
    datatype work =
        Expand of term list * int list * clasetMeta.store
      | CheckExact of
          term * term Portable.HOLSusp.susp *
          term list * int list * clasetMeta.store *
          (int * term) list * (int * term) list
      | CheckUnify of
          term * term list * int list * clasetMeta.store *
          (int * term) list
    val pending = ref [Expand (earlier, [], major_store)]

    fun next_assignment () =
      case !pending of
          [] => NONE
        | Expand ([], positions, store) :: rest =>
            (pending := rest;
             SOME (List.rev positions @ [major_pos], store))
        | Expand (premise :: later, positions, store) :: rest =>
            let
              (* The store is fixed throughout this exact scan. Delay
                 normalization until its first charged comparison. *)
              val normalized = Portable.HOLSusp.delay
                (fn () => normalize_term store premise)
            in
              pending :=
                CheckExact
                  (premise, normalized, later, positions, store,
                   Portable.HOLSusp.force positioned, []) :: rest;
              next_assignment ()
            end
        | CheckExact
            (premise, _, later, positions, store, [], mismatched) ::
            rest =>
            (pending :=
               CheckUnify
                 (premise, later, positions, store,
                  List.rev mismatched) :: rest;
             next_assignment ())
        | CheckExact
            (premise, normalized, later, positions, store,
             (position, assumption) :: remaining, mismatched) :: rest =>
            let
              val _ = charge ()
              val equal = closing_equal_normalized store
                (Portable.HOLSusp.force normalized) assumption
              val tail =
                CheckExact
                  (premise, normalized, later, positions, store, remaining,
                   if equal then mismatched
                   else (position, assumption) :: mismatched) :: rest
            in
              pending :=
                if equal then
                  Expand (later, position :: positions, store) :: tail
                else tail;
              next_assignment ()
            end
        | CheckUnify (_, _, _, _, []) :: rest =>
            (pending := rest; next_assignment ())
        | CheckUnify
            (premise, later, positions, store,
             (position, assumption) :: remaining) :: rest =>
            let
              val _ = charge ()
              val next =
                clasetUnify.unify store config (premise, assumption)
              val tail =
                CheckUnify
                  (premise, later, positions, store, remaining) :: rest
            in
              pending :=
                (case next of
                     NONE => tail
                   | SOME next_store =>
                       Expand
                         (later, position :: positions, next_store) ::
                       tail);
              next_assignment ()
            end

    fun next_result () =
      case next_assignment () of
          NONE => NONE
        | SOME assignment =>
            (case total build assignment of
                 NONE => next_result ()
               | SOME result => SOME result)
  in
    seq.fresult next_result
  end
  handle Match => raise Match
       | HOL_ERR _ => raise Match
       | Empty => raise Match

fun forward_rule_results charge mode rule immediate (node, pos) =
  let
    val assumptions = #asl (clasetGoal.goal_at node pos)
    val parent_store = clasetGoal.store node
    (* Only the earlier immediate premises scan the rendered assumptions. *)
    val positioned = Portable.HOLSusp.delay
      (fn () => numbered (#1 (clasetGoal.render node pos)))

    val remaining =
      ref (numbered assumptions)
    val current = ref (NONE : (term * direct) seq.seq option)

    fun attempts () =
      case !current of
          SOME candidates =>
            (case seq.cases candidates of
                 SOME (candidate, rest) =>
                   (current := SOME rest; SOME candidate)
               | NONE =>
                   (current := NONE; attempts ()))
        | NONE =>
            (case !remaining of
                 [] => NONE
               | (position, major) :: rest =>
                   let
                     val next =
                       (SOME
                         (try_forward charge mode rule immediate positioned
                           node pos (position, major))
                        handle Match => NONE)
                   in
                     remaining := rest;
                     current := next;
                     attempts ()
                   end)

    (* Rule-local metas are fresh for every alternative.  Only bindings
       of pre-existing metas change the search state seen by the parent. *)
    type effect =
      {terms : (term * term) list,
       types : (hol_type * hol_type) list}

    fun effect_of store
        ({terms = created_terms, types = created_types} :
           clasetUnify.rule_metas) : effect =
      let
        val {terms, types} = clasetMeta.bindings store
        fun original_term (meta, _) =
          not (List.exists (clasetMeta.same_meta meta) created_terms)
        fun original_type (tymeta, _) =
          not (List.exists (clasetMeta.same_tymeta tymeta)
            created_types)
      in
        {terms =
           map (fn (meta, value) =>
             (meta, normalize_term store value))
             (List.filter original_term terms),
         types =
           map (fn (tymeta, value) =>
             (tymeta, clasetMeta.norm_type store value))
             (List.filter original_type types)}
      end

    fun same_effect (left : effect) (right : effect) =
      ListPair.allEq
        (fn ((left_meta, left_value),
             (right_meta, right_value)) =>
          clasetMeta.same_meta left_meta right_meta andalso
          aconv left_value right_value)
        (#terms left, #terms right) andalso
      ListPair.allEq
        (fn ((left_meta, left_value),
             (right_meta, right_value)) =>
          clasetMeta.same_tymeta left_meta right_meta andalso
          Type.compare (left_value, right_value) = EQUAL)
        (#types left, #types right)

    (* Index conclusions in the parent store. Delay insertion until the
       next comparison so a single result never needs a normalized key. *)
    val seen = ref (Portable.HOLSusp.delay (fn () => Termtab.empty))

    fun remember added store created =
      let
        val index = Portable.HOLSusp.force (!seen)
        val effect = Portable.HOLSusp.delay (fn () => effect_of store created)
        val normalized =
          Portable.HOLSusp.delay (fn () => normalize_term parent_store added)
        fun conclusion () = Portable.HOLSusp.force normalized
        fun duplicate prior =
          same_effect (Portable.HOLSusp.force effect)
            (Portable.HOLSusp.force prior)
      in
        if Termtab.is_empty index orelse
           not (List.exists duplicate
                  (Termtab.lookup_list index (conclusion ())))
        then
          (seen := Portable.HOLSusp.delay
             (fn () => Termtab.cons_list (conclusion (), effect) index);
           true)
        else false
      end

    (* Hold a produced candidate across a cutoff. *)
    val candidate_pending = ref (NONE : (term * direct) option)

    fun already_assumed _ _ [] = false
      | already_assumed store added assumptions =
          List.exists (closing_equal store added) assumptions

    fun distinct () =
      case !candidate_pending of
          NONE =>
            (case attempts () of
                 NONE => NONE
               | SOME candidate =>
                   (candidate_pending := SOME candidate;
                    distinct ()))
        | SOME (added, direct) =>
            (charge ();
             candidate_pending := NONE;
             let
               val store = direct_store direct
             in
               if not (already_assumed store added assumptions) andalso
                  remember added store (direct_created direct)
               then SOME direct
               else distinct ()
             end)
  in
    seq.fresult distinct
  end

(* [derive] runs before each lazy constructor pair a Unify lookup derives
   afresh; see [clasetLib.prepared_classical_candidates]. *)
fun rule_candidates derive mode part (node, pos) =
  candidates derive (clasetGoal.store node) mode part
    (clasetGoal.lookup_spellings node pos)

(* The rules only the applied spelling of a membership in an unknown set
   reaches, [held] ([clasetGoal.held_back_spellings]); see
   [held_back_results]. *)
fun held_back_candidates mode part (input as (node, _)) held =
  let
    val first = rule_candidates listUtil.no_checkpoint mode part input
    fun offered ((tag, _), _) =
      List.exists (fn ((tag', _), _) => tag_equal (tag, tag')) first
  in
    List.filter (not o offered)
      (candidates listUtil.no_checkpoint (clasetGoal.store node) mode part
         held)
  end

(* The heads an elimination's major premise reads under
   ([clasetUnify.head_readings]), none where one of them is a variable of
   the rule's. *)
fun major_premise_heads ({variables, body, ...} : clasetLib.prepared_form) =
  let
    fun variable head = List.exists (aconv head) variables
  in
    case #1 (strip_imp_only body) of
        [] => SOME []
      | major :: _ =>
          let val heads = clasetUnify.head_readings major
          in if List.exists variable heads then NONE else SOME heads end
  end

fun compatible_heads heads reading =
  List.exists (fn head => not (clasetUnify.rigid_apart (head, reading))) heads

fun meets_major readings node pos prepared =
  let
    val rule_heads = Portable.HOLSusp.delay
      (fn () => major_premise_heads (Portable.HOLSusp.force prepared))
    fun meets major_pos major =
      case Portable.HOLSusp.force rule_heads of
          NONE => true
        | SOME heads =>
            let
              fun possible form =
                List.exists (compatible_heads heads) (readings form)
            in
              possible major orelse
              (case clasetGoal.written_spellings node pos of
                   NONE => false
                 | SOME {assumptions, ...} =>
                     List.exists possible
                       (List.nth (assumptions, major_pos - 1)))
            end
  in
    meets
  end

(* [major_admitted] says which assumptions, numbered from 1, an
   elimination may take as its major premise.  An assumption whose every
   reading is [clasetUnify.rigid_apart] from every reading of the major
   premise is passed over unfreshened: the attempt could only fail. *)
fun reviewed_applications review intro admit major_admitted note_skip mode
      imitate cs duplicated tag_filter get_tagged (node, pos) =
  seq.delay
    (fn () =>
      let
        val (asl, _) = clasetGoal.render node pos
        val tagged = get_tagged ()
        fun applications (entry as (_, (is_elim, theorem)), shared) =
          let
            val prepared = prepared_entry (entry, shared)
            val many_majors =
              is_elim andalso
              (case asl of _ :: _ :: _ => true | _ => false)
            val origin = replay_origin many_majors cs duplicated theorem
            val meets =
              meets_major clasetUnify.head_readings node pos prepared
            fun attempt assumption =
              (clasetGoal.note_attempt node;
               total (try_rule_admitting admit note_skip mode imitate origin
                        node pos entry prepared) assumption)
          in
            if is_elim then
              seq.flatten
                (seq.map postponed_first
                   (map_numbered_results
                      (fn major as (major_pos, major_term) =>
                         if major_admitted major_pos andalso
                            meets major_pos major_term
                         then review theorem major
                                (fn () => attempt (SOME major))
                         else NONE)
                      asl))
            else
              seq.delay
                (fn () =>
                  case attempt NONE of
                      SOME result => intro result
                    | NONE => seq.empty)
          end

        fun entries [] = seq.empty
          | entries ((entry as ((tag, _), _)) :: rest) =
              if tag_filter tag then
                case seq.cases (applications entry) of
                    NONE => entries rest
                  | SOME (result, tail) =>
                      seq.cons result
                        (seq.append tail (seq.delay (fn () => entries rest)))
              else entries rest
      in
        entries tagged
      end)

fun ordinary _ _ attempt = attempt ()
val rule_applications_with = reviewed_applications ordinary
val rule_applications_admitting = rule_applications_with postponed_first

fun rule_applications note_skip mode =
  rule_applications_admitting (fn _ => true) (fn _ => true) note_skip mode
    clasetUnify.NoImitation

fun all_tags _ = true

(* Whether [store] makes each unknown set of [node] it chooses, the rule's
   own unknowns ([created]) aside, one that holds of nothing: [\x. P], for
   a proposition [P] a contradictory fact refutes. *)
fun chooses_empty_sets node store created =
  let
    fun chosen meta =
      not (List.exists (clasetMeta.same_meta meta) created)
    fun empty meta =
      let val set = clasetMeta.norm store meta
      in
        is_abs set andalso
        let val (element, body) = dest_abs set
        in not (free_in element body) end
      end
    val {terms, ...} =
      clasetMeta.new_bindings (clasetGoal.store node) store
  in
    case List.filter chosen terms of
        [] => false
      | sets => List.all empty sets
  end

(* A membership in an unknown set, applied, is an application of an
   unknown: it meets every rule about anything of one argument, and each
   would choose the set its own way.  So the rules only that spelling
   reaches are offered after all the others.  Among them, every
   contradictory fact makes the set one more spelling of the empty set
   and closes the goal; those are one choice, and once one is offered the
   rest are not tried.

   An elimination only a held-back spelling reaches takes as its major
   premise only an assumption that has one: every spelling of any other
   assumption was looked up for the rules before them, and a rule found
   there is not held back. *)
fun held_back_results cs part (input as (node, pos)) =
  case clasetGoal.held_back_spellings node pos of
      NONE => seq.empty
    | SOME held =>
        let
          val offered = ref false
          fun admit {store, created = {terms, types = _}, residual} =
            not (!offered andalso null residual andalso
                 chooses_empty_sets node store terms)
          fun note direct =
            (if null (#1 (direct_result direct)) andalso
                chooses_empty_sets node (direct_store direct)
                  (#terms (direct_created direct))
             then offered := true
             else ();
             direct)
          val held_majors = Vector.fromList (#assumptions held)
          fun held_major major_pos =
            not (null (Vector.sub (held_majors, major_pos - 1)))
        in
          seq.map note
            (rule_applications_admitting admit held_major no_note
               clasetUnify.Unify clasetUnify.NoImitation cs false all_tags
               (fn () =>
                  held_back_candidates clasetUnify.Unify part input held)
               input)
        end

fun safe_parts cs = [clasetLib.safe0_part cs, clasetLib.safep_part cs]
fun rule_parts cs = safe_parts cs @ [clasetLib.unsafe_part cs]

type application =
  {store : clasetMeta.store, created : clasetUnify.rule_metas,
   residual : term list}

fun universal_body tm =
  case strip_forall tm of
      ([], _) =>
        Option.map
          (fn (bound, predicate) =>
             let val variable = genvar (type_of bound)
             in
               #2 (clasetRules.read_apart
                     ([variable], mk_comb (predicate, variable)))
             end)
          (clasetReplay.eta_forall_predicate tm)
    | quantified => SOME (#2 (clasetRules.read_apart quantified))

(* Add the conclusions and the assumptions that the safe steps can make of
   a formula concluded, or assumed.  They open no universal assumed. *)
fun reached_concluding tm (concluded, assumed) =
  let val found = (tm :: concluded, assumed)
  in
    if is_imp_only tm then
      reached_assuming (rand (rator tm)) (reached_concluding (rand tm) found)
    else if is_conj tm orelse is_disj tm then
      reached_concluding (rand (rator tm))
        (reached_concluding (rand tm) found)
    else if is_neg tm then reached_assuming (rand tm) found
    else
      case universal_body tm of
          SOME body => reached_concluding body found
        | NONE => found
  end
and reached_assuming tm (concluded, assumed) =
  let val found = (concluded, tm :: assumed)
  in
    if is_conj tm orelse is_disj tm then
      reached_assuming (rand (rator tm)) (reached_assuming (rand tm) found)
    else if is_imp_only tm then
      reached_concluding (rand (rator tm)) (reached_assuming (rand tm) found)
    else if is_neg tm then reached_concluding (rand tm) found
    else
      case strip_exists tm of
          ([], _) => found
        | quantified =>
            reached_assuming (#2 (clasetRules.read_apart quantified)) found
  end

(* Whether a safe rule can take a premise of the application, or what the
   safe steps make of one. *)
fun meets_safe_rule cs ({store, residual, ...} : application) =
  let
    val (concluded, assumed) =
      List.foldl (fn (tm, found) =>
          reached_concluding (normalize_term store tm) found)
        ([], []) residual
    val forms =
      {conclusion = concluded, assumptions = map (fn tm => [tm]) assumed}
    fun takes part =
      not (List.null (candidates listUtil.no_checkpoint store
                        clasetUnify.Unify part forms))
  in
    List.exists takes (safe_parts cs)
  end

(* The opened rules of a part that the goal's conclusion meets. *)
fun opened_candidates_at (node, pos) part =
  clasetLib.opened_candidates clasetMeta.is_meta part
    (#conclusion (clasetGoal.lookup_spellings node pos))

(* The safe step opens a universal, and a rule that concludes one then
   meets nothing: [RA z ==> !w. RD w] at [RD w], or an induction rule.  So
   a goal is offered these rules opened as well, after its other steps.
   The unsafe step applies all of them, by unification.  The safe step
   never comes back, and a rule declared safe can ask for more than what
   is left of the goal needs, so only the safe step of a tactic that ends
   after it ([final_safe_step_in]) applies them, by matching.

   They apply where the universal's variables become the names the goal
   introduced last and no assumption has ever mentioned them: there the
   goal is what is left of the universal.  Applied to other names, a rule
   such as [(!w. RR w z) ==> !v. RR z v] would meet its own premise without
   end, and so would complete induction, once its hypothesis is used.
   Names from before the search, as those of the safe steps a method takes
   first, come after all its own, and in any order.

   A step that applies to any conclusion and leaves it as it is can change
   places with such a rule: it could be taken in each goal the rule leaves.
   So beside these steps a depth-first search is offered the rules once
   ([offered_beside]), and not again at every point of every order of them:
   that made it up to ten times as long for each variable of the goal.
   Below such a step the rules that cannot change places with it are still
   offered.  One kind has an unknown of its own in its premises, and the
   goal was split or introduced a name since: the unknown has one value for
   both parts, and none that holds the name.  The other has a premise that
   a safe rule can take, or a formula the safe steps make of it: taken, it
   does not come back when the step gives the assumption that proves it.
     [admitted] is told what [rule_applications_admitting] tells [admit]. *)
fun opened_results_admitting admitted mode cs parts (input as (node, pos)) =
  seq.delay
    (fn () =>
      let
        val candidates = List.concat (map (opened_candidates_at input) parts)
        val (asl, _) = clasetGoal.render node pos
        val offer =
          if List.null candidates then
            clasetGoal.Rules {divided = false, extended = false}
          else clasetGoal.opened_offer node pos
        fun offered (application as {store, created, residual}) =
          case offer of
              clasetGoal.EveryRule => true
            | clasetGoal.Rules {divided, extended} =>
                divided andalso
                unresolved_in_premises store created residual orelse
                extended andalso meets_safe_rule cs application
        val {handed_over, params} =
          if offer = clasetGoal.Rules {divided = false, extended = false}
          then {handed_over = [], params = []}
          else
            let
              val {handed_over, params} = clasetGoal.untouched_names node pos
              val unmentioned =
                List.filter (fn name => not (List.exists (free_in name) asl))
            in
              {handed_over = unmentioned handed_over,
               params = unmentioned params}
            end
        fun admit variables
              (application : application as
                 {store, created = {terms, ...}, ...}) =
          let
            val opened = List.drop (terms, length terms - variables)
            (* The safe step splits a name that is a pair. *)
            val taken =
              List.concat
                (map (clasetRules.pair_components o normalize_term store)
                   opened)
            val takes = List.filter (fn name => tmem name taken)
            val older = length params - length taken
          in
            if older >= 0 then
              length (takes (List.drop (params, older))) = length taken
            else
              length (takes params) = length params andalso
              length (takes handed_over) = ~older
          end andalso
          offered application andalso
          admitted application
        fun results (variables, entry) =
          rule_applications_admitting (admit variables) all_tags no_note
            mode clasetUnify.LastArguments cs false all_tags
            (fn () => [entry]) input
      in
        if List.null handed_over andalso List.null params then seq.empty
        else seq.flatten (seq.map results (seq.fromList candidates))
      end)

val opened_results = opened_results_admitting (fn _ => true)

(* Isabelle's [?P ?x] meets every rule, and the truth, swapped, closes
   [~(?P ?x)] with [?P] the constant function [\x. T].  Here the index
   reads an applied unknown as an application, and the unifier is first
   order, so neither reaches that rule.  Offered after every other step,
   and only at a formula that is an applied unknown or its negation, the
   rules with no subgoals ([clasetLib.closing_classical_candidates]) are
   tried with imitation of a closed term, from the safe and then the
   unsafe rules; an elimination takes only such an assumption as its
   major premise. *)
fun closing_results cs (input as (node, pos)) =
  let
    val (asl, w) = clasetGoal.render node pos
    fun formulas tm = if applied_unknown tm then [tm] else []
    val conclusion = formulas w
    val assumptions = map formulas asl
  in
    if null conclusion andalso List.all null assumptions then seq.empty
    else
      let
        val majors = Vector.fromList assumptions
        fun major_admitted major_pos =
          not (null (Vector.sub (majors, major_pos - 1)))
        fun results part =
          rule_applications_admitting (fn _ => true) major_admitted no_note
            clasetUnify.Unify clasetUnify.Constant cs false all_tags
            (fn () =>
               clasetLib.closing_classical_candidates clasetMeta.is_meta part
                 {conclusion = conclusion, assumptions = assumptions})
            input
      in
        seq.append (results (clasetLib.safe0_part cs))
          (seq.delay (fn () => results (clasetLib.unsafe_part cs)))
      end
  end

fun reviewed_results review derive note_skip mode cs duplicated part
      tag_filter input =
  let
    val results =
      reviewed_applications review postponed_first (K true) (K true)
        note_skip mode clasetUnify.NoImitation cs duplicated tag_filter
        (fn () => rule_candidates derive mode part input) input
  in
    if mode = clasetUnify.Unify then
      seq.append results
        (seq.delay (fn () => held_back_results cs part input))
    else results
  end

val rule_results_with = reviewed_results ordinary

fun rule_results note_skip =
  rule_results_with listUtil.no_checkpoint note_skip

(* The attempts stay lazy: an introduction does not inspect the goal
   until its delayed attempt is pulled, and an elimination walks the
   assumption list incrementally. *)
fun rule_attempts attempt elim node pos =
  if elim then
    let
      fun eliminations _ [] = seq.empty
        | eliminations assumption_pos (major :: rest) =
            seq.append
              (attempt (SOME (assumption_pos, major)))
              (seq.delay
                (fn () => eliminations (assumption_pos + 1) rest))
    in
      eliminations 1 (#asl (clasetGoal.goal_at node pos))
    end
  else attempt NONE

fun supplied_rule_results_with charge note_skip mode cs
    {theorem, elim} (node, pos) =
  let
    val tag : clasetLib.tag = {weight = 0, subgoals = 0, index = 0}
    val entry = (tag, (elim, theorem))
    val prepared = prepare_rule elim theorem
    val origin = replay_origin elim cs false theorem
    fun readings form =
      if clasetNorm.is_membership form then clasetUnify.head_readings form
      else clasetUnify.closing_heads form
    val meets = meets_major readings node pos prepared
    fun eligible NONE = true
      | eligible (SOME (i, major)) = meets i major
    val try_rule =
      try_rule_admitting (fn _ => true) note_skip mode clasetUnify.NoImitation
        origin node pos entry prepared
    fun apply assumption =
      if eligible assumption then SOME (try_rule assumption) else NONE

    (* A supplied elimination still spends one attempt per assumption,
       including a mismatch detected before freshening. *)
    fun attempt assumption =
      seq.delay
        (fn () =>
          (charge ();
           clasetGoal.note_attempt node;
           case total apply assumption of
               SOME (SOME result) => postponed_first result
             | _ => seq.empty))

  in
    rule_attempts attempt elim node pos
  end

fun subgoals_are expected ({subgoals, ...} : clasetLib.tag) =
  subgoals = expected

fun is_product_type ty =
  case total Type.dest_type ty of
      SOME ("prod", [_, _]) => true
    | _ => false

(* Isabelle splits the whole parameter prefix of a subgoal at once, so the
   test looks through the leading universals and not only at the first. *)
fun paired_forall term =
  case total dest_forall term of
      SOME (bound, body) =>
        is_product_type (type_of bound) orelse paired_forall body
    | NONE => false

(* Isabelle splits the subgoal's parameters, and a HOL4 subgoal's free
   variables are exactly those: the goal claims its conclusion for all of
   them.  Reading the step off the engine's own parameter list instead
   would not survive the tactics built on it -- CLARIFY re-enters from a
   plain goal at each step, so the variable a rule stripped out of its
   premise is an ordinary free variable by the time the next step looks.
   Metavariables are excluded: they stand for the schematic variables
   Isabelle's parameter split never touches, and taking one apart would
   commit the search to a pair before it has chosen the witness. *)
fun splittable_variable (asl, w) =
  let
    fun splittable variable =
      is_product_type (type_of variable) andalso
      not (clasetMeta.is_meta variable)
  in
    List.find splittable (free_varsl (w :: asl))
  end

(* A universal is taken apart however it is spelt: a rule instance
   writes [!x. P x] as [$! P] once its predicate is eta-contracted, and
   Isabelle's allI resolves against [All P] alike, naming the parameter
   [x] when the predicate names none. *)
fun forall_bound tm =
  case total dest_forall tm of
      SOME (bound, _) => SOME bound
    | NONE =>
        Option.map (fn (bound, _) => mk_var ("x", type_of bound))
          (clasetReplay.eta_forall_predicate tm)

(* Whether a rule of the claset meets the atom as it stands and not once its
   pairs are reduced, while a safe step takes the reduct apart: with
   [UNCURRY (\x y. p x /\ q y) (a, b)] reduced to [p a /\ q b], the
   conjuncts are all that is left when an unsafe rule's turn comes.  A safe
   rule headed by a variable takes any formula of its type and tells nothing
   of the pair, and what it takes no later step gets back.  The index
   decides, so the answer depends on the terms alone. *)
fun met_only_as_written cs node atom =
  let
    val reduct = rhs (concl (clasetNorm.paired_reduce_conv atom))
    val safe_parts = [clasetLib.safe0_part cs, clasetLib.safep_part cs]
    fun offered mode tm part =
      candidates listUtil.no_checkpoint (clasetGoal.store node) mode part
        {conclusion = [tm], assumptions = [[tm]]}
    fun taken_apart () =
      is_imp_only reduct orelse isSome (forall_bound reduct) orelse
      List.exists (not o null o offered clasetUnify.Match reduct) safe_parts
    fun headed (candidate as ((_, (is_elim, _)), _)) =
      let
        val {variables, body, ...} : clasetLib.prepared_form =
          Portable.HOLSusp.force (prepared_entry candidate)
        val (premises, conclusion) = strip_imp_only body
        val formula = if is_elim then hd premises else conclusion
      in
        not (tmem (fst (strip_comb formula)) variables)
      end
    fun only_as_written counts part =
      let
        val others = offered clasetUnify.Unify reduct part
        fun known ((tag, _), _) =
          List.exists (fn ((tag', _), _) => tag_equal (tag, tag')) others
      in
        List.exists (fn candidate => not (known candidate) andalso
                                     counts candidate)
          (offered clasetUnify.Unify atom part)
      end
  in
    taken_apart () andalso
    (List.exists (only_as_written headed) safe_parts orelse
     only_as_written (K true) (clasetLib.unsafe_part cs))
  end

(* A search leaves a formula with such an atom to the rule, and reduces it
   where the unsafe steps are tried ([left_split_results_in]). *)
fun left_as_written cs node (_, atoms) =
  clasetGoal.is_search node andalso
  List.exists (met_only_as_written cs node) atoms

(* Isabelle's safe wrappers act ahead of the safe steps, and blast uses
   none: its implication step leaves a tupled redex as it stands.  [split]
   says which formulas that hold a pair to reduce the split step leaves,
   and is NONE where there is no such step. *)
fun builtin_steps_in split ctxt (node, pos) =
  let
    val rendered as (_, w) = clasetGoal.render node pos

    fun make_written written initial_store kind action tactic =
      case total (fn () => tactic rendered ctxt) () of
          NONE => seq.empty
        | SOME (result as (goals, _)) =>
            let
              val lifted = clasetGoal.lift_children node pos goals
              val children = map #1 lifted
              val child_params = map #2 lifted
              val store =
                case clasetGoal.register_eigens
                       (List.concat child_params) initial_store of
                    SOME registered => registered
                  | NONE =>
                      raise mk_HOL_ERR "clasetStep" "builtin_results"
                        "a generated parameter is not fresh"
            in
              seq.result
                (Direct
                  {kind = kind, created = no_created, result = result,
                   children = SOME children,
                   action = action,
                   closed = map (fn _ => NONE) children,
                   written = written, noted = nothing_noted, store = store})
            end
    val make = make_written I

    fun split_conv (left, reduced) =
      let val positions = map #1 left
      in
        make_written (fn kept => List.concat (map #2 reduced) @ kept)
          (clasetGoal.store node) SplitConv
          (clasetReplay.split_conv_action positions)
          (clasetReplay.SPLIT_CONV_EXCEPT_TAC positions)
      end
    val split_formulas =
      case split of
          NONE => ([], [])
        | SOME left =>
            if clasetGoal.has_split_redex node pos then
              List.partition left (clasetGoal.split_redexes node pos)
            else ([], [])
  in
    if not (null (#2 split_formulas)) then split_conv split_formulas
    else if is_imp_only w then
      make (clasetGoal.store node) Disch clasetReplay.disch_action
        Tactic.DISCH_TAC
    else if paired_forall w then
      make (clasetGoal.store node) SplitPaired
        clasetReplay.split_paired_action clasetReplay.SPLIT_PAIRED_TAC
    else
      case splittable_variable rendered of
          SOME target =>
            let
              val base = fst (dest_var target)
              val (first_type, second_type) =
                pairSyntax.dest_prod (type_of target)
              val (left, store) =
                clasetGoal.fresh_eigen node (mk_var (base ^ "_1", first_type))
              val (right, _) =
                clasetGoal.fresh_eigen node (mk_var (base ^ "_2", second_type))
              val names =
                {variable = base, left = fst (dest_var left),
                 right = fst (dest_var right)}
            in
              make store SplitPaired
                (clasetReplay.split_paired_var_action names)
                (clasetReplay.SPLIT_PAIRED_VAR_TAC names)
            end
        | NONE =>
            case forall_bound w of
              SOME bound =>
              let
                val (fresh, store) = clasetGoal.fresh_eigen node bound
                val name = fst (dest_var fresh)
              in
                make store Gen (clasetReplay.gen_action name)
                  (clasetReplay.GEN_NAMED_TAC name)
              end
            | NONE => seq.empty
  end

fun builtin_results_in ctxt cs (input as (node, _)) =
  builtin_steps_in (SOME (left_as_written cs node)) ctxt input

(* The split step at what the safe one left. *)
fun left_split_results_in ctxt (input as (node, pos)) =
  if clasetGoal.is_search node andalso clasetGoal.has_split_redex node pos
  then builtin_steps_in (SOME (K false)) ctxt input
  else seq.empty

(* A rule writes an unknown pair out where it meets a formula that reads
   it.  An implication or a universal is taken apart by a built-in step and
   not by a rule, so where a tupled abstraction applied to an unknown pair
   is one, in the conclusion or negated in an assumption, a step writes the
   pair out for it.  Every pair is one, but another goal may ask for it in
   another spelling, so this comes after the other steps. *)
fun split_unknown_results_in derive (node, pos) =
  let
    (* Eta contraction can leave the connective waiting for a component,
       as in [UNCURRY (\x. $==> (P x))]. Splitting supplies it. *)
    fun taken_apart tm =
      case total dest_abs tm of
          SOME (_, body) => taken_apart body
        | NONE =>
            let val (head, args) = strip_comb tm
            in
              same_const head boolSyntax.implication orelse
              same_const head boolSyntax.universal orelse
              (same_const head pairSyntax.uncurry_tm andalso
               not (null args) andalso taken_apart (hd args))
            end
    fun unknown tm =
      if taken_apart tm then
        let val pair = clasetNet.pair_unknown tm
        in if clasetMeta.is_meta pair then SOME pair else NONE end
      else NONE
    fun split unknown =
      let
        val _ = derive ()
        fun result (pair, store) =
          let
            val norm = clasetMeta.norm store
            val (asl, w) = clasetGoal.render node pos
          in
            Direct
              {kind = SplitUnknown,
               created = {terms = pair, types = []},
               result = ([(map norm asl, norm w)], Lib.singleton_of_list),
               children = SOME [clasetGoal.goal_at node pos],
               action = clasetReplay.split_unknown_action,
               closed = [NONE], written = I, noted = nothing_noted,
               store = store}
          end
      in
        Option.map result
          (clasetUnify.write_pair_out unknown (clasetGoal.store node))
      end
  in
    seq.delay
      (fn () =>
        let val (asl, w) = clasetGoal.render node pos
        in
          seq.mapPartial split
            (seq.fromList
               (Lib.op_mk_set clasetMeta.same_meta
                  (List.mapPartial unknown
                     (w :: List.mapPartial (total dest_neg) asl))))
        end)
  end

(* A disjunction can leave a negated universal with its predicate
   eta-contracted. Swap a predicate constant too, but not a bare
   unknown: a destruction can need the current goal to settle it.
   Build each swapped context only when that alternative is pulled. *)
fun swapped_builtin_results_in ctxt (node, pos) =
  seq.delay
    (fn () =>
      let
        val (asl, _) = clasetGoal.render node pos
        val store = clasetGoal.store node

        fun attempt (asm_pos, assumption) =
          let
            val positive = total dest_neg assumption
            val supported =
              case positive of
                  SOME tm =>
                    can dest_imp_only tm orelse can dest_forall tm orelse
                    (is_comb tm andalso is_const (rand tm) andalso
                     is_const (rator tm) andalso
                     same_const (rator tm) boolSyntax.universal)
                | NONE => false
          in
            if supported then
              case tactic_direct_in ctxt (SwappedBuiltin asm_pos) node pos
                (clasetReplay.SWAPPED_BUILTIN_TAC store asm_pos)
              of
                  NONE => NONE
                | SOME direct =>
                    SOME
                      (direct_with_action
                        (clasetReplay.swapped_builtin_action asm_pos)
                        direct)
            else NONE
          end
      in
        map_numbered_results attempt asl
      end)

fun internal_hyp_subst_results_in ctxt (node, pos) =
  let
    val rendered = clasetGoal.render node pos
    val initial_params = #params (clasetGoal.goal_at node pos)
  in
    case total
           (clasetReplay.COMPUTE_CLASET_HYP_SUBST_TAC_IN ctxt
              (clasetGoal.store node)
              (clasetGoal.occurs_elsewhere node pos))
           rendered of
        NONE => seq.empty
      | SOME ({eliminations, unknowns_reach}, computed) =>
          (case clasetNorm.aligned_result computed of
               result as ([(child_asl, child_w)], _) =>
                 let
                   val child =
                     {params = initial_params, asl = child_asl, w = child_w}
                 in
                   seq.result
                     (Direct
                       {kind = HypSubst, created = no_created,
                        result = result, children = SOME [child],
                        action =
                          if unknowns_reach then
                            clasetReplay.fixed_action_on rendered result
                          else
                            clasetReplay.claset_hyp_subst_action_at
                              eliminations,
                        closed = [NONE], written = I,
                        noted = nothing_noted, store = clasetGoal.store node})
                 end
             | _ => seq.empty)
  end

fun materialized_hyp_subst_results_in ctxt (node, pos) =
  let
    val {hyp_subst_tac, ...} = clasetLib.claset_config
    val repeated =
      Tactical.THEN
        (hyp_subst_tac, Tactical.REPEAT hyp_subst_tac)
  in
    case tactic_direct_in ctxt HypSubst node pos repeated of
        SOME result => seq.result result
      | NONE => seq.empty
  end

fun hyp_subst_results_in ctxt (input as (node, pos)) =
  if clasetGoal.has_unknowns node pos then
    internal_hyp_subst_results_in ctxt input
  else materialized_hyp_subst_results_in ctxt input

(* Blast decides which assumptions a substitution affects on the branch
   syntax, before beta/eta normalization.  Instantiate engine bindings
   structurally, but preserve those redexes so this transition agrees with
   blastSearch.equalTrackedSubstMeasured. *)
fun instantiate_without_reduction store tm =
  clasetMeta.instantiate store tm

type blast_hyp_subst_context =
  {store : clasetMeta.store,
   params : term list,
   goal : term list * term}

fun prepare_blast_hyp_subst node pos : blast_hyp_subst_context =
  let
    val store = clasetGoal.store node
    val {params, asl, w} = clasetGoal.goal_at node pos
    val instantiate = instantiate_without_reduction store
    val goal = (map instantiate asl, instantiate w)
  in
    {store = store, params = params, goal = goal}
  end

fun blast_hyp_subst_in ctxt
      ({store, params, goal, ...} : blast_hyp_subst_context) position =
    case total
      (fn () =>
        clasetReplay.COMPUTE_BLAST_HYP_SUBST_TAC_AT_IN ctxt position goal)
      () of
        NONE => NONE
      | SOME ({changed, side}, unaligned) =>
          let
            val result as (goals, _) = clasetNorm.aligned_result unaligned
            fun child (child_asl, child_w) =
              {params = params, asl = child_asl, w = child_w}
          in
            SOME
              (Direct
                {kind = HypSubst, created = no_created, result = result,
                 children = SOME (map child goals),
                 action =
                   clasetReplay.blast_hyp_subst_action_at
                     {position = position, changed = changed,
                      side = side},
                 closed = map (fn _ => NONE) goals, written = I,
                 noted = nothing_noted, store = store})
          end

fun blast_hyp_subst_results_in ctxt (node, pos) =
  list_seq
    (fn () =>
      let
        val prepared = prepare_blast_hyp_subst node pos
        val (assumptions, _) = #goal prepared
        (* The orientation check contracts only the equality's operands. *)
        fun scan _ [] found = List.rev found
          | scan position (assumption :: rest) found =
              if is_eq assumption then
                case blast_hyp_subst_in ctxt prepared position of
                    NONE => scan (position + 1) rest found
                  | SOME direct => scan (position + 1) rest (direct :: found)
              else scan (position + 1) rest found
      in
        scan 1 assumptions []
      end)

fun rendered_conclusion node pos = #2 (clasetGoal.render node pos)

fun disch_results_in ctxt (input as (node, pos)) =
  if is_imp_only (rendered_conclusion node pos) then
    builtin_steps_in NONE ctxt input
  else seq.empty

fun gen_results_in ctxt (input as (node, pos)) =
  case forall_bound (rendered_conclusion node pos) of
      SOME bound =>
        let
          val (fresh, store) = clasetGoal.fresh_eigen node bound
          val name = fst (dest_var fresh)
          val rendered = clasetGoal.render node pos
        in
      case total
             (fn () =>
                clasetReplay.GEN_NAMED_TAC name rendered
                  ctxt) () of
              NONE => seq.empty
            | SOME (result as (goals, validation)) =>
                let
                  val {params, ...} = clasetGoal.goal_at node pos
                  fun child (asl, w) =
                    {params = params @ [fresh], asl = asl, w = w}
                  val children = map child goals
                  val action = clasetReplay.gen_action name
                in
                  seq.result
                    (Direct
                      {kind = Gen, created = no_created, result = result,
                       children = SOME children,
                       action = action,
                       closed = map (fn _ => NONE) children,
                       written = I, noted = nothing_noted, store = store})
                end
        end
    | NONE => seq.empty

fun close_plain goal =
  let
    val node = clasetGoal.from_goal goal
  in
    case seq.cases (assume_or_contradiction (node, 1)) of
        NONE => NONE
      | SOME (result, _) => SOME result
  end

(* Only a duplicate disjunction split back to its ordered source is a
   repeat. In particular [X,A] -> [A \/ A,X] -> [A,X] is not one. *)
fun returned_source cs node pos =
  case clasetGoal.packing cs node pos of
      SOME {returned = SOME (source, rule, key, missed), ...} =>
        if aconv key (clasetGoal.open_goal_key node pos) then
          SOME (source, rule, missed)
        else NONE
    | _ => NONE

(* Observe the actual elimination on a fixed reading. The premise builder
   deletes major i and prepends n assumptions; shift the other outstanding
   occurrences accordingly. A different step ends the run. Neither a
   second pending copy nor a fresh conjunct establishes a cycle. *)
fun observe cs mode node pos =
  let
    val run = clasetGoal.packing cs node pos
    val {pending, once, inert, ...} =
      Option.getOpt (run, {pending = [], once = Termtab.empty,
                           inert = Termtab.empty, returned = NONE})
    val (asl, w) = clasetGoal.render node pos
    val params = #params (clasetGoal.goal_at node pos)
    val matching = mode = clasetUnify.Match
    val cut = returned_source cs node pos
    fun seen table source rule =
      List.exists (theorem_equal rule) (Termtab.lookup_list table source)
    fun repeated source rule =
      case cut of
          SOME (a, th, _) => aconv a source andalso theorem_equal th rule
        | NONE => false
    fun review rule (i, major) attempt =
      let
        fun shift n = List.mapPartial
          (fn (j, pack) => if i = j then NONE
                           else SOME (j + n - (if i < j then 1 else 0), pack))
          pending
        fun same ({params = ps, ...} : clasetGoal.cgoal) =
          length ps = length params
        fun inspect (direct, postponed) =
          let
            val goals = #1 (direct_result direct)
            fun unchanged () =
              null postponed andalso
              Portable.pointer_eq (direct_store direct, clasetGoal.store node)
              andalso List.all same (valOf (direct_children direct)) andalso
              List.all (fn (_, target) => aconv w target) goals
            fun packed key =
              let
                (* Another pack can use a pending premise and make it
                   productive again. Do not count through that step. *)
                val changed =
                  not (Termtab.is_empty once orelse seen once major rule)
                  orelse List.exists
                    (fn (_,(a,th,_,_)) =>
                       not (aconv a major andalso theorem_equal th rule))
                    pending
                val entry =
                  (major, rule, not changed andalso seen once major rule, key)
              in
                continuing cs 0
                  {pending = (1, entry) :: (if changed then [] else shift 1),
                   once = if changed then Termtab.empty else once,
                   inert = if changed then Termtab.empty else inert,
                   returned = NONE} direct
              end
            fun pack p =
              if is_conj p andalso
                 (aconv major (fst (dest_conj p)) orelse
                  aconv major (snd (dest_conj p))) then packed NONE
              else if is_disj p andalso aconv major (fst (dest_disj p))
                      andalso aconv major (snd (dest_disj p)) then
                packed (SOME (clasetGoal.open_goal_key node pos))
              else direct
            fun unpack (source, expansion, again, key) =
              let
                fun add table = Termtab.cons_list (source, expansion) table
                fun conjunction x y rest =
                  let val (a, b) = dest_conj major
                  in
                    aconv a y andalso aconv b x andalso
                    (aconv x y orelse boolSyntax.tmem
                       (if aconv x source then y else x) rest)
                  end
              in
                case (key, goals) of
                    (NONE, [(x :: y :: rest, _)]) =>
                      if is_conj major andalso conjunction x y rest andalso
                         length asl = 1 + length rest andalso unchanged ()
                      then continuing cs 0
                        {pending = shift 2, returned = NONE,
                         once = if again then once else add once,
                         inert = if again then add inert else inert} direct
                      else direct
                  | (SOME key, [(x :: xs, _), (y :: ys, _)]) =>
                      if aconv x source andalso aconv y source andalso
                         length asl = 1 + length xs andalso
                         length xs = length ys andalso unchanged () then
                        let val branch =
                              {pending = shift 1, once = once, inert = inert,
                               returned = SOME (source, expansion, key,
                                                ref NONE)}
                        in
                          continuing cs 1 branch
                            (continuing cs 0 branch direct)
                        end
                      else direct
                  | _ => direct
              end
            fun selected () =
              case Lib.assoc1 i pending of
                  SOME (_, entry) => unpack entry
                | NONE =>
                    case goals of
                        [(p :: rest, _)] =>
                          if length asl = 1 + length rest andalso unchanged ()
                          then pack p else direct
                      | _ => direct
          in (selected (), postponed) end
      in
        (* Only look for a closer on the returned major. Scanning every
           possible pack at every other position would make the check
           quadratic in the size of an otherwise settled context. *)
        if matching andalso isSome cut andalso i <> 1 orelse
           seen inert major rule orelse repeated major rule then NONE
        else if matching then Option.map inspect (attempt ())
        else attempt ()
      end
  in
    if (not matching andalso not (isSome run)) orelse
       not (null (clasetGoal.written_at node pos)) orelse
       clasetGoal.has_unknowns node pos then ordinary
    else review
  end

(* At a repeated source a nonclosing safe step would be cut. A rule
   whose sole premise is proved outright can still close the goal. Keep
   its child proof in the ordinary nested replay, as in close_one_child. *)
fun close_only_child (Direct (fields as {result, ...})) =
  case result of
      ([goal], validate) =>
        (case close_plain goal of
             SOME (proof as Direct {result = ([], prove), ...}) =>
               let
                 fun combined [] =
                       validate [clasetNorm.align_goal goal (prove [])]
                   | combined _ = raise Match
               in
                 SOME (Direct (upd_direct fields
                   (Fld #result ([], combined)) (Fld #children (SOME []))
                   (Fld #closed [SOME proof]) (Fld #noted nothing_noted) $$))
               end
           | _ => NONE)
    | _ => NONE

fun premise_results repeat note_skip mode cs (input as (node, pos)) =
  let
    val review =
      if repeat andalso not (clasetLib.has_opaque_wrappers cs)
      then observe cs mode node pos else ordinary
    val part = clasetLib.safep_part cs
    val derive = listUtil.no_checkpoint
    val returned = if repeat andalso mode = clasetUnify.Match
                   then returned_source cs node pos else NONE
  in
    case returned of
      NONE => reviewed_results review derive note_skip mode cs false
                part all_tags input
    | SOME (_,_,missed) =>
      (* Look up just a direct destruction of the returned major.
         Do not try to build the child of an arbitrary introduction:
         even one instantiation can expand its premise exponentially. *)
      seq.delay (fn () =>
        let
          val (asl,w) = clasetGoal.render node pos
          (* The prepared body is shared across sibling visits.
             Opening every binder again here can repeatedly traverse
             large premises even for unrelated conclusions. *)
          fun direct r body =
            let
              val (a,rest) = dest_imp_only body
              val (premise,t) = dest_imp_only rest
              val (b,u) = dest_imp_only premise
            in
              aconv r t andalso aconv r u andalso
              aconv a (hd asl) andalso aconv b w andalso
              not (free_in r a orelse free_in r b)
            end handle HOL_ERR _ => false
          fun closes ((_,(true,th)),SOME prepared) =
                HOLset.isEmpty (Thm.hypset th) andalso
                (case Portable.HOLSusp.force prepared of
                     {variables=[r],body,...} : clasetLib.prepared_form =>
                       direct r body
                   | _ => false)
            | closes _ = false
          (* Saturation starts at the first sibling again after each
             advance. Do not compare every candidate's conclusion on
             each visit. Share only lookup misses, never attempts. *)
          val store = clasetGoal.store node
          fun unchanged (old,goal) =
            clasetMeta.shares_bindings old store andalso
            boolSyntax.goal_eq (asl,w) goal
          fun candidate () =
            if Option.getOpt (Option.map unchanged (!missed),false) then []
            else case List.find closes
                        (rule_candidates derive mode part input) of
                     SOME entry => [entry]
                   | NONE => (missed := SOME (store,(asl,w)); [])
          val results = rule_applications_with postponed_first (K true)
            (fn i => i = 1) note_skip mode clasetUnify.NoImitation cs false
            all_tags candidate input
        in
          case seq.cases results of
              SOME (direct, _) =>
                (case close_only_child direct of
                     SOME proof => seq.cons proof seq.empty
                   | NONE => seq.empty)
            | NONE => seq.empty
        end)
  end

(* The steps of the search ([before_rules] and [last] empty) and those of a
   tactic that ends with them. *)
fun safe_cascade_with repeat {before_rules, last} ctxt cs input =
  let val note_skip = skip_note ctxt
  in
    first_nonempty
      ([assume_or_eq_mp,
        rule_results note_skip clasetUnify.Match cs false
          (clasetLib.safe0_part cs) all_tags,
        builtin_results_in ctxt cs,
        swapped_builtin_results_in ctxt,
        hyp_subst_results_in ctxt] @
       before_rules @
       [premise_results repeat note_skip clasetUnify.Match cs] @
       last)
      input
  end

fun safe_cascade_in repeat ctxt =
  safe_cascade_with repeat {before_rules = [], last = []} ctxt

(* The opened safe rules: those whose premises assumptions close, and the
   others.  A premise may have no proof, so the others come after a goal's
   remaining steps. *)
fun matching_opened_rules cs =
  let
    val opened = opened_results clasetUnify.Match cs (safe_parts cs)
    fun closed direct =
      List.all (isSome o close_plain) (#1 (direct_result direct))
  in
    {closed = seq.filter closed o opened,
     others = seq.filter (not o closed) o opened}
  end

fun final_safe_cascade_in repeat ctxt cs =
  let val {closed, others} = matching_opened_rules cs
  in
    safe_cascade_with repeat {before_rules = [closed], last = [others]}
      ctxt cs
  end

fun close_one_child direct =
  let
    val Direct
      (fields as
       {result = (goals, validation), children, closed, ...}) = direct

    fun close_side index =
      let
        val other = 1 - index
      in
        case close_plain (List.nth (goals, index)) of
            SOME
              (close_direct as
               Direct {result = ([], close_validation), ...}) =>
              let
                (* [close_plain] proves the goal as the engine spells it. *)
                fun closing_thm () =
                  clasetNorm.align_goal (List.nth (goals, index))
                    (close_validation [])
                fun combined [remaining_thm] =
                      validation
                        (if index = 0 then [closing_thm (), remaining_thm]
                         else [remaining_thm, closing_thm ()])
                  | combined _ =
                      raise mk_HOL_ERR "clasetStep" "close_one_child"
                        "close validation arity"
                val remaining = List.nth (goals, other)
                val child =
                  Option.map (fn values => [List.nth (values, other)])
                    children
                val closed' =
                  if index = 0 then
                    [SOME close_direct, List.nth (closed, other)]
                  else [List.nth (closed, other), SOME close_direct]
              in
                SOME
                  (Direct
                    (upd_direct fields
                      (Fld #result ([remaining], combined))
                      (Fld #children child)
                      (Fld #closed closed') $$))
              end
          | _ => NONE
      end
  in
    case goals of
        [_, _] =>
          (case close_side 0 of
               SOME result => SOME result
             | NONE => close_side 1)
      | _ => NONE
  end

fun clarify_cascade_in ctxt cs input =
  let
    val note_skip = skip_note ctxt
    (* The one- and two-child phases filter the same ordered candidates. *)
    val safep_candidates = Portable.HOLSusp.delay
      (fn () =>
        rule_candidates listUtil.no_checkpoint clasetUnify.Match
          (clasetLib.safep_part cs) input)
    fun safep_results subgoals goal =
      rule_applications note_skip clasetUnify.Match cs false
        (subgoals_are subgoals)
        (fn () => Portable.HOLSusp.force safep_candidates) goal
  in
    first_nonempty
      [assume_or_contradiction,
       rule_results note_skip clasetUnify.Match cs false
         (clasetLib.safe0_part cs) all_tags,
       builtin_results_in ctxt cs,
       swapped_builtin_results_in ctxt,
       hyp_subst_results_in ctxt,
       safep_results 1,
       seq.mapPartial close_one_child o safep_results 2]
      input
  end

fun append_results left right input =
  seq.append (left input) (seq.delay (fn () => right input))

fun append_many [] _ = seq.empty
  | append_many [operation] input = operation input
  | append_many (operation :: rest) input =
      seq.append (operation input)
        (seq.delay (fn () => append_many rest input))

fun unifying_assumption_results (node, pos) =
  seq.delay
    (fn () =>
      let
        val prepared = prepare_unifying_assumption node pos
        val {asl, w, ...} = prepared
      in
        if null asl then seq.empty
        else
          let
            val possible = compatible_heads (clasetUnify.closing_heads w)
            fun candidate (entry as (_, asm)) =
              if List.exists possible (clasetUnify.closing_heads asm) andalso
                 not (is_eq w andalso is_eq asm andalso
                      incompatible_types
                        (type_of (rator w), type_of (rator asm)))
              then unifying_assumption_candidate prepared entry
              else NONE
          in map_closing_assumptions w candidate asl end
      end)

type unifying_contradiction_context =
  {asl : term list,
   w : term,
   params : term list,
   store : clasetMeta.store}

fun prepare_unifying_contradiction node pos :
      unifying_contradiction_context =
  let
    val (asl, w) = clasetGoal.render node pos
    val params = #params (clasetGoal.goal_at node pos)
  in
    {asl = asl, w = w, params = params, store = clasetGoal.store node}
  end

(* The node a contradiction emits once unification has settled the
   negative and positive assumptions. *)
fun contradiction_direct {w, major, positive, candidate, created}
      (negative_pos, positive_pos) store =
  let
    fun validation [] =
          let
            val negative = normalize_term store major
            val normalized_major = clasetReplay.read_as_negation negative
            val normalized_positive = normalize_term store positive
            val negative_thm = assumption_thm negative normalized_major
            val positive_thm =
              assumption_thm (normalize_term store candidate)
                normalized_positive
            val false_thm = MP (NOT_ELIM negative_thm) positive_thm
          in
            Drule.CONTR (normalize_term store w) false_thm
          end
      | validation _ =
          raise mk_HOL_ERR "clasetStep" "unifying_contradiction_results"
            "contradiction validation has children"
  in
    Direct
      {kind = Contradiction (negative_pos, positive_pos),
       created = created, result = ([], validation),
       children = SOME [],
       action =
         clasetReplay.contradiction_action (negative_pos, positive_pos),
       closed = [], written = I, noted = nothing_noted, store = store}
  end

(* Allocate the shared formula/result metavariables and settle the negative
   assumption once, before a positive assumption is chosen. *)
fun prepare_contradiction_major
      {w, params, store = initial_store} major =
  if not (compatible_heads (clasetUnify.closing_heads major) negation) then
    NONE
  else let
    val (positive, store1) =
      clasetMeta.new_meta {allow = params, ty = Type.bool} initial_store
    val (result, fresh_store) =
      clasetMeta.new_meta {allow = params, ty = Type.bool} store1
    val created = {terms = [positive, result], types = []}
    val config =
      {mode = clasetUnify.Unify, rule_metas = created,
       imitate = clasetUnify.NoImitation}
  in
    case clasetUnify.unify fresh_store config (result, w) of
        NONE => NONE
      | SOME result_store =>
          Option.map
            (fn store =>
              {positive = positive, created = created, store = store})
            (clasetUnify.unify result_store config
              (mk_neg positive, major))
  end

fun unifying_contradiction_results (node, pos) =
  seq.delay
    (fn () =>
      let
        val prepared = prepare_unifying_contradiction node pos
        val {asl, w, params, store = initial_store} = prepared

        (* A negated equation can only meet an equation at a compatible
           type, or a head with another reading. A rigid clash is visible
           before either formula is freshened. *)
        fun impossible major =
          is_neg major andalso
          let val inner = rand major in
            is_eq inner andalso
            List.all (fn tm => incompatible_formula (K false) (inner, tm)) asl
          end
        fun major_alternatives (major_pos, major) =
          if impossible major then NONE
          else case prepare_contradiction_major
            {w = w, params = params, store = initial_store} major of
                NONE => NONE
              | SOME {positive, created, store = major_store} =>
                  let
                    val normalized_positive =
                      normalize_term major_store positive
                    (* An exact match takes precedence over all unifying
                       matches, including those at earlier positions. *)
                    fun exact (candidate_pos, candidate) =
                      candidate_pos <> major_pos andalso
                      aconv normalized_positive
                        (normalize_term major_store candidate)
                    (* AC simplification can put an unknown first and a
                       numeral last. In [~P (?i + a), P (a + 7)] the
                       contradiction then waits for a sibling to find
                       the seven. Try the other spelling only after the
                       ordinary match fails, and only for this closing:
                       making it a general unification step would cut off
                       the unsafe rules that can supply other values. *)
                    fun unify pair =
                      clasetUnify.unify major_store unify_config pair
                    fun match candidate =
                      case unify (positive, candidate) of
                          result as SOME _ => result
                        | NONE =>
                            if not (clasetGoal.has_unknowns node pos) then NONE
                            else if clasetNorm.has_unknown_summand
                                      normalized_positive then
                              Option.mapPartial
                                (fn other => unify (positive, other))
                                (clasetNorm.exchange_offsets candidate)
                            else if clasetNorm.has_unknown_summand candidate
                            then
                              Option.mapPartial
                                (fn other => unify (other, candidate))
                                (clasetNorm.exchange_offsets
                                   normalized_positive)
                            else NONE
                    val stores =
                      case List.find exact
                             (List.rev (Lib.enumerate 1 asl)) of
                          SOME (positive_pos, candidate) =>
                            seq.result (positive_pos, candidate, major_store)
                        | NONE =>
                            map_closing_assumptions normalized_positive
                              (fn (positive_pos, candidate) =>
                                if positive_pos = major_pos then NONE
                                else
                                  Option.map
                                    (fn store =>
                                      (positive_pos, candidate, store))
                                    (match candidate))
                              asl

                    fun make (positive_pos, candidate, store) =
                      contradiction_direct
                        {w = w, major = major, positive = positive,
                         candidate = candidate, created = created}
                        (major_pos, positive_pos) store
                  in
                    SOME (seq.map make stores)
                  end
      in
        seq.flatten
          (map_numbered_results_oldest_first major_alternatives asl)
      end)

(* Several assumptions may close a goal by binding an unknown that other
   open goals carry.  An instance that leaves every one of those goals
   ground and closed on sight -- by an assumption, by reflexivity or by a
   contradiction among its assumptions -- is offered first: what remains
   after it is what every other instance leaves too, so taking it first
   loses no proof.  The others keep the order offered, oldest assumption
   first, except that an instance another one stands in for comes after
   them.  A goal with one closing instance, or with no unknown another
   goal carries, keeps the order offered.  The other goals are looked at
   last, as a state can have very many of them.

   Instance [t] stands in for instance [v] when the two bind the unknowns
   alike but for [t] in place of the variable [v], [v] is named by no
   conclusion of the goals left open, every assumption there that names
   [v] holds of [t] too, as an assumption of the same goal, and every
   unknown left may take [t]'s eigenvariables.  Putting [t] for [v] then
   turns the goals [v] leaves into ones [t] leaves, with no more
   assumptions, so a proof after [v] is one after [t] as far as these
   goals show.  An unknown made later is not shown, so [v] is put after
   [t] and not dropped. *)
fun goal_driven results (node, pos) =
  seq.delay
    (fn () =>
      let
        val (asl, w) = clasetGoal.render node pos
        val unknowns = clasetGoal.marked_terms (w :: asl)
        fun carrying () =
          let
            val mentions = clasetMeta.mentions_any unknowns
            fun carries (asl', w') = List.exists mentions (w' :: asl')
          in
            List.filter carries
              (List.mapPartial
                 (fn other =>
                   if other = pos then NONE
                   else SOME (clasetGoal.render node other))
                 (List.tabulate (clasetGoal.goal_count node, fn i => i + 1)))
          end
        val offered = results (node, pos)
        fun all sequence =
          case seq.cases sequence of
              NONE => []
            | SOME (direct, rest) => direct :: all rest
        fun settles others direct =
          let
            val store = direct_store direct
            fun closed (asl', w') =
              let
                val asl'' = map (normalize_term store) asl'
                val w'' = normalize_term store w'
                val terms = w'' :: asl''
                fun assumed term = List.exists (aconv term) asl''
              in
                List.null (clasetGoal.marked_terms terms) andalso
                List.null (clasetGoal.marked_types terms) andalso
                (aconv w'' T orelse
                 (is_eq w'' andalso aconv (lhs w'') (rhs w'')) orelse
                 assumed w'' orelse assumed F orelse
                 List.exists
                   (fn asm => is_neg asm andalso assumed (dest_neg asm))
                   asl'')
              end
          in
            List.all closed others
          end
        (* The goals left open and their unknowns but the goal's, wanted
           only once two instances differ in a variable. *)
        val left =
          Portable.HOLSusp.delay
            (fn () =>
              let
                val store = clasetGoal.store node
                val goals =
                  List.mapPartial
                    (fn other =>
                      if other = pos then NONE
                      else SOME (clasetGoal.render node other))
                    (List.tabulate
                       (clasetGoal.goal_count node, fn i => i + 1))
                val waiting =
                  List.filter
                    (fn meta =>
                      not (List.exists (clasetMeta.same_meta meta)
                             unknowns))
                    (clasetGoal.marked_terms
                       (List.concat
                          (map (fn (asl', w') => w' :: asl') goals)))
              in
                (store, goals, waiting)
              end)
        fun stands_for (v, t) =
          let val (store, goals, waiting) = Portable.HOLSusp.force left
          in
            List.all
              (fn (asl', w') =>
                not (free_in v w') andalso
                List.all
                  (fn asm =>
                    not (free_in v asm) orelse
                    List.exists (aconv (subst [v |-> t] asm)) asl')
                  asl')
              goals andalso
            List.all (fn meta => clasetMeta.admits store meta t) waiting
          end
        fun replaced (instances, instances') =
          let
            val (same, differing) =
              List.partition (fn (a, b) => aconv a b)
                (ListPair.zip (instances, instances'))
          in
            case differing of
                [] => false
              | (v, t) :: rest =>
                  is_var v andalso not (clasetMeta.is_meta v) andalso
                  type_of v = type_of t andalso not (free_in v t) andalso
                  List.all (fn (v', t') => aconv v' v andalso aconv t' t)
                    rest andalso
                  not (List.exists (fn (a, _) => free_in v a) same) andalso
                  stands_for (v, t)
          end
        fun stood_in_for candidates =
          let
            val numbered =
              Lib.mapi
                (fn index => fn direct =>
                  (index,
                   map (normalize_term (direct_store direct)) unknowns))
                candidates
            fun replaceable (index, instances) =
              List.exists
                (fn (index', instances') =>
                  index <> index' andalso replaced (instances, instances'))
                numbered
          in
            map replaceable numbered
          end
      in
        if List.null unknowns orelse clasetGoal.goal_count node = 1 then
          offered
        else
          case seq.cases offered of
              NONE => seq.empty
            | SOME (one, more) =>
                (case seq.cases more of
                     NONE => seq.result one
                   | SOME (two, more) =>
                       (case carrying () of
                            [] => seq.cons one (seq.cons two more)
                          | others =>
                              let
                                val (first, rest) =
                                  List.partition (settles others)
                                    (one :: two :: all more)
                                val (later, kept) =
                                  List.partition #1
                                    (ListPair.zip (stood_in_for rest, rest))
                              in
                                seq.fromList
                                  (first @ map #2 kept @ map #2 later)
                              end))
      end)

(* Only safe0 carries the lazy constructor pairs, so only its lookup
   takes [derive].  [closings] is applied to what the closings by an
   assumption or a contradiction offer, and [rules] to what the safe
   rules' steps offer. *)
fun inst0_cascade_marking {closings, rules} derive cs input =
  append_many
    [closings o goal_driven unifying_assumption_results,
     closings o goal_driven unifying_contradiction_results,
     rules o
     rule_results_with derive no_note clasetUnify.Unify cs false
       (clasetLib.safe0_part cs) all_tags]
    input

val unmarked = {closings = Lib.I, rules = Lib.I}

fun inst0_cascade derive = inst0_cascade_marking unmarked derive

fun instp_cascade cs =
  premise_results true no_note clasetUnify.Unify cs

fun inst_cascade_marking (marking as {rules, ...}) derive cs input =
  append_results (inst0_cascade_marking marking derive cs)
    (rules o instp_cascade cs) input

fun inst_cascade derive = inst_cascade_marking unmarked derive

fun unsafe_candidates cs =
  rule_candidates listUtil.no_checkpoint clasetUnify.Unify
    (clasetLib.unsafe_part cs)

(* Whether the step applies with any conclusion and says nothing of it. *)
fun meets_any_conclusion direct =
  case direct_kind direct of
      RuleApplication {theorem, elim, ...} =>
        let
          val {variables, body, ...} =
            Portable.HOLSusp.force (prepare_rule elim theorem)
          val (premises, conclusion) = strip_imp_only body
          fun mentioned premise =
            let
              val (antecedents, stated) =
                strip_imp_only (#2 (strip_forall premise))
            in
              List.exists (free_in conclusion)
                (if aconv stated conclusion then antecedents else [premise])
            end
        in
          List.exists (aconv conclusion) variables andalso
          not (List.exists mentioned premises)
        end
    | _ => true

(* The steps of a goal, and after them its opened rules.  Where the search
   allows it ([clasetGoal.may_leave_out]), the steps that leave the
   conclusion to any other step are marked, so that the goals below them are
   offered only the opened rules the steps cannot follow
   ([opened_results_admitting]).  The first of them is not: a proof that
   needs such a rule often needs none of the other steps, and a depth-first
   search would come back here only after all of these.  It is asked only
   where there is a rule to leave out. *)
fun offered_beside cs (input as (node, pos))
      (steps : direct seq.seq) opened =
  let
    val {handed_over, params} = clasetGoal.untouched_names node pos
    val offered =
      not (null handed_over andalso null params) andalso
      List.exists (not o null o opened_candidates_at input) (rule_parts cs)
    val (_, w) = clasetGoal.render node pos
    fun keeps direct =
      List.exists (fn (_, w') => aconv w w') (#1 (direct_result direct))
      andalso meets_any_conclusion direct
    fun mark step =
      if keeps step then also_noted clasetGoal.opened_offered step else step
    fun after_first steps =
      seq.delay
        (fn () =>
          case seq.cases steps of
              NONE => seq.empty
            | SOME (step, rest) =>
                seq.cons step
                  (if keeps step then seq.map mark rest
                   else after_first rest))
  in
    seq.append
      (if offered andalso clasetGoal.may_leave_out node
       then after_first steps else steps)
      opened
  end

(* [beside] is applied to the steps other than the opened rules. *)
fun unsafe_applications beside cs tagged (input as (node, pos)) =
  beside
    (append_results
       (reviewed_applications (observe cs clasetUnify.Unify node pos)
          postponed_first (K true) (K true) no_note clasetUnify.Unify
          clasetUnify.NoImitation cs false all_tags tagged)
       (held_back_results cs (clasetLib.unsafe_part cs)) input)
    (opened_results clasetUnify.Unify cs (rule_parts cs) input)

(* A depth-bounded search applies the opened safe rules that match the goal
   and leave no unknown before these steps ([depth_step_in_with]).  Here are
   the others: one that settles an unknown of the goal, or whose premises
   keep an unknown of its own, as [RA z ==> !w. RD w] does. *)
fun depth_cascade part cs (input as (node, pos)) =
  let
    fun left_over {store, created, residual} =
      clasetGoal.has_unknowns node pos orelse
      unresolved_in_premises store created residual
  in
    append_results
      (if isSome (returned_source cs node pos)
       then premise_results false no_note clasetUnify.Unify cs
       else instp_cascade cs)
      (append_results
         (reviewed_results (observe cs clasetUnify.Unify node pos)
            listUtil.no_checkpoint no_note clasetUnify.Unify cs false part
            all_tags)
         (append_results
            (opened_results_admitting left_over clasetUnify.Unify cs
               (safe_parts cs))
            (opened_results clasetUnify.Unify cs [part])))
      input
  end

fun selected_direct goals validation available =
  case List.find
    (fn (identity, _) => Portable.pointer_eq (identity, validation))
    available
  of
      NONE => NONE
    | SOME (_, direct) =>
        if boolSyntax.goals_eq (#1 (direct_result direct)) goals then
          SOME direct
        else NONE

fun make_record target validation direct =
  let
    fun nested _ [] = []
      | nested index (child :: rest) =
          Option.map
            (fn selected =>
              make_record (target + index - 1)
                (#2 (direct_result selected)) selected)
            child :: nested (index + 1) rest
  in
    clasetReplay.make_record
      {kind = direct_kind direct,
       target = target,
       created = direct_created direct,
       validation = validation,
       action = direct_action direct,
       children = nested 1 (direct_closed direct)}
  end

fun direct_step results (node, pos) =
  seq.map
    (fn direct =>
      let
        val (_, validation) = direct_result direct
        val stored = clasetGoal.extend_store (direct_store direct) node
        val children =
          case direct_children direct of
              SOME values => values
            | NONE =>
                raise mk_HOL_ERR "clasetStep" "direct_step"
                  "an exact engine transition has no internal children"
        val next =
          clasetGoal.replace_goal stored
            {pos = pos, children = children,
             store = direct_store direct}
        val record = make_record pos validation direct
        val written =
          clasetGoal.update_written (direct_written direct)
            {pos = pos, count = length children} next
      in
        (record, clasetGoal.record_step record written)
      end)
    (results (node, pos))

(* A separate short proof: introduce up to two existential witnesses,
   use one registered rule at a spelling the ordinary net misses, then
   close by assumption. In particular a Dup elimination cannot feed its
   restored major back into this search. Share neither nodes nor counters
   with the ordinary bounds. *)
fun reader_turn ctxt cs goal =
  let
    (* One allowance for the entire turn, including misses inside a
       single pull. Charge before checking a major, trying a rule or
       closing by assumption, not just for successful children. *)
    exception Spent
    val fuel = ref 4096
    fun spend n =
      if !fuel < n then raise Spent else fuel := !fuel - n
    fun tick () = spend 1
    (* Bound inputs before constructing a new node or matching a key.
       Do not try to expand a projected function or apply a lambda. *)
    fun inspect_type ty =
      (tick ();
       if Type.is_vartype ty then ()
       else List.app inspect_type (#Args (Type.dest_thy_typeid ty)))
    datatype shape = Plain | Function | Reader of int | Binder | Lambda
    fun atom _ t =
      (tick (); inspect_type (type_of t);
       if same_const t pairSyntax.uncurry_tm then Reader 2
       else if clasetNet.reads_pairs t then Reader 1
       else if same_const t boolSyntax.universal orelse
               same_const t boolSyntax.existential then Binder
       else Plain)
    fun combine _ f x =
      (tick ();
       case f of
           Lambda => raise Spent
         | Binder => Plain
         | Function => raise Spent
         | Reader 1 => Function
         | Reader n => (case x of Plain => Reader (n-1)
                                | _ => raise Spent)
         | Plain => (case x of Lambda => raise Spent | _ => Plain))
    fun abstract _ _ body =
      (tick (); case body of Lambda => raise Spent | _ => Lambda)
    (* First-order substitutions can also multiply. For example,
       successive equations xi = f(xj,xj) can double an earlier
       binding at every argument. Price that risk before unification:
       double for each bound or repeated variable across the
       question and the whole reader, including its premise. *)
    fun inspect variables tm =
      let
        fun visit d t =
          (if is_var t then variables 1 else (); atom d t)
        fun bound _ _ = (variables 1; tick (); Plain)
        (* raw_fold also visits the binder itself as an atom. *)
        fun binder d v b = (variables ~1; abstract d v b)
      in
        ignore (Term.raw_fold {atom = visit, bv = bound,
                  comb = combine, abs = binder} 0 tm)
      end
    val question = ref 1
    fun double n () = (spend (!n); n := 2 * !n)
    val check = inspect (fn _ => ())
    fun priced pressure tm =
      let
        val count = ref 0
        val _ = inspect (fn n => count := !count + n) tm
        val distinct = length (Term.free_vars tm)
      in Lib.funpow (!count - distinct) (double pressure) () end
    fun simple ty =
      Type.is_vartype ty orelse
      (not (can Type.dom_rng ty) andalso
       List.all simple (#Args (Type.dest_thy_typeid ty)))
    fun same head tm = (tick (); same_const head (fst (strip_comb tm)))
    fun relevant (asl, w)
          (({pat, ...}, (_, ((_, (elim, _)), _))) : clasetLib.reader_entry) =
      let val matches = same (fst (strip_comb pat)) in
        if elim then List.exists matches asl
        else matches w orelse
             (is_exists w andalso
              let val body = snd (dest_exists w) in
                matches body orelse
                (is_exists body andalso matches (snd (dest_exists body)))
              end)
      end
    fun apply read node (original, entry as ((_, (_, th)), _)) major =
      let
        val _ = spend 64
        val _ = read (concl th)
        val _ = HOLset.app check (Thm.hypset th)
        val _ = clasetGoal.note_attempt node
        val attempt = try_rule_admitting (K true) no_note clasetUnify.Unify
          clasetUnify.NoImitation (fn () => (original, Duplicate, [])) node 1
          (fst entry) (prepared_entry entry)
      in
        SOME (fst (attempt major)) handle Match => NONE
      end
    fun introduce NONE _ = seq.empty
      | introduce (SOME entry) (node, _) =
          let val w = snd (clasetGoal.render node 1) in
            if not (is_exists w andalso simple (type_of (fst (dest_exists w))))
            then seq.empty
            else case apply check node entry NONE of
                     NONE => seq.empty
                   | SOME direct => seq.result direct
          end
    (* An ordinary hit offers all majors. A held-only hit offers just
       those with a held spelling. Test the original key, once per rule,
       not a Cartesian product of hits on the several spellings. *)
    fun read readers (node, _) =
      let
        val (asl, w) = clasetGoal.render node 1
        val forms = clasetGoal.lookup_spellings node 1
        val held = clasetGoal.held_back_spellings node 1
        fun results (key as {pat, patvars},
                     entry as (_, ((_, (elim, _)), _))) =
          let
            val _ = check pat
            fun check v =
              (inspect_type (type_of v);
               if simple (type_of v) then () else raise Spent)
            val _ = HOLset.app check patvars
            (* Reader type variables could form a similar doubling
               chain during unification, even with no term variables. *)
            fun inspect_reader t =
              (priced (ref (!question)) t;
               if null (type_vars_in_term t) then () else raise Spent)
            fun attempt arg = apply inspect_reader node entry arg
            val matches = same (fst (strip_comb pat))
            val net = clasetNet.insert (key, ()) clasetNet.empty
            fun hit q = not (null (clasetNet.unifyMeasured tick
                                      clasetMeta.is_meta q net))
            fun known ({conclusion, assumptions} : clasetGoal.spellings) =
              if elim then
                List.exists (fn qs => (tick (); List.exists hit qs))
                  assumptions
              else List.exists hit conclusion
            val deferred = Option.map
              (Vector.fromList o #assumptions)
              (Option.mapPartial (Option.filter known) held)
            fun major (arg as (i, tm)) =
              if matches tm andalso
                 (case deferred of
                      NONE => true
                    | SOME extra => null (Vector.sub (extra, i - 1)))
              then attempt (SOME arg) else NONE
          in
            if known forms then seq.empty
            else if elim then map_numbered_results major asl
            else if isSome deferred orelse not (matches w) then seq.empty
            else case attempt NONE of
                     SOME direct => seq.result direct
                   | NONE => seq.empty
          end
      in seq.bind (seq.fromList readers) results end
    fun assume (node, _) =
      let
        val prepared = prepare_unifying_assumption node 1
        fun check arg =
          (spend 32; unifying_assumption_candidate prepared arg)
      in map_numbered_results check (#asl prepared) end
    fun step results node = seq.map snd (direct_step results (node, 1))
    fun finish node =
      if clasetGoal.goal_count node = 0 then seq.result node
      else step assume node
    fun search witness readers initial =
      let
        fun here node = seq.bind (step (read readers) node) finish
        val intro = step (introduce witness)
        fun deeper node = seq.delay (fn () => seq.bind (intro node) here)
      in
        seq.append (here initial)
          (seq.delay (fn () => seq.bind (intro initial)
             (fn next => seq.append (here next) (deeper next))))
      end
    fun run () =
      case clasetLib.pair_readers cs of
          (_, []) => seq.empty
        | (witness, rules) =>
            let
              val _ = priced question (#2 goal)
              val _ = List.app check (#1 goal)
              val root =
                clasetGoal.for_search (clasetGoal.from_goal_in ctxt goal)
              val relevant = relevant (clasetGoal.render root 1)
              val readers = List.filter relevant rules
            in
              if null readers then seq.empty
              else case seq.cases (search witness readers root) of
                       NONE => seq.empty
                     | SOME (solution, _) => seq.result solution
            end
  in
    seq.delay (fn () => run () handle Spent => seq.empty)
  end

val blast_assumption_step = direct_step unifying_assumption_results
val blast_contradiction_step =
  direct_step unifying_contradiction_results
fun rule_step level {theorem, elim, mode} (meter : searchBudget.charger) =
  direct_step
    (supplied_rule_results_with (#candidate meter) (level_note level)
      mode
      clasetLib.empty_cs {theorem = theorem, elim = elim})
fun forward_rule_step {theorem, immediate, mode} =
  let
    (* Canonicalizing here serves both the range check and every later
       application, so the rule is put in canonical form exactly once. *)
    val form = clasetRules.canonical_form_of clasetRules.Forward theorem
    val prepared =
      Portable.HOLSusp.delay (fn () => clasetLib.prepare_form (#thm form))
    val premise_count = length (#prems form)
    val count = Option.getOpt (immediate, premise_count)
    val _ =
      if count > 0 andalso count <= premise_count then ()
      else
        raise mk_HOL_ERR "clasetStep" "forward_rule_step"
          "the immediate-premise count is out of range"
  in
    fn (meter : searchBudget.charger) =>
      direct_step
        (forward_rule_results (#candidate meter) mode
          {source = theorem, prepared = prepared} count)
  end
fun blast_disch_step_in ctxt = direct_step (disch_results_in ctxt)
fun blast_gen_step_in ctxt = direct_step (gen_results_in ctxt)
fun blast_hyp_subst_step_in ctxt =
  direct_step (blast_hyp_subst_results_in ctxt)

fun wrapper_direct rendered (result as (goals, _)) store =
  Direct
    {kind = Wrapper, created = no_created, result = result, children = NONE,
     action = clasetReplay.fixed_action_on rendered result,
     closed = map (fn _ => NONE) goals, written = I, noted = nothing_noted,
     store = store}

(* [written_too]: a wrapper that rewrites by an equation about
   [UNCURRY f z] finds nothing to rewrite at a goal whose pairs are reduced.
   So where the goal keeps atoms as they stood, the wrappers run on it as it
   stood too, after all else, for what they do not give at the goal itself. *)
fun wrapped_step_in {written_too} ctxt apply_wrappers cascade cs
      (node, pos) =
  seq.delay
    (fn () =>
      let
        val rendered = clasetGoal.render node pos
        val available = ref ([] : (validation * direct) list)

        (* A wrapper may reorder equal rendered results.  Give each direct
           result an opaque closure identity so its engine store and replay
           action follow the result selected by the wrapper. *)
        fun remember direct =
          let
            val (goals, validation) = direct_result direct
            fun identity theorems = validation theorems
          in
            available := (identity, direct) :: !available;
            (goals, identity)
          end

        fun base goal _ =
          if boolSyntax.goal_eq goal rendered then
            seq.map remember (cascade cs (node, pos))
          else
            let
              val temporary = clasetGoal.from_changed_goal ctxt node pos goal
            in
              seq.map direct_result (cascade cs (temporary, 1))
            end

        fun as_written given =
          let
            val written = clasetGoal.goal_as_written node pos
            fun other goal goal_ctxt =
              if boolSyntax.goal_eq goal written then seq.empty
              else base goal goal_ctxt
            fun known goals =
              List.exists (fn found => boolSyntax.goals_eq goals found)
                ([rendered] :: given)
          in
            if boolSyntax.goal_eq written rendered then seq.empty
            else
              seq.map
                (fn (goals, validation) =>
                   (goals, clasetNorm.align_goal rendered o validation))
                (seq.filter (not o known o #1)
                   (apply_wrappers cs other written ctxt))
          end

        (* The results, then those [more] gives, told the goals of these. *)
        fun followed_by more given results =
          seq.delay
            (fn () =>
              case seq.cases results of
                  NONE => more given
                | SOME (result as (goals, _), rest) =>
                    seq.cons result (followed_by more (goals :: given) rest))

        val wrapped =
          let val results = apply_wrappers cs base rendered ctxt
          in
            if written_too andalso
               not (null (clasetGoal.written_at node pos))
            then followed_by as_written [] results
            else results
          end

        fun replaced direct children =
          let
            val store = direct_store direct
            val (parent, finish) = direct_noted direct node pos
          in
            finish
              (clasetGoal.update_written (direct_written direct)
                {pos = pos, count = length children}
                (clasetGoal.replace_goal
                   (clasetGoal.extend_store store parent)
                   {pos = pos, children = children, store = store}))
          end

        (* The node with the result in place, and the step that gives it.
           Of the exact steps only those without children of their own are
           lifted, and they introduce no variable. *)
        fun placed (result as (goals, validation)) =
          case selected_direct goals validation (!available) of
              SOME direct =>
                Option.map (fn next => (next, direct))
                  (case direct_children direct of
                       SOME children => SOME (replaced direct children)
                     | NONE =>
                         Option.map #1
                           (clasetGoal.unrender ctxt
                             (#1 (direct_noted direct node pos)) pos
                             (direct_result direct)))
            | NONE =>
                Option.map
                  (fn (next, result) =>
                     (next,
                      wrapper_direct rendered result (clasetGoal.store node)))
                  (clasetGoal.unrender ctxt node pos
                     (clasetNorm.aligned_result result))

        fun lift sequence =
          seq.delay
            (fn () =>
              case seq.cases sequence of
                  NONE => seq.empty
                | SOME (result, rest) =>
                    case placed result of
                        NONE => lift rest
                      | SOME (next, direct) =>
                          let
                            val record =
                              make_record pos (#2 (direct_result direct))
                                direct
                            val recorded =
                              if clasetGoal.replay_length next >
                                 clasetGoal.replay_length node
                              then next
                              else clasetGoal.record_step record next
                          in
                            seq.cons (record, recorded) (lift rest)
                          end)
      in
        lift wrapped
      end)

fun wrapped_step apply_wrappers cascade cs input =
  wrapped_step_in {written_too = false} (Context.snapshot ()) apply_wrappers
    cascade cs input

(* The safe steps are tried at every goal of each state.  What the cascade
   finds at a goal is settled by how the goal reads, so where it has no step
   it is not run again until the goal reads otherwise
   ([clasetGoal.is_safe_done]).  Only the substitution of an equation in a
   goal with unknowns depends on more, the other goals and what the unknowns
   may still be, and it is tried each time.  So are the wrappers: one of them
   may have failed for want of a budget.
     The search's cascade and the final one share what they remember at a
   goal, though the final one has more steps: a tactic takes its steps from
   one of the two, at goals it has made itself. *)
fun once_where_none cascade ctxt cs (input as (node, pos)) =
  seq.delay
    (fn () =>
      if clasetGoal.is_safe_done cs node pos then
        if clasetGoal.has_unknowns node pos then
          internal_hyp_subst_results_in ctxt input
        else seq.empty
      else
        case seq.cases (cascade ctxt cs input) of
            SOME (first, rest) => seq.cons first rest
          | NONE =>
              (if isSome (clasetGoal.packing cs node pos) then ()
               else clasetGoal.set_safe_done cs node pos;
               seq.empty))

fun safe_step cascade repeat ctxt cs (input as (node, pos)) =
  let
    val returned = repeat andalso isSome (returned_source cs node pos)
    (* The ordinary step succeeded. Do not offer its cut to a fallback
       as a fresh failure or spend its shared budget on a discarded step. *)
    val wrap = if returned then (fn _ => Lib.I)
               else clasetLib.app_safe_wrappers
    val results =
      wrapped_step_in {written_too = false} ctxt wrap
        (once_where_none (cascade repeat) ctxt) cs input
  in
    (* A fresh saturation does not have the previous one's trail. Do not
       restart its duplicate OR loop or commit a later safe alternative. *)
    if returned then
      seq.delay (fn () =>
        case seq.cases results of
            SOME (result as (_, next), rest) =>
              if clasetGoal.child_count node next = 0 then seq.cons result rest
              else seq.empty
          | NONE => seq.empty)
    else results
  end

val safe_step_in = safe_step safe_cascade_in false
val final_safe_step_in = safe_step final_safe_cascade_in false
val repeated_safe_step_in = safe_step safe_cascade_in true

fun clarify_step_in ctxt cs =
  wrapped_step_in {written_too = false} ctxt clasetLib.app_safe_wrappers
    (clarify_cascade_in ctxt) cs

(* Unsafe steps carry no wrappers: the claset's safe wrappers apply only
   to safe and clarify cascades. *)
fun no_wrappers _ tactic = tactic

fun inst0_step_with derive cs =
  wrapped_step no_wrappers (inst0_cascade derive) cs

fun inst_step_in ctxt cs =
  wrapped_step_in {written_too = false} ctxt no_wrappers
    (fn cs => append_results (inst0_cascade listUtil.no_checkpoint cs)
                (premise_results false no_note clasetUnify.Unify cs)) cs

fun first_result sequence =
  case seq.cases sequence of
      NONE => NONE
    | SOME (result, _) => SOME result

(* The time and the store that a safe step takes grow with its goal, so
   steps that make the goal larger each time cost far more than their
   number tells.  A step at a goal that has grown to [n] times the size it
   had before the first step is charged [n - 1] normalizations more.  A
   goal smaller than [growth_unit] counts as one of that size: what a step
   costs is the size of its goal, and a goal of one constant that a rule
   opens into a hundred is still a small one.  Measured on rules that make
   the goal larger at each step, the 100000 normalizations of FORCE_TAC's
   budget last four seconds with this unit, and twelve with one of 300. *)
val growth_unit = 100

fun charge_growth NONE _ = (fn _ => ())
  | charge_growth (SOME charge) get_first =
      let
        val first_size =
          Portable.HOLSusp.delay
            (fn () =>
              Int.max (growth_unit, clasetGoal.goal_size (get_first ())))
      in
        fn get_now =>
          Lib.funpow
            (clasetGoal.goal_size (get_now ()) div
             Portable.HOLSusp.force first_size - 1)
            (fn () => charge searchBudget.Normalization) ()
      end

fun charge_if NONE _ = ()
  | charge_if (SOME charge) kind = charge kind

(* Safe steps spend no depth.  Remember their source goals along each
   branch, not whole nodes: a rule can leave other premises beside the
   repeated one.  A split extends the path, so a sibling that moves into
   the same position does not inherit the steps taken in its neighbour. *)
fun extend_branch ancestors node pos =
  let
    val key = clasetGoal.open_goal_key node pos
    val path = List.nth (clasetGoal.goal_paths node, pos - 1)
    fun prefix [] _ = true
      | prefix (x :: xs) (y :: ys) = x = y andalso prefix xs ys
      | prefix _ [] = false
  in
    if List.exists (fn old => prefix old path)
         (Termtab.lookup_list ancestors key)
    then NONE
    else SOME (Termtab.cons_list (key, path) ancestors)
  end

fun safe_steps_at_with charge taken step collect cs node pos initial trail =
  let
    val initial_count = clasetGoal.goal_count node

    fun goal_of current =
      let val {asl, w, ...} = clasetGoal.goal_at current pos
      in (asl, w) end

    val charge_step = charge_growth charge (fn () => goal_of node)

    fun next current ancestors =
      (charge_if charge searchBudget.Candidate;
       case first_result (step cs (current, pos)) of
           NONE => NONE
         | SOME (result as (_, child)) =>
             Option.map
               (fn extended =>
                  (charge_if charge searchBudget.Application;
                   taken (current, pos);
                   (result, extended)))
               (if clasetGoal.child_count current child = 0 then SOME ancestors
                else extend_branch ancestors current pos))

    fun repeat ((record, current), ancestors) acc =
      let val collected = collect ((pos, record, current), acc)
      in
        if clasetGoal.goal_count current < initial_count then
          (collected, current, ancestors)
        else
          (charge_step (fn () => goal_of current);
           case next current ancestors of
               NONE => (collected, current, ancestors)
             | SOME result => repeat result collected)
      end
  in
    case next node trail of
        NONE => NONE
      | SOME result => SOME (repeat result initial)
  end

fun keep_last ((_, record, next), _) = SOME (record, next)

fun safe_saturation_with steps cs node initial =
  let
    fun first_goal current acc ancestors =
      let
        val count = clasetGoal.goal_count current
        fun inspect pos =
          if pos > count then NONE
          else
            case steps cs current pos acc ancestors of
                NONE => inspect (pos + 1)
              | result => result
      in
        inspect 1
      end

    fun saturate current acc ancestors =
      case first_goal current acc ancestors of
          NONE => acc
        | SOME (collected, next, extended) => saturate next collected extended
  in
    saturate node initial Termtab.empty
  end

fun fold_saturation step charge taken ctxt cs node collect initial =
  safe_saturation_with
    (safe_steps_at_with charge taken (step ctxt) collect)
    cs node initial

fun fold_safe_saturation_with charge =
  fold_saturation repeated_safe_step_in charge
fun fold_safe_saturation charge = fold_safe_saturation_with charge ignore
fun fold_final_safe_saturation charge =
  fold_saturation (safe_step final_safe_cascade_in true) charge ignore

(* [charge] ends a budgeted search among safe steps, which may go on for
   ever, and may cut it off there.  The search resumes by forcing the same
   sequence again, which makes the steps again from the first one.
   [recharged charge ()], taken for each forcing, does not charge again
   what earlier ones paid. *)
fun recharged charge =
  let
    val paid = ref 0
  in
    fn () =>
      let
        val free = ref (!paid)
      in
        fn (kind : searchBudget.kind) =>
          if !free > 0 then free := !free - 1
          else (charge kind; paid := !paid + 1)
      end
  end

fun again recharge = Option.map (fn forcing => forcing ()) recharge

fun safe_steps_at_in charge taken ctxt cs node pos ancestors =
  case safe_steps_at_with charge taken
         (fn cs => fn input as (n, i) =>
           if isSome (returned_source cs n i) then safe_step_in ctxt cs input
           else repeated_safe_step_in ctxt cs input) keep_last
         cs node pos NONE ancestors of
      SOME (SOME result, _, extended) => SOME (result, extended)
    | _ => NONE

fun safe_saturate_all_in charge taken ctxt cs node =
  fold_safe_saturation_with charge taken ctxt cs node keep_last NONE

(* Isabelle names the unsafe steps for what they may do: instantiate
   variables.  A step guesses when it leaves an unknown undetermined, and
   there are two ways to do that: it can leave an unknown the goal already
   carries standing for a term built out of the rule's own new
   metavariables, and it can leave one of those new metavariables standing
   in the children with nothing there to fix it.  Either way the guess can
   be guessed again at the next expansion, so a depth-first search can
   follow one indefinitely, while a step whose new metavariables the goal
   settles as it applies them has guessed nothing.  Isabelle is spared the
   first way by its rule set rather than by its search -- the membership
   rules whose premise unifies with a flexible argument are simplification
   rules there and elimination rules here -- so it is the search that has to
   keep the two apart. *)
fun guessed_meta metas direct =
  case #terms (direct_created direct) of
      [] => false
    | created =>
        let
          val store = direct_store direct
          fun created_meta meta =
            List.exists (fn made => clasetMeta.same_meta made meta) created
          fun refines meta =
            List.exists created_meta (clasetMeta.metas_of store meta)
          fun children_carry_created () =
            let
              val children =
                List.concat
                  (map (fn (asl, w) => w :: asl) (#1 (direct_result direct)))
            in
              List.exists created_meta (clasetGoal.marked_terms children)
            end
        in
          List.exists refines metas orelse children_carry_created ()
        end

fun sift keep metas sequence =
  let
    fun sifted current =
      seq.delay
        (fn () =>
          case seq.cases current of
              NONE => seq.empty
            | SOME (direct, rest) =>
                if keep (guessed_meta metas direct) then
                  seq.cons direct (sifted rest)
                else sifted rest)
  in
    sifted sequence
  end

fun guess_free metas = sift not metas
fun guessing metas = sift (fn guessed => guessed) metas

fun first_guess_free metas deferred current =
  case seq.cases current of
      NONE => (NONE, deferred)
    | SOME (direct, rest) =>
        if guessed_meta metas direct then
          first_guess_free metas (direct :: deferred) rest
        else (SOME (direct, rest), deferred)

(* Stable: the deferred alternatives keep their order among themselves,
   and reaching the first guess-free one costs only the guesses it passes
   -- the very alternatives the search would otherwise have expanded
   first. *)
fun guesses_last_after metas deferred current =
  seq.delay
    (fn () =>
      case first_guess_free metas deferred current of
          (NONE, deferred) => seq.fromList (List.rev deferred)
        | (SOME (first, rest), deferred) =>
            seq.cons first (guesses_last_after metas deferred rest))

fun guesses_last metas sequence =
  if List.null metas then sequence
  else guesses_last_after metas [] sequence

fun guess_free_first cascade cs (input as (node, _)) =
  guesses_last (clasetGoal.undetermined_metas node) (cascade cs input)

fun lazy_append left right =
  seq.append left (seq.delay right)

(* Isabelle's [inst_step_tac ORELSE' unsafe_step_tac]: the unifying steps,
   and the unsafe rules only where no unifying step applies.  The cut is
   what the guess-free order has to reach past.  The rules whose premise
   unifies with a flexible argument -- the seeded membership eliminations
   -- are safe rules read in Unify mode, so they are unifying steps, and a
   goal whose every unifying step guesses an unknown never sees an unsafe
   step that guesses none.  So where the unifying steps guess without
   exception, the unsafe steps that guess nothing are offered first, then
   the unifying steps' guesses, then the unsafe steps' guesses.

   A safe rule's unifying step that binds an unknown of the goal commits
   the search to that value, and it can bind the wrong one:
   [rtrancl_refl] closes [RTC R ?y b] by [?y := b] where only an edge
   [R a b] gives the [?y = a] a sibling needs, and Isabelle's fast fails
   there.  A depth-first search draws a step's alternatives one at a
   time, so it reaches past such a binding at the cost of the failure
   that sends it back: there, once a safe rule's step has bound one, the
   unsafe steps follow the unifying ones.  Past a closing by an assumption
   or a contradiction that bound unknowns, the search is told of the
   unsafe steps: an assumption [r a c] closes [r ?x c] where a sibling
   needs the [?x = f a] of the rule [r x y ==> r (f x) y].  Those that
   leave the unknowns open are told apart, as one may lead to the same
   premise again without end: transitivity does.  A search that draws
   every alternative of the node it expands would pay for the unsafe
   steps at every binding, and keeps the cut. *)
datatype unsafe_order =
    Appended
  | Cut
  | NoteCut of unit -> unit
  | CutUnlessBound of
      node -> {valued : direct seq.seq, open_steps : direct seq.seq} -> unit

fun unsafe_rung derive order cs (input as (node, pos)) =
  let
    val metas = clasetGoal.undetermined_metas node
    val beside =
      case order of
          Cut => seq.append
        | NoteCut _ => seq.append
        | _ => offered_beside cs input
    val unsafe_applications = unsafe_applications beside cs
    fun unsafe_cascade input =
      unsafe_applications (fn () => unsafe_candidates cs input) input
    fun cut_unless_bound pass_over =
      if List.null metas then
        first_nonempty [inst_cascade derive cs, unsafe_cascade] input
      else
        seq.delay
          (fn () =>
            let
              val bound = ref false
              val closed = ref ([] : clasetMeta.meta list)
              fun binds direct meta =
                Option.isSome
                  (clasetMeta.term_residue (direct_store direct) meta)
              fun note_rule direct =
                (if not (!bound) andalso List.exists (binds direct) metas
                 then bound := true
                 else ();
                 direct)
              fun note_closing direct =
                (closed :=
                   List.filter
                     (fn meta =>
                        List.exists
                          (fn old => clasetMeta.same_meta old meta) (!closed)
                        orelse binds direct meta) metas;
                 direct)
              fun gives_value direct =
                List.exists
                  (fn meta =>
                     not (clasetMeta.is_meta
                            (clasetMeta.norm (direct_store direct) meta)))
                  (!closed)
              fun unsafe_steps () =
                guesses_last metas (unsafe_cascade input)
              val unifying_steps =
                case pass_over of
                    NONE => inst_cascade derive cs
                  | SOME _ =>
                      inst_cascade_marking
                        {closings = seq.map note_closing,
                         rules = seq.map note_rule} derive cs
            in
              case first_guess_free metas [] (unifying_steps input) of
                  (NONE, []) => unsafe_steps ()
                | (NONE, deferred) =>
                    let
                      (* The two passes use the same unsafe rule order.
                         Share lookup while keeping attempts independent. *)
                      val tagged = Portable.HOLSusp.delay
                        (fn () => unsafe_candidates cs input)
                      fun unsafe () =
                        unsafe_applications
                          (fn () => Portable.HOLSusp.force tagged) input
                    in
                      lazy_append (guess_free metas (unsafe ()))
                        (fn () =>
                          lazy_append (seq.fromList (List.rev deferred))
                            (fn () => guessing metas (unsafe ())))
                    end
                | (SOME (first, rest), deferred) =>
                    let
                      val unifying =
                        seq.cons first (guesses_last_after metas deferred rest)
                      (* A unification that writes out a pair introduces
                         unknowns beyond the step's own. It may now match
                         where the written terms did not, committing a
                         sibling to any of its bindings, not necessarily
                         to the pair itself. A pair matched as written
                         introduces nothing and keeps the ordinary cut. *)
                      fun split_pair () =
                        clasetMeta.term_meta_count (direct_store first) >
                        clasetMeta.term_meta_count (clasetGoal.store node) +
                        length (#terms (direct_created first))
                      fun chooses meta =
                        binds first meta andalso
                        clasetGoal.occurs_elsewhere node pos meta
                    in
                      case pass_over of
                          NONE =>
                            if clasetGoal.goal_count node > 1 andalso
                               split_pair () andalso List.exists chooses metas
                            then lazy_append unifying unsafe_steps
                            else
                              (case (order, direct_kind first) of
                                   (NoteCut note, RuleApplication _) =>
                                     if split_pair () andalso
                                        List.exists (binds first) metas
                                     then note () else ()
                                 | _ => ();
                               unifying)
                        | SOME pass_over =>
                            lazy_append unifying
                              (fn () =>
                                 if !bound then unsafe_steps ()
                                 else
                                   (if List.null (!closed) then ()
                                    else
                                      let val steps = seq.delay unsafe_steps
                                      in
                                        pass_over node
                                          {valued =
                                             seq.filter gives_value steps,
                                           open_steps =
                                             seq.filter (not o gives_value)
                                               steps}
                                      end;
                                    seq.empty))
                    end
            end)
  in
    (* At a repeated OR source a different instantiation may still be a
       dead end. Leave the unsafe alternatives behind it, not cut off. *)
    case if isSome (returned_source cs node pos) then Appended else order of
        Appended =>
          guesses_last metas
            (append_results (inst_cascade derive cs) unsafe_cascade input)
      | CutUnlessBound pass_over => cut_unless_bound (SOME pass_over)
      | _ => cut_unless_bound NONE
  end

(* The step at one goal of a node no safe step applies to. *)
fun saturated_step_in derive ctxt order =
  wrapped_step_in {written_too = true} ctxt clasetLib.app_unsafe_wrappers
    (fn cs => fn input =>
       lazy_append (unsafe_rung derive order cs input)
         (fn () =>
            lazy_append (left_split_results_in ctxt input)
              (fn () =>
                 lazy_append (closing_results cs input)
                   (fn () => split_unknown_results_in derive input))))

type charges = {derive : unit -> unit, taken : node * int -> unit}

fun general_step_in ({derive, taken} : charges) ctxt order cs
      (input as (node, _)) =
  case safe_saturate_all_in NONE taken ctxt cs node of
      SOME result => seq.result result
    | NONE => saturated_step_in derive ctxt order cs input

fun step_in_with charges ctxt cs = general_step_in charges ctxt Cut cs

(* The safe steps are tried at every goal of the node whichever goal the
   step is for, so they are tried once, and not again for each goal that
   has no step. *)
fun first_step_in_with charge tried ctxt cs node =
  let
    val recharge = Option.map recharged charge
    fun derive () = charge_if charge searchBudget.Candidate
    fun steps_at pos =
      (tried (node, pos);
       saturated_step_in derive ctxt Cut cs (node, pos))
    (* The unifier reads one of the sums that a number is, so where a goal
       has a sum with an unknown summand, the goal that may settle the
       unknown is tried beside it. *)
    fun steps_beside pos () =
      case clasetGoal.position_settling node [pos] of
          SOME other => steps_at other
        | NONE => seq.empty
    fun steps_for pos =
      let val steps = steps_at pos
      in
        if clasetGoal.sums_unknown node pos andalso not (seq.null steps)
        then lazy_append steps (steps_beside pos)
        else steps
      end
  in
    seq.delay
      (fn () =>
        case safe_saturate_all_in (again recharge) tried ctxt cs node of
            SOME result => seq.result result
          | NONE =>
              first_nonempty
                (List.tabulate (clasetGoal.goal_count node,
                                fn index => fn _ => steps_for (index + 1)))
                node)
  end

val uncharged : charges = {derive = listUtil.no_checkpoint, taken = ignore}

fun step_in ctxt cs = step_in_with uncharged ctxt cs

(* With one goal the two cutting steps coincide. Remember a cut without
   drawing any of the introductions it passed over. Only their ordinary
   applications are wanted, not variants unifying a postponed premise. *)
fun single_step_in ctxt cs node =
  let
    val input = (node, 1)
    val cut = ref false
    val order = NoteCut (fn () => cut := true)
    val steps = general_step_in uncharged ctxt order cs input
    fun intros () =
      List.filter (fn ((_, (elim, _)), _) => not elim)
        (unsafe_candidates cs input)
    fun omitted () =
      if not (!cut) then NONE
      else
        let
          val rules = rule_applications_with (seq.result o #1) (K true)
            all_tags no_note clasetUnify.Unify clasetUnify.NoImitation
            cs false all_tags intros
        in SOME (seq.map #2 (direct_step rules input)) end
  in
    {states = seq.map #2 steps, omitted = omitted}
  end

fun close_assumptions node =
  if clasetGoal.goal_count node = 0 then SOME node
  else
    case first_result (direct_step assumption_only (node, 1)) of
        NONE => NONE
      | SOME (_, next) => close_assumptions next

(* The existential introduction, without loading its seed theory. *)
val witness_intro =
  let
    val p = mk_var ("P", Type.alpha --> Type.bool)
    val x = mk_var ("x", Type.alpha)
    val px = mk_comb (p,x)
  in list_mk_forall ([p,x], mk_imp (px, mk_exists (x,px))) end

(* A diagonal introduction [R x x] suggests the identity for
   [R (f y) y], or g for [R (f y z) (g y z)]. Do not bind f in the
   search: another goal might instead need f constant. Check the whole
   conjunction here, including any shared argument a second introduction
   can name. Only a finished proof leaves this trial. *)
local
  exception Miss
  exception Spent
  fun require true = () | require false = raise Miss
in
fun function_witness ({candidate,application,normalization}
                      : searchBudget.charger) cs w =
  if not (is_exists w andalso is_abs (rand w)) then NONE
  else let
    val room = ref 8192
    fun spend () =
      if !room > 0 then room := !room - 1 else raise Spent
    fun tick () = (spend (); candidate ())
    fun charge () = (spend (); application (); normalization ())
    fun infer f x = (charge (); f x)
    fun count ty =
      (tick (); if Type.is_vartype ty then ()
                else List.app count (#Args (Type.dest_thy_typeid ty)))
    (* Only substitute an atom or the identity. Never normalize a
       general application, not even one recovered from a rule. *)
    fun admit 0 = () | admit n = (tick (); admit (n-1))
    fun inspect t =
      let
        (* Pay before exposing each suspended node. In particular,
           the kernel's type query for a lambda can follow the entire
           operator spine of its body before we see the result type. *)
        fun expose () = (tick (); normalization ())
        val _ = clasetNorm.visit_suspended
          {node=expose,binder=count,inference=charge} t
        val binders = ref 0
        val size = Term.raw_fold
          {atom=fn _ => fn a => (tick (); count (type_of a); 1),
           bv=fn _ => fn _ => (tick (); 1),
           comb=fn _ => fn a => fn b => (tick (); a+b+1),
           abs=fn _ => fn _ => fn n =>
             (tick (); binders := !binders + 1; n+1)} 0 t
        (* Each binder opening can copy the rest of the term. *)
        val _ = require (!binders <= 32)
      in fn () => admit (size * (1 + !binders)) end
    val _ = tick ()
    (* Read the witness type from the quantifier, not its body. *)
    val predicate = fst (Type.dom_rng (type_of (rator w)))
    val _ = Type.dom_rng (fst (Type.dom_rng predicate))
    val reserve = inspect w
    val _ = reserve ()
    val (f,rest) = dest_exists w
    val (xs,body) =
      if is_exists rest then
        let val (x,b) = dest_exists rest in ([x],b) end
      else ([],rest)
    val _ = require (not (is_exists body orelse tmem f xs))
    val _ = require (clasetLib.rule_count cs <= 1024)
    fun binary t =
      case strip_comb t of
          (r,[x,y]) => (require (is_const r); (r,x,y))
        | _ => raise Miss
    fun first bound t =
      if is_conj t then first bound (fst (dest_conj t))
      else if is_forall t then
        let val (x,b) = dest_forall t in first (x::bound) b end
      else (bound,binary t)
    val (bound,(r,l,h)) = first xs body
    fun choose t u =
      let
        val (head,args) = strip_comb t
        val _ = require (aconv f head andalso not (null args) andalso
                         not (tmem f bound) andalso
                         List.all (fn x => tmem x bound) args)
        val (g,ys) = strip_comb u
      in
        if length args = 1 andalso aconv (hd args) u then mk_abs (u,u)
        else (require ((is_const g orelse is_var g andalso
                        not (tmem g (f::bound))) andalso
                       ListPair.allEq (fn (x,y) => aconv x y) (args,ys)); g)
      end
    val value = choose l h handle Miss => choose h l
    val _ = require (type_of f = type_of value)
    (* Only inspect the live declarations. Forcing the derived index
       here could pay for an unbounded history of deleted rules. *)
    val _ = admit (clasetLib.rule_count cs)
    val rules = clasetLib.rules_of cs
    fun declared safe statement =
      let
        fun same (spec : clasetLib.rulespec, (_,thm)) =
          (tick ();
           if #kind spec = clasetRules.Intro andalso #safe spec = safe
              andalso HOLset.isEmpty (Thm.hypset thm) andalso
              aconv (concl thm) statement andalso
              (Tag.isEmpty (Thm.tag thm) orelse Tag.isDisk (Thm.tag thm))
           then SOME thm else NONE)
      in
        case Lib.get_first same rules of
            SOME th => th
          | NONE => raise Miss
      end
    val _ = declared false witness_intro
    val x = mk_var ("x",type_of l)
    fun relation a b = list_mk_comb (r,[a,b])
    val diagonal = declared false (mk_forall (x,relation x x))
    fun reduce t =
      if is_comb t andalso is_abs (rator t) then
        (require (aconv (rator t) value); infer BETA_CONV t)
      else infer REFL t
    fun prove other t =
      if is_forall t then
        let val (v,b) = dest_forall t in infer (GEN v) (prove other b) end
      else if is_conj t then
        let val (p,q) = dest_conj t
            val _ = declared true (concl boolTheory.AND_INTRO_THM)
        in infer (uncurry CONJ) (prove other p,prove other q) end
      else let
        val (s,u,v) = binary t
        val _ = require (aconv r s)
        val left = reduce u
        val right = reduce v
        val a = rhs (concl left) and b = rhs (concl right)
        val proof =
          if aconv a b then infer (SPEC a) diagonal
          else case other of
                   NONE => raise Miss
                 | SOME (th,left) => infer (SPEC (if left then b else a)) th
        val eq = infer MK_COMB (infer MK_COMB (infer REFL r,left),right)
      in infer (EQ_MP (infer SYM eq)) proof end
    fun instantiate t v =
      let val (a,b) = dest_exists t
      in normalization (); subst [a |-> v] b end
    val target = instantiate w value
    (* Only the second existential needs a net query. The unsafe
       partition supplies possible constants, not proof authority:
       check each statement against the original declaration. *)
    fun fix z (_,(_,th)) =
      let
        val _ = tick ()
        val _ = inspect (concl th) ()
        val (v,p) = dest_forall (concl th)
        val (s,a,b) = binary p
        val _ = require (aconv r s)
        val left = is_const a
        val (c,u) = if left then (a,b) else (b,a)
        val _ = require (is_const c andalso aconv u v)
        val _ = require (type_of c = type_of z)
        val law = declared false (concl th)
        val _ = reserve ()
        val proof = prove (SOME (law,left)) (instantiate target c)
      in SOME (infer (EXISTS (target,c)) proof) end
      handle Miss => NONE | HOL_ERR _ => NONE
    val result =
      case xs of
          [] => (reserve (); prove NONE target)
        | z::_ =>
            let val choices = clasetLib.unify_intro_candidates_measured tick
                  (clasetLib.unsafe_part cs)
                  (clasetNet.termView tick (K true) true) (relation x x,[])
            in case Lib.get_first (fix z) choices of
                   SOME th => th | NONE => raise Miss
            end
    val th = infer (EXISTS (w,value)) result
  in require (aconv w (concl th)); SOME th end
  handle Miss => NONE | Spent => NONE | HOL_ERR _ => NONE
end

(* Look up the elimination by statement. Loading the theory that
   declares it would install its other rules even in a bare claset. *)
val conjunction_elimination =
  let
    val p = mk_var ("p",Type.bool)
    val q = mk_var ("q",Type.bool)
    val r = mk_var ("r",Type.bool)
  in
    list_mk_forall ([p,q,r],
      mk_imp (mk_conj (p,q),mk_imp (mk_imp (p,mk_imp (q,r)),r)))
  end

(* [?P x |- A x] and [?P y |- B y] suggest a witness for a third
   sibling [A z, B z |- ?P z]. Read both applications and memberships.
   Use only the conjunction rules, not a second safe search. Bound
   both the sibling comparisons and the steps on the larger instance.
   Requiring bare applications to parameters keeps substitution from
   exposing arbitrary beta redexes in the other goals. *)
fun joint_witness ctxt cs (node,pos) =
  if clasetGoal.goal_count node < 3 orelse clasetGoal.goal_count node > 32
     orelse not (clasetGoal.has_unknowns node pos) then NONE
  else let
    val store = clasetGoal.store node
    fun read tm =
      if clasetNorm.is_membership tm then (rand tm, rand (rator tm))
      else dest_comb tm
    fun application tm =
      let val (p,x) = read tm
      in
        if clasetMeta.is_open_meta store p andalso
           is_var x andalso clasetMeta.is_eigen store x
        then SOME (p,x) else NONE
      end handle HOL_ERR _ => NONE
    fun active kind statement =
      let
        fun present ({spec,thm,...} : clasetLib.aesop_rule) =
          if #kind spec = kind andalso #safe spec andalso
             HOLset.isEmpty (Thm.hypset thm) andalso
             aconv (concl thm) statement then SOME thm else NONE
      in Lib.get_first present
           (clasetLib.rules_for_derived_concl cs statement) end
    fun finish rules 0 _ = NONE
      | finish (rules as (intro,elim)) fuel current =
          if clasetGoal.goal_count current = 0 then SOME current
          else let
            val input = (current,1)
            fun next (_,child) = finish rules (fuel-1) child
            fun apply e th =
              let val step = rule_step (traceUtil.level_of
                                clasetReplay.tracer ctxt)
                    {theorem=th,elim=e,mode=clasetUnify.Match}
                    searchBudget.free_charger
              in Option.mapPartial next (first_result (step input)) end
          in
            case first_result (direct_step assumption_only input) of
                SOME result => next result
              | NONE =>
                  let val (_,w) = clasetGoal.render current 1
                  in
                    if is_conj w orelse
                       clasetNorm.is_membership w andalso is_abs (rand w)
                    then apply false intro else apply true elim
                  end
          end
    fun witness (p,arg) =
      let
        val goals = clasetGoal.render_goals node
        val terms = List.concat (map (fn (asl,w) => w::asl) goals)
        val x = variant (free_varsl terms) arg
        fun same tm =
          case application tm of
              SOME (q,y) => if aconv p q then SOME y else NONE
            | NONE => NONE
        fun required (hyps,goal) =
          case List.mapPartial same hyps of
              [y] => if free_in y goal andalso
                        not (clasetMeta.mentions_meta goal)
                     then SOME (subst [y |-> x] goal) else NONE
            | _ => NONE
        val parts = op_mk_set aconv (List.mapPartial required goals)
        fun supports (hyps,goal) =
          case same goal of
              NONE => false
            | SOME y => List.all (fn a => tmem (subst [x |-> y] a) hyps) parts
        fun plain tm =
          case application tm of
              SOME (q,_) => aconv p q
            | NONE => not (clasetMeta.mentions_meta tm)
      in
        if length parts < 2 orelse not (List.all plain terms) orelse
           not (List.exists supports goals) then NONE
        else case (active clasetRules.Intro (concl boolTheory.AND_INTRO_THM),
                   active clasetRules.Elim conjunction_elimination) of
            (SOME intro,SOME elim) =>
              Option.mapPartial (fn s =>
                finish (intro,elim) 128 (clasetGoal.extend_store s node))
                (clasetMeta.bind (p,mk_abs (x,list_mk_conj parts)) store)
          | _ => NONE
      end
    val (asl,w) = clasetGoal.render node pos
  in
    if clasetGoal.formula_size node > 1024 then NONE
    else Option.mapPartial witness (Lib.get_first application (w::asl))
  end

(* A sibling can supply the pair read by FST p or FST (SND p).
   It cannot turn a rigid k x into a pair just by choosing x. *)
fun reads_unknown head tm =
  clasetNet.reads_pairs head andalso
  clasetMeta.is_meta (fst (strip_comb (clasetNet.pair_unknown tm)))

(* The term with an unknown of its own for each part of it that the
   unifier reads only as it stands: an unknown applied to arguments,
   which meets an application and no other term, and an abstraction that
   holds an unknown, whose value may drop the bound variable or come to
   hold it. A projection also depends on the value of its pair. Meeting
   FST p with FST q may bind p to q even though a later argument needs
   a different pair with the same first component. The new unknown
   stands for whatever the part becomes. *)
fun loosened pairs params (store, tm) =
  let
    fun unknown_for (store, tm) =
      let
        val (meta, store') =
          clasetMeta.new_meta {allow = params, ty = type_of tm} store
      in
        (store', meta)
      end
    fun loosen (store, tm) =
      case strip_comb tm of
          (_, []) =>
            if is_abs tm andalso
               List.exists clasetMeta.is_meta (free_vars tm)
            then unknown_for (store, tm)
            else (store, tm)
        | (head, args) =>
            if clasetMeta.is_meta head orelse
               pairs andalso reads_unknown head tm
            then unknown_for (store, tm)
            else
              let
                val (store', loose) = foldl_map loosen (store, head :: args)
              in
                (store', list_mk_comb (hd loose, tl loose))
              end
  in
    loosen (store, normalize_term store tm)
  end

fun loosened_goal pairs (node, pos) =
  let
    val {params, asl, w} = clasetGoal.goal_at node pos
    val (store, loose) =
      foldl_map (loosened pairs params) (clasetGoal.store node, w :: asl)
    val goal = {params = params, asl = tl loose, w = hd loose}
  in
    (clasetGoal.replace_goal node
       {pos = pos, children = [goal], store = store}, pos)
  end

(* Whether a rule's conclusion, and an elimination's major premise, meet a
   [loosened_goal] when they are loosened too.  [?h ?y] in a rule meets
   [b] only once [?y] is a parameter.  With [beyond], whether one does
   that does not meet it as it stands. *)
fun has_loose_rule {beyond} cs (input as (node, pos)) =
  let
    val (asl, w) = clasetGoal.render node pos
    val {params, ...} = clasetGoal.goal_at node pos
    fun meets_reading read (candidate as ((_, (is_elim, _)), _)) =
      let
        val {conclusion, premises, metas, store, ...} =
          freshen_prepared node pos
            (Portable.HOLSusp.force (prepared_entry candidate))
        val config =
          {mode = clasetUnify.Unify, rule_metas = metas,
           imitate = clasetUnify.NoImitation}
        fun unified store tm target =
          let val (store', tm') = read (store, tm)
          in clasetUnify.unify store' config (tm', target) end
      in
        case unified store conclusion w of
            NONE => false
          | SOME store' =>
              not is_elim orelse
              List.exists (Option.isSome o unified store' (hd premises)) asl
      end
    fun meets candidate =
      (* A rule's own pair is fresh, not shared with a sibling. *)
      meets_reading (loosened false params) candidate andalso
      not (beyond andalso meets_reading Lib.I candidate)
    fun offers part =
      List.exists meets
        (rule_candidates listUtil.no_checkpoint clasetUnify.Unify part input)
      orelse
      List.exists (meets o snd) (opened_candidates_at input part)
  in
    List.exists offers (rule_parts cs)
  end

(* The steps that read a formula need its unknown's value first: where the
   formula is an unknown, or a side of the equation or the membership it
   states is one, and where an assumption to substitute with holds one. *)
fun awaits_value (asl, w) =
  let
    fun is_unknown tm =
      clasetMeta.is_meta (fst (boolSyntax.strip_comb tm))
    fun waits tm =
      case total boolSyntax.dest_neg tm of
          SOME body => waits body
        | NONE =>
            is_unknown tm orelse
            (case total boolSyntax.dest_eq tm of
                 SOME (left, right) => is_unknown left orelse is_unknown right
               | NONE => clasetNorm.has_unknown_membership tm)
    fun substitutes tm =
      is_eq tm andalso List.exists clasetMeta.is_meta (free_vars tm)
  in
    List.exists waits (w :: asl) orelse List.exists substitutes asl
  end

(* Whether a value of its unknowns may give a goal without a step one.  It
   must not say no where a value gives a step, so what the unifier cannot
   read is taken to become anything ([loosened]).  The rules are tried by
   unification, those that a safe step only matches too: what an instance
   of the goal matches, the goal unifies with.  What a wrapper does at a
   value is not known. *)
fun may_get_step_in cs (input as (node, pos)) =
  let
    fun may_get_one () =
      let val loose as (node', _) = loosened_goal true input
      in
        awaits_value (clasetGoal.render node' pos) orelse
        not (seq.null (unifying_assumption_results loose)) orelse
        not (seq.null (unifying_contradiction_results loose)) orelse
        has_loose_rule {beyond = false} cs loose
      end
  in
    clasetGoal.has_unknowns node pos andalso
    (clasetLib.has_wrappers cs orelse may_get_one ())
  end

(* Whether the goal has a step or may get one. *)
fun may_step_with derive ctxt cs (input as (node, pos)) =
  (clasetLib.has_wrappers cs andalso clasetGoal.has_unknowns node pos) orelse
  may_get_step_in cs input orelse
  not (seq.null (safe_step_in ctxt cs input)) orelse
  not (seq.null (saturated_step_in derive ctxt Cut cs input))

fun may_step_in ctxt = may_step_with listUtil.no_checkpoint ctxt

fun hopeless_in ({derive, taken} : charges) ctxt cs node =
  not (Lib.all
         (fn index =>
            let val input = (node, index + 1)
            in
              taken input;
              may_step_with derive ctxt cs input
            end)
         (List.tabulate (clasetGoal.goal_count node, Lib.I)))

(* A wrapper may run the step at another node; what is passed over there
   is no step of this one.

   The value a step passed over gives an unknown is another guess, and one
   that leads on to further ones: [r x y ==> r (f x) y] gives [?x = f ?y],
   then [?y = f ?z], without end.  So does a step that gives none.  So the
   step is taken only where every other goal has a step or may still get
   one: otherwise no value the guesses come to solves them all. *)
fun fast_step_in charges ctxt cs (input as (node, pos)) =
  let
    val nothing = {valued = seq.empty, open_steps = seq.empty}
    val passed_over =
      ref (nothing : {valued : direct seq.seq, open_steps : direct seq.seq})
    fun keeps_others unchanged (_, next) =
      let
        val shift = clasetGoal.child_count node next - 1
        fun kept index =
          let
            val before' = index + 1
            val after = if before' < pos then before' else before' + shift
          in
            before' = pos orelse
            (if boolSyntax.goal_eq (clasetGoal.render node before')
                  (clasetGoal.render next after)
             then Portable.HOLSusp.force (Vector.sub (unchanged, index))
             else may_step_in ctxt cs (next, after))
          end
      in
        Lib.all kept (List.tabulate (clasetGoal.goal_count node, Lib.I))
      end
    fun pass_over at steps =
      if Portable.pointer_eq (at, node) then passed_over := steps else ()
  in
    {steps =
       general_step_in charges ctxt (CutUnlessBound pass_over) cs input,
     passed_over = fn () =>
       let
         val {valued, open_steps} = !passed_over
         val unchanged =
           Vector.tabulate
             (clasetGoal.goal_count node,
              fn index =>
                Portable.HOLSusp.delay
                  (fn () => may_step_in ctxt cs (node, index + 1)))
         fun kept steps =
           seq.filter (keeps_others unchanged)
             (wrapped_step_in {written_too = false} ctxt no_wrappers
                (fn _ => fn _ => steps) cs
                input)
       in
         {valued = kept valued, open_steps = kept open_steps}
       end}
  end

fun slow_step_in_with charges ctxt cs =
  general_step_in charges ctxt Appended cs

fun slow_step_in ctxt cs = slow_step_in_with uncharged ctxt cs

(* Prefer a step that already meets a projection as written: it can
   supply the pair directly, without enumerating a sibling's solutions.
   That preference does not make the step exhaustive. *)
fun may_get_another_in cs (input as (node, pos)) =
  clasetGoal.has_unknowns node pos andalso
  (clasetLib.has_wrappers cs orelse
   let
     val goal = clasetGoal.render node pos
     val (loose, _) = loosened_goal false input
   in
     awaits_value goal orelse
     not (boolSyntax.goal_eq goal (clasetGoal.render loose pos)) orelse
     has_loose_rule {beyond = true} cs input
   end)

(* A goal without a step ends the state.  Of the others the last comes
   first, against the order of the other searches, and a goal that may get
   another step after those whose steps are all there. *)
fun deciding_step_in ({derive, taken} : charges) ctxt cs node =
  case safe_saturate_all_in NONE taken ctxt cs node of
      SOME result => {steps = seq.result result, whole = true}
    | NONE =>
        let
          val goals =
            List.tabulate
              (clasetGoal.goal_count node,
               fn index =>
                 let val input = (node, index + 1)
                 in
                   (input, saturated_step_in derive ctxt Appended cs input)
                 end)
          fun dead (input, steps) =
            seq.null steps andalso not (may_get_step_in cs input)
          fun preferred (input, _) = not (may_get_another_in cs input)
          fun waits_for_pair (node, pos) =
            clasetGoal.has_unknowns node pos andalso
            let
              val (asl,w) = clasetGoal.render node pos
              fun reader tm = is_comb tm andalso
                reads_unknown (fst (strip_comb tm)) tm
            in List.exists (can (find_term reader)) (w :: asl) end
        in
          if List.exists dead goals then {steps = seq.empty, whole = true}
          else
            case List.find preferred (List.rev goals) of
                SOME (input, steps) =>
                  {steps = steps,
                   whole = not (seq.null steps) andalso
                           not (waits_for_pair input)}
              | NONE => {steps = #2 (List.last goals), whole = false}
        end

(* The children an inference leaves are solved one at a time, and the
   one taken first is one no unknown leaves to a guess
   ([clasetGoal.first_settled_position]), as a sibling's proof may settle
   the unknown outright: a rule whose conclusion carries an
   unknown its remaining premises do not fix leaves exactly that pair,
   and solving the premise first would abandon a solvable conjunction,
   leaving the rule unusable at any bound.  Isabelle's
   depth_tac (src/Provers/classical.ML:715 @ Isabelle2025-2) always
   takes the first child and reaches those states through higher-order
   unification instead, enumerating instances of the undetermined
   premise until one happens to fit a sibling.  Every child is solved
   either way and each is offered all of its solutions, so this is an
   order and not a choice. *)
fun depth_step_receipt receipt charge tried ctxt cs part bound (node, pos) =
  let
    val receipt =
      if isSome receipt andalso not (isSome charge) andalso
         not (isSome (clasetLib.reading_budget ctxt)) andalso
         not (clasetLib.has_wrappers cs)
      then receipt else NONE
    fun derive () = charge_if charge searchBudget.Candidate

    (* An opened rule can start the very same cases with fresh unknowns.
       Compare whole states for this check: the names can change only
       together with their uses by the other goals and their scopes. *)
    (* An unselected sibling can stand for an exponentially large term.
       Do not even size it until the selected goals agree. *)
    fun key current target =
      let
        fun selected () =
          #1 (clasetMeta.numbered (clasetGoal.open_goal_key current target))
        fun state () = clasetGoal.form current
      in
        (target, Portable.HOLSusp.delay selected, Portable.HOLSusp.delay state)
      end
    fun compare ((i, a, left), (j, b, right)) =
      let val force = Portable.HOLSusp.force
      in
        case Int.compare (i, j) of
            EQUAL =>
              (case Term.compare (force a, force b) of
                   EQUAL => clasetGoal.compare_form (force left, force right)
                 | order => order)
          | order => order
      end
    val initial = (Termtab.empty, HOLset.empty compare)

    fun solve_many _ _ _ 0 result = seq.result result
      | solve_many ancestors m target count (record, current) =
          let
            (* The children occupy [target] upwards, and solving one
               moves the rest down into its place, so the offset is
               taken afresh against the children that are left. *)
            val settled = clasetGoal.first_settled_position current
              {start = target, count = count}
          in
            seq.bind (solve_one ancestors m (current, settled))
              (solve_many ancestors m target (count - 1))
          end

    (* Delayed, so that a cut among the safe steps keeps what was found
       before them. *)
    and solve_one (ancestors, forms) m (current, target) =
      let
        val recharge = Option.map recharged charge
        fun visit seen =
          case safe_steps_at_in (again recharge) tried
                 ctxt cs current target ancestors of
              SOME (result as (_, safe_node), extended) =>
                solve_many (extended, seen) m target
                  (clasetGoal.child_count current safe_node) result
            | NONE => solve_unsafe (ancestors, seen) m (current, target)
        fun start () =
          if not (clasetGoal.has_unknowns current target) then visit forms
          else
            let val key = key current target
            in
              if HOLset.member (forms, key) then seq.empty
              else visit (HOLset.add (forms, key))
            end
      in seq.delay start end

    (* An opened rule declared safe spends no depth, as no safe step does,
       but the search can come back from it.  Where it leaves something to
       prove, that may have no proof, and the search for one goes as deep as
       the bound; so the steps that spend depth come first. *)
    and solve_unsafe (ancestors, forms) m (current, target) =
      let
        val _ = tried (current, target)
        fun solve_children trail m (result as (_, next)) =
          solve_many trail m target
            (clasetGoal.child_count current next) result
        (* A step that spends depth starts a new stretch of free steps.
           For the others the trail belongs to this alternative alone. *)
        fun free_step result =
          case extend_branch ancestors current target of
              NONE => seq.empty
            | SOME extended => solve_children (extended, forms) m result
        val closers = inst0_step_with derive cs (current, target)
        fun opened choose =
          seq.delay
            (fn () =>
              seq.bind
                (wrapped_step_in {written_too = false} ctxt no_wrappers
                  (choose o matching_opened_rules) cs (current, target))
                free_step)
        (* Only compare direct one-child replacements of this very
           goal, at the same paid depth with fresh trails. Only remember
           a subtree that produced nothing and asked no schedule question. *)
        val failed = ref NONE
        fun identical (x,y) = Term.identical x y
        fun terms xs ys = ListPair.allEq identical (xs,ys)
        fun plain n =
          let val {asl,w,params} = clasetGoal.goal_at n 1
              val ts = params @ clasetGoal.written_at n 1 @ (w :: asl)
          in null (clasetGoal.marked_terms ts) andalso
             null (clasetGoal.marked_types ts) andalso
             null (clasetGoal.loosened n 1) andalso
             clasetGoal.loose_count n = 0 andalso
             not (isSome (clasetGoal.packing cs n 1)) andalso
             terms params (#params (clasetGoal.goal_at current 1)) andalso
             clasetGoal.opened_offer n 1 = clasetGoal.EveryRule
          end
        fun same a b =
          let val {asl,w,...} = clasetGoal.goal_at a 1
              val {asl=bs,w=v,...} = clasetGoal.goal_at b 1
              val x = clasetGoal.untouched_names a 1
              val y = clasetGoal.untouched_names b 1
          in identical (w,v) andalso terms asl bs andalso
             terms (clasetGoal.written_at a 1) (clasetGoal.written_at b 1)
             andalso terms (#params x) (#params y) andalso
             terms (#handed_over x) (#handed_over y)
          end
        fun rule record =
          case clasetReplay.kind_of record of
              clasetReplay.RuleApplication {original,...} => SOME original
            | _ => NONE
        fun paid (result as (record,child)) =
          let
            fun run () = solve_children initial (m - 1) result
            fun check mark replay original start =
              let
                fun fresh () =
                  case seq.cases (run ()) of
                      SOME (answer,rest) => seq.cons answer rest
                    | NONE =>
                        (case mark () of
                             NONE => ()
                           | SOME finish =>
                               failed := SOME (child,original,
                                               Arbnum.- (finish,start));
                         seq.empty)
              in
                case !failed of
                    SOME (earlier,th,cost) =>
                      if Portable.pointer_eq (th,original) andalso
                         same earlier child andalso plain child andalso
                         plain earlier
                      then (replay cost; seq.empty)
                      else fresh ()
                  | NONE => fresh ()
              end
          in
            case receipt of
                NONE => run ()
              | SOME {mark,replay} =>
                  if clasetGoal.goal_count current <> 1 orelse
                     clasetGoal.goal_count child <> 1 then run ()
                  else seq.delay (fn () =>
                    case (mark (), rule record) of
                        (SOME start,SOME original) =>
                          if clasetGoal.has_unknowns current target then run ()
                          else check mark replay original start
                      | _ => run ())
          end
        val branching =
          if m <= 0 then seq.empty
          else
            seq.bind
              (wrapped_step_in {written_too = true} ctxt
                clasetLib.app_unsafe_wrappers
                (guess_free_first (depth_cascade part)) cs
                (current, target))
              paid
        (* As free as the safe split step it stands for. *)
        fun split () =
          seq.bind
            (direct_step (left_split_results_in ctxt) (current, target))
            free_step
        fun split_unknown () =
          seq.bind
            (direct_step (split_unknown_results_in derive) (current, target))
            free_step
      in
        seq.append closers
          (seq.append (opened #closed)
             (seq.append branching
                (seq.append (seq.delay split)
                   (seq.append (opened #others) (seq.delay split_unknown)))))
      end
  in
    if bound < 0 then seq.empty else solve_one initial bound (node, pos)
  end

val depth_step_in_with = depth_step_receipt NONE

(* A polymorphic fact read forwards can miss a proof when it is a
   later introduction that determines the type of its premise. Keep
   that choice open in a private backward search on the supplied rules
   alone. No assumptions, substitutions or failed branches escape. *)
fun cited_intros depth parent base current args (_,w) ctxt =
  let
    fun miss () = raise mk_HOL_ERR "clasetStep" "cited_intros" "no proof"
    fun require b = if b then () else miss ()
    val _ = require (depth > 0 andalso
                     not (clasetLib.has_wrappers current) andalso
                     not (isSome (clasetLib.reading_budget ctxt)) andalso
                     null (Context.Data.get clasetLib.assumed_hypotheses ctxt))
    val budget = searchBudget.child parent
      {candidates=SOME 2048, applications=SOME 48, normalization=SOME 2048}
    val {candidate,application,normalization} = searchBudget.charger budget
    fun infer () = (application (); normalization ())
    fun tick () = (candidate (); normalization ())
    fun count ty =
      let val left = ref 64
          fun walk t =
            (tick (); require (!left > 0); left := !left - 1;
             if Type.is_vartype t then ()
             else List.app walk (#Args (Type.dest_thy_typeid t)))
      in walk ty end
    val pay = searchBudget.charge_many budget
    val volume = ref 0
    (* Only universal binders. Before walking the body read the type
       off the quantifier, never the abstraction. Specialize opens it
       lazily on the indexed kernel. The named kernel can read the
       body directly. Variable names do not affect the size check. *)
    fun inspect t =
      let
        val binders = ref 0
        fun opened a ty =
          if clasetNorm.bound_as_variable then Term.body (rand a)
          else let
            val x = mk_var ("x",fst (Type.dom_rng (fst (Type.dom_rng ty))))
            val _ = infer ()
            val th = ASSUME a
            val _ = infer ()
          in concl (Thm.Specialize x th) end
        fun walk a =
          (tick ();
           if is_forall a then
             let
               val _ = require (!binders < 2)
               val _ = binders := !binders + 1
               val _ = (tick (); tick (); tick ())
               val ty = type_of (rator a)
               val _ = count ty
             in 4 + walk (opened a ty) end
           else if is_comb a then 1 + walk (rator a) + walk (rand a)
           else (require (not (is_abs a)); count (type_of a); 1))
        val size = walk t
        val units = size * (2 + !binders)
      in
        pay searchBudget.Candidate units;
        pay searchBudget.Normalization units;
        volume := !volume + size
      end
    fun clean th = HOLset.isEmpty (Thm.hypset th) andalso
                   (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
    (* Only linear data contexts. A type parameter can gain a unary
       constructor, but cannot be copied into two components. *)
    fun data ty =
      (candidate ();
       Type.is_vartype ty orelse
       (not (can Type.dom_rng ty) andalso
        case #Args (Type.dest_thy_typeid ty) of
            [inner] => data inner
          | parts => not (Type.polymorphic ty) andalso List.all data parts))
    fun rigid h =
      let val {Thy,Name,...} = dest_thy_const h
      in require (not (clasetNorm.formula_connective {Thy=Thy,Name=Name})
                  andalso not (clasetNet.reads_pairs h)) end
    fun atom guards t =
      let
        val seen = ref []
        fun variable x = (require (not (tmem x (!seen))); seen := x :: !seen)
        fun value level a =
          let val _ = (candidate (); require (level <= 4))
              val ty = type_of a
          in
            if is_var a then variable a
            else let val (h,args) = strip_comb a
                     val _ = (rigid h; require (length args <= 2))
                     fun nested x = (require (data (type_of x));
                                     value (level + 1) x)
                 in List.app nested args end;
            if data ty then ()
            else let val (dom,rng) = Type.dom_rng ty
                 in require (not (is_comb a) andalso rng = Type.bool andalso
                             data dom) end
          end
        val (head,args) = strip_comb t
        val _ = require (length args <= 2)
        val _ = if is_const head then rigid head
                else (require (tmem head guards andalso
                               length args = 1 andalso is_var (hd args));
                      variable head)
        fun argument a =
          let val before_arg = length (!seen)
          in value 0 a; require (length (!seen) <= before_arg + 1) end
        val _ = List.app argument args
      in (head,List.filter is_var args) end
    fun rule (source,(rules,heads,marked,cited)) =
      let
        val _ = inspect (concl source)
        val _ = require (clean source)
        val _ = infer ()
        val (intro,th) =
          case clasetLib.marker_of source of
              SOME {name="Intro",payload=clasetLib.Theorem th,...} => (true,th)
            | NONE => (false,source)
            | _ => miss ()
        val t = concl th
        val _ = require (clean th andalso not (markerLib.is_directive th)
                         andalso null (free_vars t))
        val (xs,body) = strip_forall t
        val _ = require (length xs <= 2 andalso
                         (intro orelse is_imp_only body andalso
                          not (null (type_vars_in_term t))))
        val (ps,result) = strip_imp_only body
        val prems = List.concat (map strip_conj ps)
        val _ = require (length prems <= 2)
        val (head,_) = atom [] result
        val _ = require (not (List.exists (same_const head) heads))
        val _ = List.foldl (fn (p,gs) => snd (atom gs p)) [] prems
      in (th::rules,head::heads,marked orelse intro,cited orelse not intro) end
    (* A forward rule can keep producing larger instances of P before
       the search reads the other implications as assumptions. When
       P a is already the antecedent, resolve an existential premise
       directly with the active introduction, without guessing a. *)
    fun witnessed target =
      let
        val _ = require (depth >= 3 andalso is_imp_only w)
        val (p,a) = dest_comb (fst (dest_imp_only w))
        val _ = require (is_const p andalso null (free_vars target))
        val x = mk_var ("x",type_of a)
        val needed = mk_imp (mk_exists (x,mk_comb (p,x)),target)
        fun matches th =
          (candidate (); pay searchBudget.Candidate (!volume);
           clean th andalso aconv (concl th) needed)
        val fact = case List.find matches args of
            SOME th => th | NONE => miss ()
        val _ = pay searchBudget.Candidate (clasetLib.rule_count current)
        fun intro (spec : clasetLib.rulespec,(_,th)) =
          (candidate ();
           #kind spec = clasetRules.Intro andalso not (#safe spec) andalso
           clean th andalso aconv (concl th) witness_intro)
        val rule = case List.find intro (clasetLib.rules_of current) of
            SOME (_,(_,th)) => th | NONE => miss ()
        (* Type instance, two specializations and composition. *)
        val _ = pay searchBudget.Normalization (4 * !volume)
        val _ = (infer (); infer (); infer ())
        val step = Drule.ISPECL [p,a] rule
        val _ = infer ()
        val proof = Drule.IMP_TRANS step fact
      in require (clean proof andalso aconv (concl proof) w); proof end
    fun attempt () =
      let
        fun size n [] = n
          | size n (_::rest) = (candidate (); require (n < 4); size (n+1) rest)
        val n = size 0 args
        (* Each marker and each unmarked implication must have been
           admitted on the first reading. No deletions or other tags. *)
        val _ = require (n >= 2 andalso clasetLib.rule_count current =
                         clasetLib.rule_count base + n)
        val _ = inspect w
        val (target,finish) =
          if is_imp_only w then
            let val (a,b) = dest_imp_only w
            in (b,fn th => (infer (); DISCH a th)) end
          else (w,Lib.I)
        val _ = require (null (type_vars_in_term target))
        val _ = atom [] target
        fun plain th = is_forall (concl th) orelse is_imp_only (concl th)
      in
        if List.all plain args then witnessed target
        else backward target finish
      end
    and backward target finish =
      let
        val (rev_rules,_,marked,cited) =
          List.foldl rule ([],[],false,false) args
        val _ = require (marked andalso cited)
        (* Only introductions. Take the first application at each
           position, without built-ins, guessing or backtracking.
           All caller variables stay rigid, even in a nested proof. *)
        val goal = ([],target)
        val _ = infer ()
        val root = clasetGoal.for_search (clasetGoal.from_goal goal)
        val rules = rev rev_rules
        (* Each argument grows by a linear context per substitution.
           Reserve the whole input volume at each expansion, before
           even selecting a goal. There are at most four steps. *)
        fun expand () = (infer (); pay searchBudget.Normalization (!volume))
        fun first [] _ = miss ()
          | first (th::rest) input =
              let
                val _ = candidate ()
                val results = supplied_rule_results_with infer no_note
                  clasetUnify.Unify clasetLib.empty_cs
                  {theorem=th,elim=false}
              in
                case seq.cases (direct_step results input) of
                    SOME ((_,next),_) => next
                  | NONE => first rest input
              end
        fun close left node =
          if clasetGoal.goal_count node = 0 then node
          else let
            val _ = require (left > 0)
            val _ = (expand (); candidate ())
            val pos = clasetGoal.first_settled_position node
              {start=1,count=clasetGoal.goal_count node}
          in close (left-1) (first rules (node,pos)) end
        val node = close (Int.min (4,depth)) root
        val _ = expand ()
        val script = clasetReplay.ground (clasetGoal.store node)
                       (clasetGoal.replay node)
        val _ = infer ()
        val (gs,validate) = clasetReplay.REPLAY_TAC script goal ctxt
        val _ = require (null gs)
        val _ = infer ()
        val proof = finish (validate [])
      in require (clean proof andalso aconv w (concl proof)); proof end
  in searchBudget.on_refusal budget (fn _ => miss ()) attempt end

end
