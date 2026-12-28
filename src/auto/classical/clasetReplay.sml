structure clasetReplay :> clasetReplay =
struct

open Abbrev HolKernel boolSyntax

val tracer =
  traceUtil.create
    {group = "classical", max = 7,
     emit = fn m => Feedback.HOL_MESG ("Classical reasoner: " ^ m)}

datatype rule_variant = Plain | Swapped | Duplicate | MakeElim

datatype hyp_subst_side = EliminateLeft | EliminateRight

datatype hyp_subst_elimination =
    DeleteReflexive of int
  | SubstituteAt of {position : int, side : hyp_subst_side}

datatype step_kind =
    Assumption of int
  | Contradiction of int * int
  | ModusPonens of {implication : int, antecedent : int}
  | RuleApplication of
      {original : thm, theorem : thm, variant : rule_variant,
       elim : bool}
  | Disch
  | Gen
  | SplitPaired
  | SplitConv
  | SplitUnknown
  | HypSubst
  | SwappedBuiltin of int
  | Wrapper

type created =
  {terms : clasetMeta.meta list, types : clasetMeta.tymeta list}
type exact_prefix_descriptor = {foralls : int, implications : int}
type exact_prefix_rebuild =
  {fresh : term list, assumptions : term list, premise : term}
type replay_action = clasetMeta.store -> tactic

datatype step_record =
  StepRecord of
    {kind : step_kind,
     target : int,
     created : created,
     validation : validation,
     action : replay_action,
     children : step_record option list}

datatype script =
  Script of
    {records : step_record list,
     length : int,
     open_goals : int}
datatype grounded_script =
  Grounded of {store : clasetMeta.store, script : script}

datatype replay_failure =
  ReplayFailure of
    {goal : goal, step : step_kind option, message : string,
     script : string}
datatype replay_outcome =
    Replayed of goal list * validation
  | ReplayFailed of replay_failure

fun make_record fields = StepRecord fields

fun kind_of (StepRecord {kind, ...}) = kind
fun target_of (StepRecord {target, ...}) = target
fun created_of (StepRecord {created, ...}) = created
fun validation_of (StepRecord {validation, ...}) = validation
fun children_of (StepRecord {children, ...}) = children
fun action_of (StepRecord {action, ...}) = action

fun nth1 function_name =
  clasetNorm.nth1 ("clasetReplay", function_name)

fun delete_nth function_name =
  clasetNorm.delete_nth ("clasetReplay", function_name)

(* Replay reproduces what the search did, so it shapes terms exactly as the
   search shaped them: [clasetNorm.reduce_conv], with no membership
   crossing.  Where the search crossed [x IN P] against [P x] it did so to
   compare two forms, and replay meets that with
   [clasetNorm.align_conclusion] at the same places. *)
val normalize_conv = clasetNorm.reduce_conv
val normalize_thm = clasetNorm.normalize_thm

fun restore_target function_name target normalized_target theorem =
  let
    val conclusion = concl theorem
    val aligned =
      if aconv conclusion normalized_target then
        clasetNorm.restate_as normalized_target theorem
      else
        raise mk_HOL_ERR "clasetReplay" function_name
          "the produced theorem misses the normalized target"
  in
    clasetNorm.align_conclusion target aligned
      handle HOL_ERR _ =>
        raise mk_HOL_ERR "clasetReplay" function_name
          "the normalized target cannot be restored exactly"
  end

val normalize_rule_thm = clasetNorm.normalize_rule_thm

fun split_imp_prefix function_name arity tm =
  clasetNorm.split_imp_prefix ("clasetReplay", function_name) arity tm

fun assumption_thm store asm target =
  let
    val asm' = clasetMeta.norm store asm
    val target' = clasetMeta.norm store target
    val assumption =
      if aconv asm' asm then ASSUME asm
      else
        let val asm_equality = normalize_conv asm
        in
          if aconv asm' (rhs (concl asm_equality)) then
            EQ_MP asm_equality (ASSUME asm)
          else
            raise mk_HOL_ERR "clasetReplay" "ASSUMPTION_TAC"
              "the normalized assumption cannot be restored exactly"
        end
    val normalized = normalize_thm assumption
    val closing =
      clasetNorm.align_conclusion target' normalized
        handle HOL_ERR _ =>
          raise mk_HOL_ERR "clasetReplay" "ASSUMPTION_TAC"
            "the selected assumption does not close the goal"
  in
    restore_target "ASSUMPTION_TAC" target target' closing
  end

fun assumption_validation prove [] = prove ()
  | assumption_validation _ _ =
      raise mk_HOL_ERR "clasetReplay" "ASSUMPTION_TAC"
        "validation received child theorems"

fun ASSUMPTION_TAC store pos (asl, w) _ =
  let val asm = nth1 "ASSUMPTION_TAC" asl pos
  in ([], assumption_validation (fn () => assumption_thm store asm w)) end

(* The unifier reads a tupled abstraction applied to a pair reduced, so an
   assumption that stands so may be a negation to it. *)
fun read_as_negation term =
  if is_neg term then term
  else rhs (concl (clasetNorm.paired_reduce_conv term))

fun CONTRADICTION_TAC store (negative_pos, positive_pos) (asl, w) _ =
  let
    val negative = nth1 "CONTRADICTION_TAC" asl negative_pos
    val positive = nth1 "CONTRADICTION_TAC" asl positive_pos
    val negative' = read_as_negation (clasetMeta.norm store negative)
    val proposition = dest_neg negative'
    val normalized_target = clasetMeta.norm store w
    fun validation [] =
          let
            val nthm = assumption_thm store negative negative'
            val pthm = assumption_thm store positive proposition
            val contradiction =
              Drule.CONTR normalized_target
                (MP (NOT_ELIM nthm) pthm)
          in
            restore_target "CONTRADICTION_TAC" w normalized_target
              contradiction
          end
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" "CONTRADICTION_TAC"
            "validation received child theorems"
  in
    ([], validation)
  end

fun MP_TAC store {implication, antecedent} (asl, w) _ =
  let
    val implication_tm = nth1 "MP_TAC" asl implication
    val antecedent_tm = nth1 "MP_TAC" asl antecedent
    val implication' = clasetMeta.norm store implication_tm
    val (premise, consequence) = dest_imp_only implication'
    val child = (consequence :: delete_nth "MP_TAC" asl implication, w)

    fun validation [child_thm] =
          let
            val ithm = assumption_thm store implication_tm implication'
            val athm = assumption_thm store antecedent_tm premise
            val consequence_thm = MP ithm athm
          in
            Drule.PROVE_HYP consequence_thm child_thm
          end
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" "MP_TAC"
            "validation received the wrong number of theorems"
  in
    ([child], validation)
  end

fun cons_assumptions assumptions asl =
  List.foldl (fn (asm, current) => asm :: current) asl assumptions

fun exact_prefix_descriptor premise =
  let
    val (bounds, body) = strip_forall premise
    val (assumptions, _) = strip_imp_only body
  in
    {foralls = length bounds, implications = length assumptions}
  end

fun eta_forall_predicate tm =
  case strip_comb tm of
      (head, [predicate]) =>
        (case total Type.dom_rng (type_of predicate) of
             SOME (domain, range) =>
               let
                 val bound = genvar domain
                 val forall_head = #1 (strip_comb (mk_forall (bound, T)))
               in
                 if range = bool andalso same_const head forall_head then
                   SOME (bound, predicate)
                 else NONE
               end
           | NONE => NONE)
    | _ => NONE

(* A rule is applied in its normal form, where a universal whose body
   applies a constant to the bound variable is contracted: [!w. Bb w] is
   [$! Bb].  Its binder is taken off either spelling. *)
fun split_foralls function_name count premise =
  let
    fun split 0 rev_bounds body = (List.rev rev_bounds, body)
      | split remaining rev_bounds body =
          let
            fun next (bound, rest) =
              split (remaining - 1) (bound :: rev_bounds) rest
          in
            case total dest_forall body of
                SOME binding => next binding
              | NONE =>
                  (case eta_forall_predicate body of
                       SOME (bound, predicate) =>
                         next (bound, mk_comb (predicate, bound))
                     | NONE =>
                         raise mk_HOL_ERR "clasetReplay" function_name
                           "the instantiated premise has too few foralls")
          end
  in
    if count < 0 then
      raise mk_HOL_ERR "clasetReplay" function_name
        "negative forall-prefix arity"
    else split count [] premise
  end

fun exact_prefix_bounds
      ({foralls, implications} : exact_prefix_descriptor) premise =
  let
    val _ =
      if implications < 0 then
        raise mk_HOL_ERR "clasetReplay" "exact_prefix_bounds"
          "negative implication-prefix arity"
      else ()
    val (bounds, _) =
      split_foralls "exact_prefix_bounds" foralls premise
  in
    bounds
  end

fun split_exact_prefix
      {descriptor = {foralls, implications}, premise, fresh} =
  let
    val (bounds, body) =
      split_foralls "split_exact_prefix" foralls premise
    val _ =
      if implications < 0 then
        raise mk_HOL_ERR "clasetReplay" "split_exact_prefix"
          "negative implication-prefix arity"
      else if length bounds <> length fresh then
        raise mk_HOL_ERR "clasetReplay" "split_exact_prefix"
          "fresh-parameter arity differs from the descriptor"
      else if
        ListPair.allEq
          (fn (bound, variable) =>
            is_var variable andalso type_of bound = type_of variable)
          (bounds, fresh)
      then ()
      else
        raise mk_HOL_ERR "clasetReplay" "split_exact_prefix"
          "a fresh parameter has the wrong type"
    val substitution =
      ListPair.map
        (fn (bound, variable) => {redex = bound, residue = variable})
        (bounds, fresh)
    val body' = Term.subst substitution body
    val (assumptions, residual) =
      split_imp_prefix "split_exact_prefix" implications body'
    val rebuild =
      {fresh = fresh, assumptions = assumptions, premise = premise}
  in
    {assumptions = assumptions, residual = residual, rebuild = rebuild}
  end

fun rebuild_exact_prefix
      ({fresh, assumptions, premise} : exact_prefix_rebuild) child_thm =
  let
    val discharged =
      List.foldr (fn (assumption, th) => DISCH assumption th)
        child_thm assumptions
    val generalized = GENL fresh discharged
  in
    clasetNorm.align_conclusion premise generalized
  end

fun rule_child function_name parent_asl premise names descriptor =
  let
    val bounds = exact_prefix_bounds descriptor premise
    val _ =
      if length bounds = length names then ()
      else
        raise mk_HOL_ERR "clasetReplay" function_name
          "recorded eigenvariable arity is corrupt"
    val fresh =
      ListPair.map
        (fn (bound, name) => mk_var (name, type_of bound))
        (bounds, names)
    val {assumptions, residual, rebuild} =
      split_exact_prefix
        {descriptor = descriptor, premise = premise, fresh = fresh}
  in
    ((cons_assumptions assumptions parent_asl, residual), rebuild)
  end

val normalize_assumption = clasetNorm.normalize_assumption

(* A rule's hypotheses that the goal poses are discharged through its
   assumptions.  Any other stays a hypothesis of the step's proof: it
   holds if the goal the caller posed assumes it, as a fact proved in a
   context from one of its assumptions does in Isabelle, and the replay
   judges validity against that context ([replay_option]). *)
fun discharge_posed asl rule =
  case hyp rule of
      [] => rule
    | hypotheses =>
        let
          val normalized_asl = map normalize_assumption asl
          fun discharge (hypothesis, current) =
            case List.find (fn (normalized, _) => aconv normalized hypothesis)
                   normalized_asl
            of
                SOME (_, theorem) => Drule.PROVE_HYP theorem current
              | NONE => current
        in
          List.foldl discharge rule hypotheses
        end

fun rule_tac_with function_name make_children
    {theorem, elim, consumed, parameters, eigenvariables} (asl, w) =
  let
    val rule0 = normalize_rule_thm theorem
    val reduced_target = rhs (concl (normalize_conv w))
    val recorded_arity =
      length eigenvariables + (if elim then 1 else 0)
    val (_, initial_conclusion) =
      split_imp_prefix function_name recorded_arity (concl rule0)
    (* The search may have matched this rule across the membership crossing,
       in which case only the form the rule was stated in matches here: the
       crossed one, or, where the search's unifier unfolded a membership in
       a compound set such as [UNCURRY f], the one that meets the rule's
       conclusion -- the membership unfolded where the rule holds an
       application, and only there, since a rule the search instantiated
       already holds the goal's own spelling everywhere else.  The goal as
       it stands is tried first, so an ordinary replay is untouched;
       [restore_target] carries the result back to [w] either way. *)
    val (rule0, restore, term_substitution, type_substitution) =
      let
        fun matched rule target (terms, types) =
          (rule, restore_target function_name w target, terms, types)
        (* The search read a pair that the rule or the goal has written out:
           read on both sides. *)
        fun paired () =
          let
            val rule' =
              clasetNorm.paired_conclusion_rule recorded_arity rule0
            val (_, conclusion) =
              split_imp_prefix function_name recorded_arity (concl rule')
            val target =
              rhs (concl (clasetNorm.paired_reduce_conv reduced_target))
          in
            case total (Term.match_term conclusion) target of
                SOME subst => matched rule' target subst
              | NONE =>
                  (* A fully instantiated conclusion may meet the goal
                     only after gathering offsets. There is then no
                     substitution to recover from the match. *)
                  (case clasetNorm.restatement w initial_conclusion of
                       SOME restore => (rule0, restore, [], [])
                     | NONE =>
                         raise mk_HOL_ERR "clasetReplay" function_name
                           "the rule's conclusion matches no spelling of \
                           \the goal")
          end
        fun spelt [] = paired ()
          | spelt (spelling :: rest) =
              let val target = spelling ()
              in
                case total (Term.match_term initial_conclusion) target of
                    SOME subst => matched rule0 target subst
                  | NONE => spelt rest
              end
        fun converted conversion () =
          rhs (concl (conversion reduced_target))
      in
        spelt
          [fn () => reduced_target,
           converted clasetNorm.membership_conv,
           converted
             (Conv.QCONV (clasetNorm.meeting_conv initial_conclusion))]
      end
    fun allowed_parameter {redex, residue} =
      is_var redex andalso is_var residue andalso
      tmem redex parameters
    val _ =
      if List.all allowed_parameter term_substitution then ()
      else
        raise mk_HOL_ERR "clasetReplay" function_name
          "conclusion alignment would instantiate a rigid variable"
    val aligned_rule =
      Drule.INST_TY_TERM
        (term_substitution, type_substitution) rule0
    val rule = discharge_posed asl aligned_rule
    val (premises0, _) =
      split_imp_prefix function_name recorded_arity (concl rule)
    val (supplied, premises, parent_asl) =
      if elim then
        let
          val major_pos =
            case consumed of
                SOME pos => pos
              | NONE =>
                  raise mk_HOL_ERR "clasetReplay" function_name
                    "an elimination record has no consumed assumption"
          val major = nth1 function_name asl major_pos
          val rule_major = hd premises0
          val (_, major_thm) =
            normalize_assumption major
          val major_thm =
            clasetNorm.align_conclusion rule_major major_thm
              handle HOL_ERR _ =>
                raise mk_HOL_ERR "clasetReplay" function_name
                  "the selected assumption misses the major premise"
        in
          ([major_thm], tl premises0,
           delete_nth function_name asl major_pos)
        end
      else ([], premises0, asl)
    val child_data = make_children parent_asl premises eigenvariables
    val (child_goals, rebuild_data) = ListPair.unzip child_data

    fun validation child_thms =
      if length child_thms <> length premises then
        raise mk_HOL_ERR "clasetReplay" function_name
          "validation received the wrong number of theorems"
      else
        let
          val premise_thms =
            ListPair.map
              (fn (data, theorem) =>
                rebuild_exact_prefix data theorem)
              (rebuild_data, child_thms)
          val result0 = Drule.LIST_MP (supplied @ premise_thms) rule
        in
          restore result0
        end
  in
    (child_goals, validation)
  end
  handle Empty =>
    raise mk_HOL_ERR "clasetReplay" function_name
      "an elimination rule has no major premise"

(* Each premise's child takes the prefix its descriptor records: the
   binders and antecedents the search took apart when it applied the
   rule.  The grounded premise can hold more of them than the search
   saw, where an unknown the search left in it stands for an abstraction
   or an implication, and the steps recorded below the child take those
   apart themselves. *)
fun RULE_TAC
    {theorem, elim, consumed, parameters, eigenvariables, prefixes} =
  let
    fun make_children parent_asl premises names =
      if length premises = length prefixes then
        ListPair.map
          (fn ((premise, child_names), descriptor) =>
            rule_child "RULE_TAC" parent_asl premise child_names
              descriptor)
          (ListPair.zip (premises, names), prefixes)
      else
        raise mk_HOL_ERR "clasetReplay" "RULE_TAC"
          "recorded prefix-descriptor arity is corrupt"
  in
    fn goal => fn _ =>
      rule_tac_with "RULE_TAC" make_children
        {theorem = theorem, elim = elim, consumed = consumed,
         parameters = parameters, eigenvariables = eigenvariables} goal
  end

(* Apply the first [immediate] premises using the recorded assumptions,
   retain those assumptions, and add the residual theorem as a new head
   assumption. *)
fun FORWARD_RULE_TAC {theorem, immediate, assumptions} (asl, w) _ =
  let
    val function_name = "FORWARD_RULE_TAC"
    val rule0 = normalize_rule_thm theorem
    val (premises, _) = strip_imp_only (concl rule0)
    val rule = discharge_posed asl rule0

    fun premise_thm (premise, position) =
      let
        val assumption = nth1 function_name asl position
        val (normalized, theorem) = normalize_assumption assumption
      in
        if aconv normalized premise then theorem
        else
          raise mk_HOL_ERR "clasetReplay" function_name
            "a selected assumption misses its immediate premise"
      end

    val supplied =
      ListPair.map premise_thm
        (List.take (premises, immediate), assumptions)
    val forward = Drule.LIST_MP supplied rule
    val added = concl forward
    val child = (added :: asl, w)

    fun validation [child_thm] = Drule.PROVE_HYP forward child_thm
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" function_name
            "validation received the wrong number of theorems"
  in
    ([child], validation)
  end

(* The classical hyp-subst step saturates, and stops where the equality it
   reached is one the search may not use.  Replay runs against a grounded
   goal, and a binding the search chose after the step can have made that
   equality usable after all: saturating afresh there eliminates what the
   recorded step left standing, and the step recorded against the residue
   then finds nothing to do.  So which equalities a step eliminated is part
   of the record, the way the substituted side already is for blast, and a
   replay repeats exactly those. *)
fun reflexive_equality tm =
  case total dest_eq tm of
      SOME (left, right) => if aconv left right then SOME left else NONE
    | NONE => NONE

fun carries_meta tm =
  List.exists clasetMeta.is_meta (free_vars tm) orelse
  List.exists clasetMeta.is_tymeta (type_vars_in_term tm)

(* src/Provers/hypsubst.ML:218 @ Isabelle2025-2 tries gen_hyp_subst_tac
   before vars_gen_hyp_subst_tac (:200).  The first refuses an equality
   with a schematic variable on either side (novars, :83); the second
   takes one.  Both refuse a variable that occurs on the other side.
   Engine metavariables are the analogue of schematic variables, so the
   first pass below takes equalities without them and the second those
   with them.
   A schematic variable made after a parameter is lifted over it, as
   [?n x], so the parameter occurs in it, and Isabelle's substitution of
   the parameter reaches it there: [?n x] becomes [?n t].  An unknown that
   [clasetMeta.admits] an eigenvariable is such an occurrence, but one
   the engine cannot rewrite.  On the other side of the equality it is
   an occurrence there, which Isabelle refuses (loose_bvar1, :89).
   Elsewhere in the goal, an unknown bound from the goal's descendants,
   where the eigenvariable no longer occurs, cannot come to hold it, and
   the substitution agrees with Isabelle's.  One shared with another open
   goal can be bound there to a term holding it, so neither pass
   substitutes an eigenvariable that such an unknown admits.  A free
   variable of the goal is no parameter, and Isabelle leaves an unknown
   that comes to hold it as it is.  A replay by position would rewrite it
   there too, so a step that substitutes a variable an unknown may come
   to hold replays its own result instead. *)
fun orientation eliminable equality =
  case total dest_eq equality of
      NONE => NONE
    | SOME (left, right) =>
        if eliminable left right then SOME EliminateLeft
        else if eliminable right left then SOME EliminateRight
        else NONE

fun substitution_at position =
  Option.map (fn side => SubstituteAt {position = position, side = side})

fun first_position choose asl =
  let
    fun search _ [] = NONE
      | search position (tm :: rest) =
          (case choose position tm of
               NONE => search (position + 1) rest
             | found => found)
  in
    search 1 asl
  end

(* The elimination, and whether an unknown of the goal admits its
   variable or its equality has unknowns.  [elsewhere] tells whether an
   unknown is in another open goal too. *)
fun first_hyp_subst_elimination store elsewhere (asl, w) =
  let
    val metas =
      Portable.HOLSusp.delay
        (fn () => List.concat (map (clasetMeta.metas_of store) (w :: asl)))
    fun admitting variable =
      List.filter (fn meta => clasetMeta.admits store meta variable)
        (Portable.HOLSusp.force metas)
    val admitted = not o List.null o admitting
    fun shared_admitting variable = List.exists elsewhere (admitting variable)
    fun eliminable variable other =
      is_var variable andalso not (free_in variable other) andalso
      not (clasetMeta.is_meta variable) andalso
      not (clasetMeta.is_eigen store variable andalso
           (shared_admitting variable orelse
            List.exists (fn meta => clasetMeta.admits store meta variable)
              (clasetMeta.metas_of store other)))
    fun elimination position equality =
      case reflexive_equality equality of
          SOME _ => SOME (DeleteReflexive position)
        | NONE =>
            if carries_meta equality then NONE
            else substitution_at position (orientation eliminable equality)
    fun meta_elimination position =
      substitution_at position o orientation eliminable
    fun admitted_at (DeleteReflexive _) = false
      | admitted_at (SubstituteAt {position, side}) =
          let
            val (left, right) = dest_eq (List.nth (asl, position - 1))
          in
            admitted (case side of
                          EliminateLeft => left
                        | EliminateRight => right)
          end
  in
    case first_position elimination asl of
        NONE =>
          Option.map (fn found => (found, true))
            (first_position meta_elimination asl)
      | SOME found => SOME (found, admitted_at found)
  end

fun single_child function_name [child] = child
  | single_child function_name _ =
      raise mk_HOL_ERR "clasetReplay" function_name
        "elimination did not produce one child"

fun single_theorem function_name [theorem] = theorem
  | single_theorem function_name _ =
      raise mk_HOL_ERR "clasetReplay" function_name
        "validation received the wrong number of theorems"

fun claset_hyp_subst_once (DeleteReflexive position) (asl, w) _ =
      let
        val equality = nth1 "CLASET_HYP_SUBST_TAC_AT" asl position
        val reflexive =
          case reflexive_equality equality of
              SOME term => term
            | NONE =>
                raise mk_HOL_ERR "clasetReplay" "CLASET_HYP_SUBST_TAC_AT"
                  "recorded assumption is not a reflexive equality"
        val child =
          (delete_nth "CLASET_HYP_SUBST_TAC_AT" asl position, w)
        fun validation theorems =
          Drule.PROVE_HYP (REFL reflexive)
            (single_theorem "CLASET_HYP_SUBST_TAC_AT" theorems)
      in
        ([child], validation)
      end
  | claset_hyp_subst_once (SubstituteAt {position, side}) (asl, w) ctxt =
      let
        val equality = nth1 "CLASET_HYP_SUBST_TAC_AT" asl position
        val equality_thm =
          case side of
              EliminateLeft => ASSUME equality
            | EliminateRight => SYM (ASSUME equality)
      in
        Tactic.SUBST_ALL_TAC equality_thm
          (delete_nth "CLASET_HYP_SUBST_TAC_AT" asl position, w) ctxt
      end

fun claset_hyp_subst_along function_name [] goal _ =
      ([goal], single_theorem function_name)
  | claset_hyp_subst_along function_name (elimination :: rest) goal ctxt =
      let
        val (children, validation) =
          claset_hyp_subst_once elimination goal ctxt
        val child = single_child function_name children
        val (goals, residual) =
          claset_hyp_subst_along function_name rest child ctxt
      in
        (goals, fn theorems => validation [residual theorems])
      end

fun CLASET_HYP_SUBST_TAC_AT eliminations goal ctxt =
  if List.null eliminations then
    raise mk_HOL_ERR "clasetReplay" "CLASET_HYP_SUBST_TAC_AT"
      "the recorded step eliminates nothing"
  else
    claset_hyp_subst_along "CLASET_HYP_SUBST_TAC_AT" eliminations goal ctxt

fun COMPUTE_CLASET_HYP_SUBST_TAC_IN ctxt store elsewhere goal =
  let
    fun saturate goal =
      case first_hyp_subst_elimination store elsewhere goal of
          NONE =>
            ({eliminations = [], unknowns_reach = false},
             ([goal], single_theorem "COMPUTE_CLASET_HYP_SUBST_TAC"))
        | SOME (elimination, reach) =>
            let
              val (children, validation) =
                claset_hyp_subst_once elimination goal ctxt
              val child =
                single_child "COMPUTE_CLASET_HYP_SUBST_TAC" children
              val ({eliminations, unknowns_reach}, (goals, residual)) =
                saturate child
            in
              ({eliminations = elimination :: eliminations,
                unknowns_reach = reach orelse unknowns_reach},
               (goals, fn theorems => validation [residual theorems]))
            end
  in
    case saturate goal of
        ({eliminations = [], ...}, _) =>
          raise mk_HOL_ERR "clasetReplay" "COMPUTE_CLASET_HYP_SUBST_TAC"
            "no substitutable equality"
      | computed => computed
  end

(* Blast records one equality substitution at a time.  Unlike the classical
   hyp-subst slot, affected assumptions are stably moved to the front. *)
fun eta_atom_conv tm =
  case total Drule.ETA_CONV tm of
      NONE => REFL tm
    | SOME theorem =>
        TRANS theorem (eta_atom_conv (rhs (concl theorem)))

(* The side a substitution eliminates is part of the recorded step, and is
   preferred here over the default left-first choice: an equality whose
   metavariable was instantiated after the step was recorded has two
   substitutable sides where it had one, and choosing afresh then reverses
   the substitution the rest of the script was recorded against.  It is a
   preference and not a constraint because the search sees a beta-reduced
   equality where the goal has a redex, so the recorded side can be
   unsubstitutable here -- and then the other side is the only choice. *)
fun blast_hyp_orientation_for recorded equality =
  let
    val equality_conversion =
      Conv.THENC
        (Conv.LAND_CONV eta_atom_conv,
         Conv.RAND_CONV eta_atom_conv) equality
    val contracted = rhs (concl equality_conversion)
    val contracted_thm = EQ_MP equality_conversion (ASSUME equality)
  in
    case total dest_eq contracted of
        NONE => NONE
      | SOME (left, right) =>
          let
            fun suitable variable other =
              is_var variable andalso
              not (clasetMeta.is_meta variable) andalso
              not (free_in variable other)
            fun first_suitable [] = NONE
              | first_suitable (EliminateLeft :: rest) =
                  if suitable left right then
                    SOME (EliminateLeft, left, right, contracted_thm)
                  else first_suitable rest
              | first_suitable (EliminateRight :: rest) =
                  if suitable right left then
                    SOME (EliminateRight, right, left, SYM contracted_thm)
                  else first_suitable rest
            fun preference NONE = [EliminateLeft, EliminateRight]
              | preference (SOME EliminateLeft) =
                  [EliminateLeft, EliminateRight]
              | preference (SOME EliminateRight) =
                  [EliminateRight, EliminateLeft]
          in
            first_suitable (preference recorded)
          end
  end

fun blast_reorder mask assumptions =
  let
    fun partition [] [] changed unchanged =
          List.revAppend (changed, List.rev unchanged)
      | partition (true :: flags) (tm :: terms) changed unchanged =
          partition flags terms (tm :: changed) unchanged
      | partition (false :: flags) (tm :: terms) changed unchanged =
          partition flags terms changed (tm :: unchanged)
      | partition _ _ _ _ =
          raise mk_HOL_ERR "clasetReplay" "BLAST_HYP_SUBST_TAC_AT"
            "recorded changed mask has the wrong length"
  in
    partition mask assumptions [] []
  end

fun blast_hyp_subst_tac_at position
    (recorded : {changed : bool list, side : hyp_subst_side} option)
    (asl, w) ctxt =
  let
    val equality = nth1 "BLAST_HYP_SUBST_TAC_AT" asl position
    val recorded_changed = Option.map #changed recorded
    val (side, old, replacement, equality_thm) =
      case blast_hyp_orientation_for (Option.map #side recorded) equality of
          SOME oriented => oriented
        | NONE =>
            raise mk_HOL_ERR "clasetReplay" "BLAST_HYP_SUBST_TAC_AT"
              "selected assumption is not a suitable equality"
    val remaining =
      delete_nth "BLAST_HYP_SUBST_TAC_AT" asl position
    val substituted = Term.subst [{redex = old, residue = replacement}]
    val substituted_remaining = map substituted remaining
    val changed_mask =
      case recorded_changed of
          NONE =>
            ListPair.map (fn (tm, tm') => not (aconv tm' tm))
              (remaining, substituted_remaining)
        | SOME mask => mask
    val reordered = blast_reorder changed_mask substituted_remaining
    val target = substituted w
    val (children, validation0) =
      Tactic.SUBST_ALL_TAC equality_thm (remaining, w) ctxt
    val _ =
      case children of
          [_] => ()
        | _ =>
            raise mk_HOL_ERR "clasetReplay" "BLAST_HYP_SUBST_TAC_AT"
              "substitution did not produce one child"

    (* SUBST_ALL_TAC's validation proves [w] itself. *)
    fun validation [child_thm] = validation0 [child_thm]
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" "BLAST_HYP_SUBST_TAC_AT"
            "validation received the wrong number of theorems"
  in
    ({changed = changed_mask, side = side},
     ([(reordered, target)], validation))
  end

fun BLAST_HYP_SUBST_TAC_AT {position, changed, side} goal ctxt =
  #2 (blast_hyp_subst_tac_at position
        (SOME {changed = changed, side = side}) goal ctxt)

fun COMPUTE_BLAST_HYP_SUBST_TAC_AT_IN ctxt position goal =
  blast_hyp_subst_tac_at position NONE goal ctxt

fun GEN_NAMED_TAC name (asl, w) ctxt =
  case total dest_forall w of
      SOME (bound, _) =>
        Tactic.X_GEN_TAC (mk_var (name, type_of bound)) (asl, w) ctxt
    | NONE =>
        (case eta_forall_predicate w of
             NONE =>
               raise mk_HOL_ERR "clasetReplay" "GEN_NAMED_TAC"
                 "goal is not universally quantified"
           | SOME (bound, predicate) =>
               let
                 val variable = mk_var (name, type_of bound)
                 val child = (asl, mk_comb (predicate, variable))

                 fun validation [child_thm] =
                       Conv.CONV_RULE
                         (Conv.RAND_CONV Drule.ETA_CONV)
                         (GEN variable child_thm)
                   | validation _ =
                       raise mk_HOL_ERR "clasetReplay" "GEN_NAMED_TAC"
                         "validation received the wrong number of theorems"
               in
                 ([child], validation)
               end)

(* src/HOL/Product_Type.thy:518 @ Isabelle2025-2 installs [split_all_tac]
   as a safe claset wrapper, so a parameter of product type is replaced by
   one parameter per component before any safe rule is tried.  HOL4 has no
   meta-quantifier: the parameter is a leading universal, and the same step
   is [FORALL_PROD] applied to the quantifier rather than to every subterm
   of the goal. *)
local
  fun split_conv term =
    if is_forall term then
      Conv.THENC
        (Conv.REPEATC (Conv.HO_REWR_CONV pairTheory.FORALL_PROD),
         Conv.TRY_CONV (Conv.BINDER_CONV split_conv))
        term
    else Conv.ALL_CONV term
in
  val SPLIT_PAIRED_TAC = Tactic.CONV_TAC (Conv.CHANGED_CONV split_conv)
end

(* src/HOL/Product_Type.thy:659 @ Isabelle2025-2 installs [split_conv_tac]
   as a safe claset wrapper too: where a tupled abstraction is applied to a
   pair, in an assumption or the conclusion, the subgoal is simplified
   with [case_prod_conv] before any safe rule is tried.  [FST] and [SND]
   are reduced with it, since an unknown they are applied to may be bound
   to a pair. *)
fun has_split_redex term =
  case dest_term term of
      COMB (function, argument) =>
        (pairSyntax.is_pair argument andalso
         isSome (clasetNet.read_pair term)) orelse
        has_split_redex function orelse has_split_redex argument
    | LAMB (_, body) => has_split_redex body
    | _ => false

fun SPLIT_CONV_EXCEPT_TAC left goal ctxt =
  let
    fun reduction position =
      if Lib.mem position left then Conv.ALL_CONV else clasetRules.paired_conv
    fun reduced index = Conv.CONV_RULE (reduction (index + 1))
  in
    clasetNorm.aligned_result
      (Tactical.THEN
         (Tactical.POP_ASSUM_LIST
            (fn assumptions =>
               Tactical.MAP_EVERY Tactic.ASSUME_TAC
                 (List.rev (Lib.mapi reduced assumptions))),
          Tactic.CONV_TAC (reduction 0)) goal ctxt)
  end

val SPLIT_CONV_TAC = SPLIT_CONV_EXCEPT_TAC []

(* The parameter case of the same step.  A product parameter reaches a
   subgoal already stripped -- a rule's own bound variable becomes an
   eigenvariable, never a universal the goal still carries -- so the
   split is a case analysis on the parameter, and it has to reach the
   assumptions it was stripped alongside. *)
fun SPLIT_PAIRED_VAR_TAC {variable, left, right} (goal as (asl, w)) ctxt =
  let
    val target =
      case List.find (fn free => fst (dest_var free) = variable)
        (free_varsl (w :: asl))
      of
          SOME free => free
        | NONE =>
            raise mk_HOL_ERR "clasetReplay" "SPLIT_PAIRED_VAR_TAC"
              "the parameter is not free in the goal"
    val (first_type, second_type) = pairSyntax.dest_prod (type_of target)
  in
    Thm_cont.X_CHOOSE_THEN (mk_var (left, first_type))
      (Thm_cont.X_CHOOSE_THEN (mk_var (right, second_type))
        Tactic.SUBST_ALL_TAC)
      (Drule.ISPEC target pairTheory.ABS_PAIR_THM) goal
      ctxt
  end

val GOAL_NEGATION_TAC = Tactic.CCONTR_TAC

fun SWAPPED_BUILTIN_TAC _ pos (asl, w) _ =
  let
    val negative = nth1 "SWAPPED_BUILTIN_TAC" asl pos
    val positive = dest_neg negative
    val child_asl =
      mk_neg w :: delete_nth "SWAPPED_BUILTIN_TAC" asl pos
    val child = (child_asl, positive)

    fun validation [positive_thm] =
          let
            val negative_thm = ASSUME negative
            val false_thm = MP (NOT_ELIM negative_thm) positive_thm
          in
            CCONTR w false_thm
          end
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" "SWAPPED_BUILTIN_TAC"
            "validation received the wrong number of theorems"
  in
    ([child], validation)
  end

fun NORMALIZED_SWAPPED_BUILTIN_TAC _ pos (asl, w) _ =
  let
    fun normalize tm = rhs (concl (normalize_conv tm))

    fun prove_normalized asm = EQ_MP (normalize_conv asm) (ASSUME asm)

    val negative0 = nth1 "SWAPPED_BUILTIN_TAC" asl pos
    val negative = normalize negative0
    val positive = dest_neg negative
    val target = normalize w
    val remaining0 = delete_nth "SWAPPED_BUILTIN_TAC" asl pos
    val remaining = map normalize remaining0
    val child = (mk_neg target :: remaining, positive)

    fun validation [positive_thm] =
          let
            val restored =
              List.foldl
                (fn (original, theorem) =>
                  Drule.PROVE_HYP (prove_normalized original) theorem)
                positive_thm remaining0
            val negative_thm = prove_normalized negative0
            val false_thm = MP (NOT_ELIM negative_thm) restored
            val result = CCONTR target false_thm
            val target_equality = normalize_conv w
          in
            EQ_MP (SYM target_equality) result
          end
      | validation _ =
          raise mk_HOL_ERR "clasetReplay" "SWAPPED_BUILTIN_TAC"
            "validation received the wrong number of theorems"
  in
    ([child], validation)
  end

fun MOVE_ASSUMPTION_TO_BACK_TAC pos (asl, w) _ =
  let
    val selected = nth1 "MOVE_ASSUMPTION_TO_BACK_TAC" asl pos
    val rest = delete_nth "MOVE_ASSUMPTION_TO_BACK_TAC" asl pos
    fun validation [theorem] = theorem
      | validation _ =
          raise mk_HOL_ERR "clasetReplay"
            "MOVE_ASSUMPTION_TO_BACK_TAC"
            "validation received the wrong number of theorems"
  in
    ([(rest @ [selected], w)], validation)
  end

(* Rule replay can introduce alpha-renamed eigenvariables in a different
   positional order from search.  Keep the recorded position when possible,
   but recover by the semantic closing condition if that position drifted. *)
fun assumption_action pos store (asl, w) =
  let
    val selected = nth1 "ASSUMPTION_TAC" asl pos
    val close = total (fn asm => assumption_thm store asm w)
    val theorem =
      case close selected of
          SOME theorem => theorem
        | NONE =>
            (case Lib.get_first close asl of
                 SOME theorem => theorem
               | NONE =>
                   raise mk_HOL_ERR "clasetReplay" "ASSUMPTION_TAC"
                     "no assumption closes the replay goal")
  in
    fn _ => ([], assumption_validation (fn () => theorem))
  end

(* Exact reconstruction must reject a stale occurrence selector. *)
fun strict_assumption_action pos store goal =
  ASSUMPTION_TAC store pos goal
fun contradiction_action positions store =
  CONTRADICTION_TAC store positions
fun mp_action positions store = MP_TAC store positions
fun rule_action make store = RULE_TAC (make store)
fun forward_rule_action make store =
  FORWARD_RULE_TAC (make store)
fun claset_hyp_subst_action_at eliminations _ =
  CLASET_HYP_SUBST_TAC_AT eliminations
fun blast_hyp_subst_action_at fields _ =
  BLAST_HYP_SUBST_TAC_AT fields
val disch_action = fn _ => Tactic.DISCH_TAC
fun gen_action name _ = GEN_NAMED_TAC name
val split_paired_action = fn _ => SPLIT_PAIRED_TAC
fun split_conv_action left _ = SPLIT_CONV_EXCEPT_TAC left
val split_unknown_action = fn _ => Tactical.ALL_TAC
fun split_paired_var_action names _ = SPLIT_PAIRED_VAR_TAC names
fun swapped_builtin_action pos store =
  NORMALIZED_SWAPPED_BUILTIN_TAC store pos

(* A goal an opaque result leaves, assumed for every value of the
   variables. *)
fun package_term variables (asl, w) =
  boolSyntax.list_mk_forall
    (variables, List.foldr boolSyntax.mk_imp w asl)

fun assume_package variables (child as (asl, _)) =
  List.foldl (fn (asm, theorem) => MP theorem (ASSUME asm))
    (Drule.SPECL variables (ASSUME (package_term variables child))) asl

fun accepts variables (goals, validation) =
  Lib.can validation (map (assume_package variables) goals)

(* Opaque wrapper results mention the marked frees visible when the wrapper
   ran.  Replay may have grounded only some of them, so apply every binding
   the covering store already has to both the children and a theorem schema
   for the validation.  The schema makes instantiation happen before the
   opaque closure consumes the replayed child theorems.  It assumes each
   child for every value of the variables the wrapper introduced, as the
   validation may discharge them.  These are the variables not in
   [recorded], the goal the wrapper was given, but for those that the
   hypotheses of the invocation's theorems fix: [clasetGoal.unrender]
   keeps them too, and a child's theorem may hold only for them.  The
   children are handed out in normal form, where the schema assumes them
   as the wrapper spelt them, [?x. P x] for [$? P], so a child's theorem
   may have to be restated before it is of use. *)
fun grounded_fixed_action ctxt (recorded_asl, recorded_w)
      (goals, validation) store =
  let
    val given =
      FVLset
        (recorded_w ::
         Context.Data.get clasetLib.assumed_hypotheses ctxt @ recorded_asl)
    fun introduced (child_asl, child_w) =
      List.filter (fn variable => not (HOLset.member (given, variable)))
        (free_varsl (child_w :: child_asl))
    fun ground_goal (child_asl, child_w) =
      (map (clasetMeta.norm store) child_asl,
       clasetMeta.norm store child_w)

    val validation_schema =
      validation
        (map (fn child => assume_package (introduced child) child) goals)
    val grounded_schema =
      clasetMeta.instantiate_thm store validation_schema
    val assumptions = hypset grounded_schema
    fun assumed child =
      concl (clasetMeta.instantiate_thm store
               (ASSUME (package_term (introduced child) child)))
    val grounded_goals = map ground_goal goals

    fun ground_validation theorems =
      let
        fun package_theorem ((child, (child_asl, _)), theorem) =
          GENL (map (clasetMeta.norm store) (introduced child))
            (List.foldr (fn (asm, result) => DISCH asm result)
               theorem child_asl)
        fun discharge (child, theorem, result) =
          Drule.PROVE_HYP
            (if HOLset.member (assumptions, concl theorem) then theorem
             else clasetNorm.align_conclusion (assumed child) theorem)
            result
        val packaged =
          ListPair.map package_theorem
            (ListPair.zip (goals, grounded_goals), theorems)
      in
        ListPair.foldl discharge grounded_schema (goals, packaged)
      end
  in
    (grounded_goals, ground_validation)
  end

fun fixed_action_on recorded result store current ctxt =
  if boolSyntax.goal_eq recorded current then result
  else grounded_fixed_action ctxt recorded result store

fun empty count =
  if count < 0 then
    raise mk_HOL_ERR "clasetReplay" "empty" "negative root count"
  else
    Script {records = [], length = 0, open_goals = count}

fun count_open [] count = count
  | count_open (NONE :: rest) count = count_open rest (count + 1)
  | count_open (SOME child :: rest) count =
      count_open rest (count_open (children_of child) count)

fun append (Script {records, length, open_goals}) record =
  let
    val target = target_of record
  in
    if target < 1 orelse target > open_goals then
      raise mk_HOL_ERR "clasetReplay" "append"
        "the target does not identify an open goal"
    else
      Script
        {records = record :: records, length = length + 1,
         open_goals = count_open (children_of record) (open_goals - 1)}
  end

(* Undo the frontier changes in reverse record order. At each recorded
   target, the following slots are the finished subtrees (or open goals)
   for the record's holes in depth-first order. Prefilled children keep
   their shape and consume slots only for their own holes. *)
fun materialize (Script {records, open_goals, ...}) =
  let
    fun graft (record as StepRecord {children = [], ...}) frontier =
          (record, frontier)
      | graft (StepRecord
                 {kind, target, created, validation, action, children})
            frontier =
          let
            val (children', rest) = fill children frontier []
          in
            (StepRecord
               {kind = kind, target = target, created = created,
                validation = validation, action = action, children = children'},
             rest)
          end
    and fill [] frontier acc = (List.rev acc, frontier)
      | fill (NONE :: children) (next :: frontier) acc =
          fill children frontier (next :: acc)
      | fill (NONE :: _) [] _ = raise Fail "missing replay frontier slot"
      | fill (SOME child :: children) frontier acc =
          let
            val (child', rest) = graft child frontier
          in
            fill children rest (SOME child' :: acc)
          end
    fun install (record, frontier) =
      let
        fun at 1 slots =
              let val (tree, rest) = graft record slots in SOME tree :: rest end
          | at n (slot :: slots) = slot :: at (n - 1) slots
          | at _ [] = raise Fail "invalid replay frontier target"
      in
        at (target_of record) frontier
      end
  in
    List.foldl install (List.tabulate (open_goals, fn _ => NONE)) records
  end

fun script_length (Script {length, ...}) = length

fun variant_name Plain = "plain"
  | variant_name Swapped = "swapped"
  | variant_name Duplicate = "duplicate"
  | variant_name MakeElim = "make-elim"

fun kind_name (Assumption pos) = "assumption " ^ Int.toString pos
  | kind_name (Contradiction (left, right)) =
      "contradiction " ^ Int.toString left ^ "," ^ Int.toString right
  | kind_name (ModusPonens _) = "mp"
  | kind_name (RuleApplication {variant, elim, ...}) =
      "rule(" ^ variant_name variant ^
      (if elim then ",elim)" else ",intro)")
  | kind_name Disch = "DISCH"
  | kind_name Gen = "GEN"
  | kind_name SplitPaired = "split-paired"
  | kind_name SplitConv = "split-conv"
  | kind_name SplitUnknown = "split-unknown"
  | kind_name HypSubst = "hyp-subst"
  | kind_name (SwappedBuiltin pos) =
      "swapped-builtin " ^ Int.toString pos
  | kind_name Wrapper = "wrapper"

fun lines_of_record indent (StepRecord {kind, target, children, ...}) =
  let
    val line = indent ^ Int.toString target ^ ": " ^ kind_name kind
    val child_lines =
      List.concat
        (map
          (fn NONE => [indent ^ "  open"]
            | SOME child => lines_of_record (indent ^ "  ") child)
          children)
  in
    line :: child_lines
  end

fun to_string script =
  String.concatWith "\n"
    (List.concat
      (map
        (fn NONE => ["open"]
          | SOME record => lines_of_record "" record)
        (materialize script)))

fun ground store script =
  Grounded {store = clasetMeta.ground store, script = script}

exception ReplayError of step_record * goal * string

fun split_lengths [] theorems =
      if List.null theorems then []
      else raise Fail "extra replay theorems"
  | split_lengths (count :: counts) theorems =
      let
        val prefix = List.take (theorems, count)
        val suffix = List.drop (theorems, count)
      in
        prefix :: split_lengths counts suffix
      end

fun replay_option _ _ _ NONE goal = ([goal], fn [th] => th | _ =>
      raise mk_HOL_ERR "clasetReplay" "replay"
        "open-goal validation arity")
  | replay_option ctxt context store (SOME record) goal =
      let
        (* A step proves the goal in the spelling the engine recorded it
           in, and replay runs it against the goal as the caller posed
           one: the two spell a binder or a redex differently wherever
           the entry reduced the caller's terms.  The step's proof is
           restated in the replay goal's own spelling before its validity
           is judged, as [clasetStep.aligned_result] restates a child's.
           A step is valid in the context of the goal the caller posed:
           its proof may keep a hypothesis that goal assumes. *)
        val (asl, w) = goal
        val within = (asl @ context, w)
        fun aligned_action current =
          let
            val (children, validation) =
              action_of record store goal current
          in
            (children,
             fn theorems =>
               clasetNorm.align_goal within (validation theorems))
          end
        val (children, parent_validation) =
          Tactical.VALID (fn _ => aligned_action) within ctxt
          handle Portable.Interrupt => raise Portable.Interrupt
               | searchBudget.LimitReached info =>
                   raise searchBudget.LimitReached info
               | error =>
                   raise ReplayError
                     (record, goal, Feedback.exn_to_string error)
        val subtrees = children_of record
        val _ =
          if length children = length subtrees then ()
          else
            raise ReplayError
              (record, goal, "recorded and emitted child arities differ")
        val replayed =
          ListPair.map
            (fn (subtree, child) =>
              replay_option ctxt context store subtree child)
            (subtrees, children)
        val residuals = List.concat (map #1 replayed)
        val counts = map (length o #1) replayed
        val validations = map #2 replayed

        fun validation theorems =
          let
            val groups = split_lengths counts theorems
            val child_theorems =
              ListPair.map (fn (validate, group) => validate group)
                (validations, groups)
          in
            parent_validation child_theorems
          end
      in
        (residuals, validation)
      end

fun replay_roots _ _ _ [] [] = ([], fn [] => [] | _ =>
      raise mk_HOL_ERR "clasetReplay" "replay_roots"
        "root validation arity")
  | replay_roots ctxt context store (root :: roots) (goal :: goals) =
      let
        val (first_goals, first_validation) =
          replay_option ctxt context store root goal
        val (rest_goals, rest_validation) =
          replay_roots ctxt context store roots goals
        val first_count = length first_goals
        fun validation theorems =
          let
            val first = List.take (theorems, first_count)
            val rest = List.drop (theorems, first_count)
          in
            first_validation first :: rest_validation rest
          end
      in
        (first_goals @ rest_goals, validation)
      end
  | replay_roots _ _ _ _ _ =
      raise mk_HOL_ERR "clasetReplay" "replay_roots"
        "script root count does not match the input"

fun replay_in ctxt
      (Grounded {store, script}) goal =
  let
    val (goals, validate_roots) =
      replay_roots ctxt
        (#1 goal @ Context.Data.get clasetLib.assumed_hypotheses ctxt)
        store (materialize script) [goal]
    fun validation theorems =
      case validate_roots theorems of
          [theorem] => theorem
        | _ =>
            raise mk_HOL_ERR "clasetReplay" "replay"
              "single-goal replay produced several root theorems"
  in
    Replayed (goals, validation)
  end
  handle ReplayError (record, bad_goal, message) =>
    ReplayFailed
      (ReplayFailure
        {goal = bad_goal, step = SOME (kind_of record),
         message = message, script = to_string script})
       | Portable.Interrupt => raise Portable.Interrupt
       | searchBudget.LimitReached info =>
           raise searchBudget.LimitReached info
       | error =>
           ReplayFailed
             (ReplayFailure
               {goal = goal, step = NONE,
                message = Feedback.exn_to_string error,
                script = to_string script})

fun goal_string (asl, w) =
  let
    val assumptions =
      String.concatWith ", " (map Parse.term_to_string asl)
  in
    "[" ^ assumptions ^ "] ?- " ^ Parse.term_to_string w
  end

fun REPLAY_TAC grounded goal ctxt =
  case replay_in ctxt grounded goal of
      Replayed result => result
    | ReplayFailed
        (ReplayFailure {goal = bad_goal, step, message, script}) =>
        let
          val step_text =
            case step of NONE => "<script>" | SOME kind => kind_name kind
          val diagnostic =
            "Replay failed at " ^ step_text ^ " on " ^
            goal_string bad_goal ^ ": " ^ message
          val _ = traceUtil.trace (traceUtil.level_of tracer ctxt) 1
            (fn () => diagnostic ^ "\nReplay script:\n" ^ script)
        in
          raise mk_HOL_ERR "clasetReplay" "REPLAY_TAC" diagnostic
        end

val length = script_length

end
