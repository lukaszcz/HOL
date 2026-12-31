structure clasetRules :> clasetRules =
struct

open HolKernel boolSyntax

type term = Term.term
type thm = Thm.thm
type thname = KernelSig.kernelname

datatype rulekind = Intro | Elim | Dest | Forward | Norm
type rulespec = {kind : rulekind, safe : bool, prio : int option}
type tag = {weight : int, subgoals : int, index : int}
type brl = bool * thm
type rl = thm * thm option
type opened = {rule : thm, dup_rule : thm, variables : int}
type info =
  {rl : rl, dup_rl : rl, postponed : int list, opened : opened option}
type decl =
  {name : string, spec : rulespec, tag : tag, info : info, orig : thm}

type canonical =
  {thm : thm, patvars : term HOLset.set, prems : term list, concl : term}

datatype spine_exemption = ExemptNone | ExemptFirst | ExemptLast

fun exemption_of (Intro | Norm) = ExemptNone
  | exemption_of (Elim | Dest) = ExemptFirst
  | exemption_of Forward = ExemptLast

fun next_exemption ExemptFirst = ExemptNone
  | next_exemption exemption = exemption

fun premise_exempt ExemptFirst _ = true
  | premise_exempt ExemptLast rest = not (is_imp_only rest)
  | premise_exempt ExemptNone _ = false

(* Keep explicit negations opaque: dest_imp also treats ~P as P ==> F. *)
fun undisch th =
  MP th (ASSUME (fst (dest_imp_only (concl th))))

(* Intro and Norm curry every premise, Elim and Dest preserve the first
   (major) premise, and Forward preserves the last.  Keeping that choice as
   data avoids a new copy of the traversal for every rule kind. *)
fun curry_spine checkpoint exemption th =
  (checkpoint ();
   case total dest_imp_only (concl th) of
       NONE => th
     | SOME (prem, rest) =>
         if premise_exempt exemption rest then
           (case exemption of
                ExemptLast => th
              | _ =>
                  DISCH prem
                    (curry_spine checkpoint (next_exemption exemption)
                       (undisch th)))
         else if is_conj prem then
           let
             val (left, right) = dest_conj prem
             val curry =
               SYM (Drule.SPECL [left, right, rest]
                      boolTheory.AND_IMP_INTRO)
           in
             curry_spine checkpoint exemption (EQ_MP curry th)
           end
         else
           DISCH prem
             (curry_spine checkpoint (next_exemption exemption)
                (undisch th)))

fun has_canonical_premises checkpoint exemption tm =
  (checkpoint ();
   case total dest_imp_only tm of
       NONE => true
     | SOME (prem, rest) =>
         (premise_exempt exemption rest orelse not (is_conj prem)) andalso
         has_canonical_premises checkpoint (next_exemption exemption) rest)

fun is_canonical checkpoint exemption th =
  let
    val _ = checkpoint ()
    val (_, body) = strip_forall (concl th)
  in
    has_canonical_premises checkpoint exemption body
  end

(* A quantified variable may also occur free in a theorem hypothesis (the
   quantifier then shadows that free variable in the conclusion).  Such a
   theorem is valid, but specializing and later generalizing with the
   stripped binder itself would make GEN reject the free hypothesis. *)
fun variants checkpoint _ [] = []
  | variants checkpoint avoid (v :: vs) =
      let
        val _ = checkpoint ()
        val v' = variant avoid v
      in
        v' :: variants checkpoint (v' :: avoid) vs
      end

fun fresh_forall_vars_with checkpoint _ [] = (checkpoint (); [])
  | fresh_forall_vars_with checkpoint th vars =
      (checkpoint (); variants checkpoint (free_varsl (hyp th)) vars)

(* Isabelle stores a rule's parameters as schematic variables; HOL4 states
   them free, and a free variable is universally quantifiable whenever no
   hypothesis pins it.  [form_of] draws its pattern variables from the outer
   binders alone, so a parameter left free is rigid: the rule then matches
   nothing but a goal spelling that parameter by the same name.  Bind them. *)
fun generalise_parameters checkpoint th =
  let
    val _ = checkpoint ()
    (* Preserve the order of the genuine free variables without opening
       the outer binders and filtering those variables back out. *)
    val rigid =
      case free_vars (concl th) of
          [] => []
        | variables =>
            let val pinned = hyp_frees th
            in
              List.filter (fn v => not (HOLset.member (pinned, v))) variables
            end
    val _ = checkpoint ()
  in
    if List.null rigid then th else GENL rigid th
  end

(* Isabelle stores a rule in hhf normal form: its parameters are bound
   outermost and its premises lead to the formula it proves, which is the
   rule's index.  HOL4 states a theorem with [!] and [==>] at any depth --
   [CARD_SUBSET] is [!s. FINITE s ==> !t. t SUBSET s ==> CARD t <= CARD s]
   -- and read as an introduction rule its index is then a universal
   formula, which the atomic goal the rule exists to close never meets.
   A binder that a further premise follows is a parameter of the rule, and
   binding it outermost is the same rule: no earlier premise mentions it.
   A binder with nothing but the conclusion in its scope is the
   conclusion's own, as it is in Isabelle's rule for an equivalence with a
   quantified side ([OPTION_ALL_NOT_SOME]), and stays: a safe rule must be
   invertible, and [x = NONE ==> x <> SOME y] is not. *)

(* Keep explicit negations opaque, as [undisch] does. *)
fun undisch_spine checkpoint th =
  (checkpoint ();
   case total dest_imp_only (concl th) of
       NONE => ([], th)
     | SOME (prem, _) =>
         let val (rest, core) = undisch_spine checkpoint (undisch th)
         in (prem :: rest, core) end)

fun binds_premise tm = is_imp_only (snd (strip_forall tm))

(* [th] carries no outer binder; the result is the same rule with its
   conclusion binders specialized -- every one, or with [every] false only
   those a further premise follows -- and the variables it took. *)
fun atomise_body checkpoint every th taken =
  let
    val (prems, core) = undisch_spine checkpoint th
    val tm = concl core
  in
    if not (is_forall tm) orelse not (every orelse binds_premise tm) then
      (th, List.rev taken)
    else
      let
        val (bound, _) = strip_forall tm
        val fresh =
          variants checkpoint (free_varsl (concl th :: hyp th) @ taken) bound
        val atom = Drule.SPECL fresh core
        val restored =
          List.foldr (fn (prem, th') => DISCH prem th') atom prems
      in
        atomise_body checkpoint every restored (List.rev fresh @ taken)
      end
  end

fun atomise_conclusion_with checkpoint th =
  let
    val _ = checkpoint ()
    val (vars, _) = strip_forall (concl th)
    val vars' = fresh_forall_vars_with checkpoint th vars
    val (atomised, subjects) =
      atomise_body checkpoint true (Drule.SPECL vars' th) []
    val _ = checkpoint ()
  in
    GENL (vars' @ subjects) atomised
  end

(* An introduction rule is read in hhf unless the conclusion the lifting
   uncovers is headed by one of the rule's own variables.  As an index such
   a conclusion matches every goal: it is that of an induction or
   exhaustion rule, which Isabelle keeps out of its claset and passes per
   call.  Those keep the binder, and a caller that knows a theorem stands
   for such an Isabelle rule asks for [atomise_conclusion] by name. *)
fun lifts_conclusion checkpoint th =
  let
    fun walk nested bound tm =
      (checkpoint ();
       case total dest_imp_only tm of
           SOME (_, rest) => walk nested bound rest
         | NONE =>
             if is_forall tm andalso binds_premise tm then
               let val (vars, body) = strip_forall tm
               in walk true (vars @ bound) body end
             else
               nested andalso
               not (tmem (fst (strip_comb tm)) bound))
    val (vars, body) = strip_forall (concl th)
  in
    walk false vars body
  end

fun canonical_rule_with checkpoint exemption hhf th0 =
  let
    val th = generalise_parameters checkpoint th0
    val lifted = hhf andalso lifts_conclusion checkpoint th
  in
    if not lifted andalso is_canonical checkpoint exemption th then th
    else
      let
        val _ = checkpoint ()
        val (vars, _) = strip_forall (concl th)
        val vars' = fresh_forall_vars_with checkpoint th vars
        val _ = checkpoint ()
        val body = Drule.SPECL vars' th
        val (body', subjects) =
          if lifted then atomise_body checkpoint false body []
          else (body, [])
        val body'' = curry_spine checkpoint exemption body'
        val _ = checkpoint ()
      in
        GENL (vars' @ subjects) body''
      end
  end

val no_checkpoint = listUtil.no_checkpoint

(* A rule's stored form is taken once, when it is declared, and every later
   reading of a stored rule keeps it as it is.  Only an unsafe introduction
   rule is read in hhf: a safe one is invertible in the form it is stated
   in, as [x <= x ==> !y. EVEN y ==> dd x y] is on [!y. EVEN y ==> dd x y],
   and lifted it would apply to every [dd x y] and ask for [EVEN y].
   Isabelle's hhf is meta-level and never lifts an object-level binder, so
   its safe rules keep theirs too. *)
fun canonical_rule_of_with checkpoint kind =
  canonical_rule_with checkpoint (exemption_of kind) false

fun declared_rule_of ({kind, safe, ...} : rulespec) =
  canonical_rule_with no_checkpoint (exemption_of kind)
    (kind = Intro andalso not safe)

fun form_of checkpoint th' =
  let
    val _ = checkpoint ()
    val (vars, body) = strip_forall (concl th')
    val _ = checkpoint ()
    val (prems, cncl) = strip_imp_only body
    val _ = checkpoint ()
  in
    {thm = th', patvars = HOLset.fromList Term.compare vars,
     prems = prems, concl = cncl}
  end

fun canonical_form_of_measured checkpoint kind th =
  form_of checkpoint (canonical_rule_of_with checkpoint kind th)

fun fresh_forall_vars th vars =
  fresh_forall_vars_with no_checkpoint th vars

val atomise_conclusion = atomise_conclusion_with no_checkpoint

(* The form a rule's identity is keyed on: the hhf reading of an
   introduction rule, which is the same whether a declaration stored the
   rule lifted or as stated. *)
val canonical_rule =
  canonical_rule_with no_checkpoint (exemption_of Intro) true

fun canonical_rule_of kind = canonical_rule_of_with no_checkpoint kind

fun canonical_form_of kind th =
  canonical_form_of_measured no_checkpoint kind th

fun kind_name Intro = "introduction"
  | kind_name Elim = "elimination"
  | kind_name Dest = "destruction"
  | kind_name Forward = "forward"
  | kind_name Norm = "normalisation"

fun illformed_rule fname kind =
  raise mk_HOL_ERR "clasetRules" fname
    ("Ill-formed " ^ kind_name kind ^ " rule")

fun rule_index_of (Intro | Norm) (form : canonical) = #concl form
  | rule_index_of (kind as (Elim | Dest)) form =
      (case #prems form of
          prem :: _ => prem
        | [] => illformed_rule "rule_index" kind)
  | rule_index_of (kind as Forward) form =
      (case #prems form of
          [] => illformed_rule "rule_index" kind
        | prems => List.last prems)

(* The derived rules below operate on this outer spine only.  In
   particular, a premise such as !x. P x ==> q is always one premise. *)
fun rule_spine_with canonicalize th =
  let
    val th' = canonicalize th
    val (vars, _) = strip_forall (concl th')
    val vars' = fresh_forall_vars th' vars
    val core = Drule.SPECL vars' th'
    val (prems, cncl) = strip_imp_only (concl core)
  in
    {thm = th', vars = vars', core = core, prems = prems, concl = cncl}
  end

val rule_spine = rule_spine_with (canonical_rule_of Intro)
val elim_rule_spine = rule_spine_with (canonical_rule_of Elim)

fun apply_assumed th prems = Drule.LIST_MP (map ASSUME prems) th

fun apply_thms th prems = Drule.LIST_MP prems th

fun discharge_prems prems th = Lib.itlist DISCH prems th

fun finish_rule vars extras prems th =
  GENL (vars @ extras) (discharge_prems prems th)

fun fresh_bool th =
  variant (free_varsl (concl th :: hyp th)) (mk_var ("r", bool))

fun false_of not_tm tm_th = MP (NOT_ELIM not_tm) tm_th

fun MAKE_ELIM_RULE th =
  let
    val {vars, core, prems, concl, ...} = elim_rule_spine th
    val r = fresh_bool core
    val br = mk_imp (concl, r)
    val bth = apply_assumed core prems
    val rth = MP (ASSUME br) bth
  in
    finish_rule vars [r] (prems @ [br]) rth
  end

fun CLASSICAL_RULE th =
  let
    val {thm, vars, core, prems, concl, ...} = elim_rule_spine th
  in
    case prems of
        [] => illformed_rule "CLASSICAL_RULE" Elim
      | major :: rest =>
          if not (is_var concl) then thm
          else
            let
              (* A premise's conclusion sits under its parameters as well
                 as under its own antecedents, and the negation adds
                 nothing to a premise that already concludes the rule's
                 conclusion or already assumes it. *)
              val negation = mk_neg concl
              fun strip_assums tm =
                case total dest_forall tm of
                    SOME (_, body) => strip_assums body
                  | NONE =>
                      (case total dest_imp_only tm of
                           SOME (antecedent, body) =>
                             let val (hyps, cncl) = strip_assums body
                             in (antecedent :: hyps, cncl) end
                         | NONE => ([], tm))
              fun needs_repair prem =
                let
                  val (hyps, cncl) = strip_assums prem
                in
                  not (Term.aconv cncl concl) andalso
                  not (tmem negation hyps)
                end
              val repairs = map needs_repair rest
              fun repair (prem, true) = mk_imp (mk_neg concl, prem)
                | repair (prem, false) = prem
              val rest' = ListPair.map repair (rest, repairs)
            in
              if not (List.exists (fn b => b) repairs) then thm
              else
                let
                  val hmajor = ASSUME major
                  val hprems = map ASSUME rest'
                  fun old_prem (h, true) = MP h (ASSUME (mk_neg concl))
                    | old_prem (h, false) = h
                  val negative' =
                    apply_thms core
                      (hmajor ::
                       ListPair.map old_prem (hprems, repairs))
                  val body =
                    DISJ_CASES (SPEC concl boolTheory.EXCLUDED_MIDDLE)
                      (ASSUME concl) negative'
                in
                  finish_rule vars [] (major :: rest') body
                end
            end
  end

fun patvars vars = HOLset.fromList Term.compare vars

fun rigid_frees pat vars =
  HOLset.fromList Term.compare
    (List.filter (fn v => not (HOLset.member (vars, v))) (free_vars pat))

fun is_instance pat vars tm =
  can (Term.raw_match [] (rigid_frees pat vars) pat tm) ([], [])

fun negation_headed tm =
  is_neg tm orelse
  (case total dest_imp tm of
       SOME (_, rhs) => Term.aconv rhs F
     | NONE => false)

fun is_negation_intro prems concl =
  case total dest_neg concl of
      NONE => false
    | SOME body =>
        List.exists (fn prem => aconv prem (mk_imp (body, F))) prems

fun SWAP_INTRO_RULE th =
  let
    val {vars, core, prems, concl, ...} = rule_spine th
    val not_concl = mk_neg concl
  in
    if not (is_negation_intro prems concl) andalso
       (negation_headed concl orelse
        is_instance concl (patvars vars) not_concl)
    then NONE
    else
      let
        val r = fresh_bool core
        val not_r = mk_neg r
        val lifted = map (fn prem => mk_imp (not_r, prem)) prems
        val hnot_concl = ASSUME not_concl
        val hprems = map ASSUME lifted
        val args = map (fn h => MP h (ASSUME not_r)) hprems
        val cth = apply_thms core args
        val body = CCONTR r (false_of hnot_concl cth)
      in
        SOME (finish_rule vars [r] (not_concl :: lifted) body)
      end
  end

fun DUP_INTRO_RULE th =
  let
    val {vars, core, prems, concl, ...} = rule_spine th
    val not_concl = mk_neg concl
    val lifted = map (fn prem => mk_imp (not_concl, prem)) prems
    val hprems = map ASSUME lifted
    val args = map (fn h => MP h (ASSUME not_concl)) hprems
    val cth = apply_thms core args
    val body = CCONTR concl (false_of (ASSUME not_concl) cth)
  in
    finish_rule vars [] lifted body
  end

fun DUP_ELIM_RULE th =
  let
    val {thm, vars, core, prems, ...} = elim_rule_spine th
  in
    case prems of
        [] => illformed_rule "DUP_ELIM_RULE" Elim
      | major :: rest =>
          let
            val lifted = map (fn prem => mk_imp (major, prem)) rest
            val hmajor = ASSUME major
            val hprems = map ASSUME lifted
            val args = map (fn h => MP h hmajor) hprems
            val body = apply_thms core (hmajor :: args)
          in
            finish_rule vars [] (major :: lifted) body
          end
  end

(* HOL goals cons each newly discharged hypothesis.  Put the duplicate at
   the inner end of the prefix an engine discharges -- a minor premise's
   outer !-prefix, then the implication chain below it -- so that it is
   first in the resulting assumption list, as required by blast's reverse
   duplication rule.  A quantifier under that chain opens a premise the
   engine leaves standing in the conclusion, so the duplicate stops above
   it rather than descending out of the assumptions altogether. *)
fun rev_dup_imp major prem =
  case total dest_imp_only prem of
      SOME (ante, rest) => mk_imp (ante, rev_dup_imp major rest)
    | NONE => mk_imp (major, prem)

fun rev_dup_prem major prem =
  case total dest_forall prem of
      SOME (v, body) =>
        let
          val v' =
            if free_in v major then
              variant (free_vars major @ free_vars body) v
            else v
          val body' =
            if Term.aconv v v' then body else subst [v |-> v'] body
        in
          mk_forall (v', rev_dup_prem major body')
        end
    | NONE => rev_dup_imp major prem

fun restore_rev_dup_imp major prem hmajor hprem =
  case total dest_imp_only prem of
      SOME (ante, rest) =>
        DISCH ante
          (restore_rev_dup_imp major rest hmajor
             (MP hprem (ASSUME ante)))
    | NONE => MP hprem hmajor

fun restore_rev_dup_prem major prem hmajor hprem =
  case total dest_forall prem of
      SOME (v, body) =>
        let
          val avoids = free_varsl (major :: concl hprem :: hyp hprem)
          val v' = variant avoids v
          val body' =
            if Term.aconv v v' then body else subst [v |-> v'] body
        in
          GEN v'
            (restore_rev_dup_prem major body' hmajor (SPEC v' hprem))
        end
    | NONE => restore_rev_dup_imp major prem hmajor hprem

fun REV_DUP_ELIM_RULE th =
  let
    val {thm, vars, core, prems, ...} = elim_rule_spine th
  in
    case prems of
        [] => illformed_rule "REV_DUP_ELIM_RULE" Elim
      | [_] => thm
      | major :: rest =>
          let
            val lifted = map (rev_dup_prem major) rest
            val hmajor = ASSUME major
            val hprems = map ASSUME lifted
            fun restore (prem, hprem) =
              restore_rev_dup_prem major prem hmajor hprem
            val args = ListPair.map restore (rest, hprems)
            val body = apply_thms core (hmajor :: args)
          in
            finish_rule vars [] (major :: lifted) body
          end
  end

fun bad_permutation () =
  raise mk_HOL_ERR "clasetRules" "PERMUTE_PREMISES_RULE"
    "the order is not a permutation of the rule's premise positions"

fun check_permutation count order =
  let
    val used = Array.array (count, false)
    fun record index =
      if index < 0 orelse index >= count orelse Array.sub (used, index)
      then bad_permutation ()
      else Array.update (used, index, true)
  in
    if length order = count then app record order else bad_permutation ()
  end

fun PERMUTE_PREMISES_RULE kind order th =
  let
    val {vars, core, prems, ...} =
      rule_spine_with (canonical_rule_of kind) th
    val indexed = Vector.fromList prems
    val _ = check_permutation (Vector.length indexed) order
  in
    finish_rule vars [] (map (fn index => Vector.sub (indexed, index)) order)
      (apply_assumed core prems)
  end

(* A search attempts a rule's subgoals one after another, and the order
   decides what the earlier ones name for the later ones.  An equation
   whose sides an instance of its open variables makes equal, neither
   side being such a variable, closes by reflexivity and names nothing
   useful: stating [inj_onD]'s [f x = f y] before the memberships that
   name [x] and [y] sends the search through every way of naming them
   afterwards.  [y = f x] with [y] named, or [x = t], names [x] as well
   as anything does.  So an introduction's premises, and a
   destruction's after its major one, keep their stated order, except
   that such an equation, given what is matched before it -- the
   introduction's conclusion, the destruction's major premise, the
   premises placed so far -- is attempted after the others.  The
   stated order is otherwise the user's: a selective premise stated
   first names what the others need, and an equation an assumption
   states is such a premise.  So an equation moved behind a premise
   stated after it is also attempted where it was stated, against the
   assumptions alone: the rule's [info] lists the positions it was
   moved to.  An elimination's minor premises are its cases, and a
   destruction made into one ends in the case that continues with its
   conclusion: they keep their order.  The engines read a rule through
   its [info], so the order is fixed once, where that is made. *)
fun bound_first_order kind th =
  let
    val (vars, body) = strip_forall (concl th)
    val (prems, cncl) = strip_imp_only body
    val pattern = HOLset.fromList Term.compare vars
    fun named term = HOLset.intersection (pattern, FVL [term] empty_tmset)
    fun reflexive bound premise =
      is_eq premise andalso
      let
        val (left, right) = dest_eq premise
        fun opened v =
          HOLset.member (pattern, v) andalso not (HOLset.member (bound, v))
        fun instance_of pattern_side side =
          not (is_var pattern_side andalso opened pattern_side) andalso
          not (is_var side andalso opened side) andalso
          Lib.can
            (match_terml (type_vars_in_term pattern_side)
               (HOLset.filter (not o opened)
                  (FVL [pattern_side] empty_tmset))
               pattern_side)
            side
      in
        instance_of left right orelse instance_of right left
      end
    fun place _ [] kept deferred = (rev kept, rev deferred)
      | place bound ((index, premise) :: rest) kept deferred =
          if reflexive bound premise then
            place bound rest kept (index :: deferred)
          else
            place (HOLset.union (bound, named premise)) rest
              (index :: kept) deferred
    fun indexed offset premises =
      ListPair.zip (List.tabulate (length premises, fn i => i + offset),
                    premises)
    fun ordered prefix (kept, deferred) =
      let
        val last_kept = List.foldl Int.max ~1 kept
        val start = length prefix + length kept
        val positions = List.tabulate (length deferred, fn i => start + i)
      in
        {order = prefix @ kept @ deferred,
         moved =
           map #2 (List.filter (fn (index, _) => index < last_kept)
                     (ListPair.zip (deferred, positions)))}
      end
  in
    case (kind, prems) of
        (Intro, _ :: _ :: _) =>
          SOME (ordered [] (place (named cncl) (indexed 0 prems) [] []))
      | (Dest, major :: (minors as _ :: _ :: _)) =>
          SOME (ordered [0] (place (named major) (indexed 1 minors) [] []))
      | _ => NONE
  end

fun bound_first kind th =
  case bound_first_order kind th of
      SOME {order, moved = moved as _ :: _} =>
        (PERMUTE_PREMISES_RULE kind order th, moved)
    | _ => (th, [])

fun paired_step_where reducible =
  let
    val reduce_pair =
      Conv.FIRST_CONV
        (map Conv.REWR_CONV
           [pairTheory.UNCURRY_DEF, pairTheory.FST, pairTheory.SND])
    fun reduce tm =
      if Option.isSome (clasetNet.read_pair tm) andalso reducible tm then
        reduce_pair tm
      else Thm.BETA_CONV tm
  in
    reduce
  end

val paired_step = paired_step_where (fn _ => true)
fun paired_conv_where reducible =
  Conv.TOP_DEPTH_CONV (paired_step_where reducible)
val paired_conv = Conv.TOP_DEPTH_CONV paired_step

fun pair_components tm =
  case total pairSyntax.dest_pair tm of
      SOME (left, right) => pair_components left @ pair_components right
    | NONE => [tm]

fun read_apart (variables, body) =
  let
    fun written_out variable =
      case total pairSyntax.dest_prod (type_of variable) of
          SOME (first, second) =>
            pairSyntax.mk_pair
              (written_out (genvar first), written_out (genvar second))
        | NONE => variable
    val pairs = map written_out variables
    val theta =
      List.filter (not o is_var o #residue)
        (ListPair.map op|-> (variables, pairs))
    val body = if List.null theta then body else subst theta body
  in
    (List.concat (map pair_components pairs),
     if Lib.can (find_term clasetNet.reads_pairs) body then
       rhs (Thm.concl (Conv.QCONV paired_conv body))
     else body)
  end

(* An introduction rule with the universal it concludes opened: that
   universal's variables become the last of the rule's own.  There is none
   where the universal holds an implication, which a search takes apart
   too, nor where a premise asks for the universal itself, over a pair or
   its components, in a conjunction, or under an antecedent that says
   nothing of its variables: the opened rule would ask for its own
   conclusion. *)
fun open_conclusion th =
  let
    val {vars, core, prems, concl, ...} = rule_spine th
    val fixed = free_varsl (Thm.concl core :: hyp core)
    (* [$! (R x)] and [!y. R x y] are the same universal.  Expose the
       binder only for the opened alternative, not in the stored rule.
       Check premises in the same spelling to detect self applications. *)
    fun contracted tm =
      is_comb tm andalso same_const (rator tm) universal andalso
      not (is_abs (rand tm))
    fun expand tm =
      let
        val pred = rand tm
        val v = variant (free_vars pred)
                        (mk_var ("y", #1 (Type.dom_rng (type_of pred))))
      in
        Thm.AP_TERM (rator tm)
          (Thm.SYM (Drule.ETA_CONV (mk_abs (v, mk_comb (pred, v)))))
      end
    (* The last binder may be contracted even if the first is not. *)
    fun expand_last tm =
      if contracted tm then expand tm else Conv.BINDER_CONV expand_last tm
    val expansion =
      if contracted (#2 (strip_forall concl)) then SOME (expand_last concl)
      else NONE
    val body = case expansion of NONE => concl | SOME eq => rhs (Thm.concl eq)
    val fresh = variants no_checkpoint fixed (#1 (strip_forall body))
    fun asks_again (stated as (names, conclusion)) (own, given) asked =
      if contracted asked then
        asks_again stated (own, given) (rhs (Thm.concl (expand asked)))
      else if is_forall asked then
        let
          (* An inner binder may shadow a name in an antecedent. Test
             dependence on the binder, not on its printed name. *)
          val (bound, body) = dest_forall asked
          val v = genvar (type_of bound)
          val (variables, body) = read_apart ([v], subst [bound |-> v] body)
        in asks_again stated (variables @ own, given) body end
      else if is_conj asked then
        List.exists (asks_again stated (own, given)) (strip_conj asked)
      else if is_imp_only asked then
        let val (antecedent, consequent) = dest_imp_only asked
        in asks_again stated (own, antecedent :: given) consequent end
      else
        case total
          (match_terml (type_vars_in_term (Thm.concl core))
             (HOLset.addList (empty_tmset, fixed)) conclusion)
          asked
        of
            NONE => false
          | SOME (theta, _) =>
              let
                val taken =
                  List.concat (map (pair_components o subst theta) names)
                fun asked_anew name =
                  tmem name own andalso
                  not (List.exists (free_in name) given)
              in
                List.all asked_anew taken andalso
                length (Lib.op_mk_set aconv taken) = length taken
              end
  in
    if List.null fresh then NONE
    else
      let
        val result = apply_assumed core prems
        val opened = Drule.SPECL fresh
          (case expansion of NONE => result | SOME eq => Thm.EQ_MP eq result)
        val conclusion = Thm.concl opened
      in
        if is_imp_only conclusion orelse
           List.exists (asks_again (read_apart (fresh, conclusion)) ([], []))
             prems
        then NONE
        else SOME (finish_rule vars fresh prems opened, length fresh)
      end
  end

(* The form a search applies a rule in: an elimination made classical,
   a destruction made an elimination first. *)
fun applied_form kind th =
  case kind of
      Intro => th
    | Dest => CLASSICAL_RULE (MAKE_ELIM_RULE th)
    | _ => CLASSICAL_RULE th

fun ext_info_of_canonical ({kind, safe, ...} : rulespec) stated =
  let
    val (th', postponed) = bound_first kind stated
    fun check_premises () =
      let
        val conclusion = concl th'
        val body =
          if is_forall conclusion then #2 (strip_forall conclusion)
          else conclusion
      in
        if is_imp_only body then () else illformed_rule "ext_info" kind
      end
    fun elim_rule () = (check_premises (); applied_form kind th')
    fun intro_info () =
      let
        val rl = (th', SWAP_INTRO_RULE th')
        fun duplicate rule = DUP_INTRO_RULE rule
          handle HOL_ERR _ => illformed_rule "ext_info" Intro
        val opened =
          Option.map
            (fn (rule, variables) =>
              {rule = rule, dup_rule = duplicate rule, variables = variables})
            (open_conclusion th')
      in
        if safe then
          {rl = rl, dup_rl = rl, postponed = postponed, opened = opened}
        else
          let val dup = duplicate th'
          in
            {rl = rl, dup_rl = (dup, SWAP_INTRO_RULE dup),
             postponed = postponed, opened = opened}
          end
      end
    fun elim_info () =
      let
        val elim = elim_rule ()
        val rl = (elim, NONE)
      in
        if safe then
          {rl = rl, dup_rl = rl, postponed = postponed, opened = NONE}
        else
          let
            val dup = DUP_ELIM_RULE elim
              handle HOL_ERR _ => illformed_rule "ext_info" kind
          in
            {rl = rl, dup_rl = (dup, NONE), postponed = postponed,
             opened = NONE}
          end
      end
    fun forward_info () =
      let
        val _ = check_premises ()
        val forward = MAKE_ELIM_RULE th'
        val rl = (forward, NONE)
      in
        {rl = rl, dup_rl = rl, postponed = [], opened = NONE}
      end
    fun norm_info () =
      let val rl = (th', NONE)
      in {rl = rl, dup_rl = rl, postponed = [], opened = NONE} end
  in
    case kind of
        Intro => intro_info ()
      | Elim => elim_info ()
      | Dest => elim_info ()
      | Forward => forward_info ()
      | Norm => norm_info ()
  end

fun ext_info spec th =
  ext_info_of_canonical spec (declared_rule_of spec th)

fun stated_rule (spec as {kind, ...} : rulespec) th =
  applied_form kind (declared_rule_of spec th)

(* A formula that meets every formula of its head, giving none of the
   other's unknowns a value: a constant at its most general type, or a
   variable the rule does not bind, applied to distinct variables of the
   rule.  A variable of the rule alone meets every formula. *)
fun most_general bound tm =
  let
    val (head, args) = strip_comb (if is_neg tm then dest_neg tm else tm)
    fun distinct_bound [] = true
      | distinct_bound (arg :: rest) =
          tmem arg bound andalso not (tmem arg rest) andalso
          distinct_bound rest
    fun general_type () =
      not (is_const head) orelse
      let
        val {Name, Thy, Ty} = dest_thy_const head
        val generic = type_of (prim_mk_const {Name = Name, Thy = Thy})
      in
        can (Type.match_type Ty) generic
      end
  in
    distinct_bound args andalso
    (null args orelse not (tmem head bound)) andalso general_type ()
  end

fun restates_goal ({kind, ...} : rulespec) ({rl = (th, _), ...} : info) =
  let
    val (bound, body) = strip_forall (concl th)
    val (prems, cncl) = strip_imp_only body
  in
    case (kind, prems) of
        (Intro, _) =>
          List.exists (aconv cncl) prems andalso most_general bound cncl
      | (Forward, _) => false
      | (Norm, _) => false
      | (_, []) => false
      | (_, major :: rest) =>
          let
            fun keeps_major prem =
              case total dest_imp_only prem of
                  SOME (assumed, proved) =>
                    aconv assumed major andalso aconv proved cncl
                | NONE => false
          in
            List.exists keeps_major rest andalso tmem cncl bound andalso
            not (free_in cncl major) andalso most_general bound major
          end
  end

datatype safe_class = Safe0 | SafeP

fun subgoals_of_form is_elim ({prems, ...} : canonical) =
  if is_elim then length prems - 1 else length prems

fun subgoals_of (is_elim, th) =
  subgoals_of_form is_elim
    (canonical_form_of (if is_elim then Elim else Intro) th)

fun safe_class_of ({kind, safe, ...} : rulespec) ({rl, ...} : info) =
  if kind = Forward orelse kind = Norm orelse not safe then NONE
  else
    let
      val conclusion = concl (#1 rl)
      val body =
        if is_forall conclusion then #2 (strip_forall conclusion)
        else conclusion
      (* Generalizing adds only outer binders. Currying keeps a nonempty
         premise spine nonempty, and preserves an elimination's major
         premise. So only the first two implications can affect the class. *)
      val closes =
        if kind = Intro then not (is_imp_only body)
        else is_imp_only body andalso
             not (is_imp_only (#2 (dest_imp_only body)))
    in
      SOME (if closes then Safe0 else SafeP)
    end

fun compare_tag ({weight = w1, index = i1, ...} : tag,
                 {weight = w2, index = i2, ...} : tag) =
  case Int.compare (w1, w2) of
      EQUAL => Int.compare (i1, i2)
    | ord => ord

fun candidate_order_measured checkpoint candidates =
  Listsort.sort
    (fn ((tag1, _), (tag2, _)) =>
       (checkpoint (); compare_tag (tag1, tag2)))
    candidates

fun same_kind ({kind = kind1, safe = safe1, ...} : rulespec)
              ({kind = kind2, safe = safe2, ...} : rulespec) =
  kind1 = kind2 andalso safe1 = safe2

fun is_elim (Intro | Norm) = false
  | is_elim (Elim | Dest | Forward) = true

fun decl_group ({kind, safe, ...} : rulespec) =
  case kind of
      Intro => if safe then 0 else 3
    | Elim => if safe then 1 else 4
    | Dest => if safe then 2 else 5
    | Forward => if safe then 6 else 7
    | Norm => if safe then 8 else 9

(* As Isabelle's Bires.decl_ord: declarations are grouped by kind-class
   (safe intro, elim, dest, then unsafe intro, elim, dest) and ordered by
   tag within a group.  The Forward and Norm groups, which Isabelle's
   classical reasoner lacks, follow the six classical groups. *)
fun decl_order (d1 : decl, d2 : decl) =
  case Int.compare (decl_group (#spec d1), decl_group (#spec d2)) of
      EQUAL => compare_tag (#tag d1, #tag d2)
    | order => order

(* This is Bires.decl_merge_ord.  Replaying an incoming claset in this
   order gives fresh decreasing indices the same canonical relative order. *)
fun decl_merge_order (d1 : decl, d2 : decl) =
  case (is_elim (#kind (#spec d1)), is_elim (#kind (#spec d2))) of
      (false, true) => LESS
    | (true, false) => GREATER
    | _ =>
        (case compare_tag (#tag d1, #tag d2) of
            LESS => GREATER
          (* Equal tags arise only when a negative reservation reused an
             index; break the tie by [decl_order]. *)
          | EQUAL => decl_order (d1, d2)
          | GREATER => LESS)

fun canonical_key th = concl (canonical_rule th)

fun collect_decls byconcl =
  Termtab.fold (fn (_, ds) => fn acc => ds @ acc) byconcl []

fun ordered_decls byconcl = Listsort.sort decl_order (collect_decls byconcl)

(* The conclusions a declaration's rule views derive. *)
fun derived_keys (decl : decl) =
  let
    val {rl = (plain, swapped), dup_rl = (duplicate, dup_swapped),
         opened, ...} = #info decl
    val opened_forms =
      case opened of
          NONE => []
        | SOME {rule, dup_rule, ...} => [rule, dup_rule]
  in
    Lib.op_mk_set aconv
      (map concl
        (plain :: duplicate ::
         List.mapPartial Lib.I [swapped, dup_swapped] @ opened_forms))
  end

fun insert_in_decl_order (decl : decl) decls =
  let
    fun insert [] = [decl]
      | insert (current :: rest) =
          case decl_order (decl, current) of
              GREATER => current :: insert rest
            | _ => decl :: current :: rest
  in
    insert decls
  end

(* [derived] indexes the declarations by the conclusions of their rule
   views, each bucket in [decl_order].  Each declaration set computes it,
   when first asked, from the index of the set it was made from: an
   invocation's claset is a small extension of a large one, and
   rebuilding the whole index for each such claset costs more than a
   short search does. *)
datatype decls =
  Decls of {next : int, byconcl : decl list Termtab.table,
            byname : decl Symtab.table,
            ordered : decl list Portable.HOLSusp.susp,
            derived : decl list Termtab.table Portable.HOLSusp.susp}

fun make_decls next byconcl byname derived =
  Decls {next = next, byconcl = byconcl, byname = byname,
         ordered = Portable.HOLSusp.delay (fn () => ordered_decls byconcl),
         derived = derived}

val empty_decls =
  make_decls ~1 Termtab.empty Symtab.empty
    (Portable.HOLSusp.delay (fn () => Termtab.empty))

fun add_derived decl derived =
  Portable.HOLSusp.delay (fn () =>
    List.foldl
      (fn (key, index) =>
        Termtab.map_default (key, []) (insert_in_decl_order decl) index)
      (Portable.HOLSusp.force derived) (derived_keys decl))

fun remove_derived (decl : decl) derived =
  let
    fun remove (key, index) =
      case Termtab.lookup index key of
          NONE => index
        | SOME decls =>
            (case List.filter (fn other : decl => #name other <> #name decl)
                    decls of
                 [] => Termtab.delete_safe key index
               | kept => Termtab.update (key, kept) index)
  in
    Portable.HOLSusp.delay (fn () =>
      List.foldl remove (Portable.HOLSusp.force derived) (derived_keys decl))
  end

fun reserve_decl_indices count
      (Decls {next, byconcl, byname, ordered, derived}) =
  (next, Decls {next = next - count, byconcl = byconcl, byname = byname,
                ordered = ordered, derived = derived})

(* A safe rule's declared weight takes the place of its subgoal count in
   the order of the candidates, and nowhere else. *)
fun order_weight ({safe, prio, ...} : rulespec) subgoals =
  if safe then Option.getOpt (prio, subgoals) else subgoals

fun assemble_decl name spec subgoals info orig : decl =
  {name = name, spec = spec,
   tag = {weight = order_weight spec subgoals, subgoals = subgoals,
          index = 0},
   info = info, orig = orig}

fun make_decl {name, spec, subgoals, info, orig} =
  assemble_decl name spec subgoals info (declared_rule_of spec orig)

(* A tactic declares the rules it is given at every call, and a caller
   that hands the same rules to call after call -- a scope's rows, a
   tactic's fixed arguments -- would have each derived again each time,
   whether or not the search ever uses it.  What a declaration derives
   is a function of the theorem, its kind and its safety, so it is
   derived once: kept under the statement, and reused for the very
   theorem it was derived from.  The memo is bounded so that a long
   session does not keep every rule it was ever given; the bound is
   well above a working set: running the four benchmark families'
   1049 goals, every scope's rows and every argument, puts fewer than
   512 statements in any one of these memos.  The declared statement is
   derived first and the rest only when a declaration is made, so that
   a caller asking only for the statement's key ([declared_key]) derives
   no more. *)
val rule_memo_size = 4096

type derivation = thm * (int * info) Portable.HOLSusp.susp

val rule_decl_memo :
    (string * bool) * term -> thm -> (thm -> derivation) -> derivation =
  memoUtil.per_thread_function (fn () =>
    memoUtil.identity_memo rule_memo_size
      (Portable.pair_compare
         (Portable.pair_compare (String.compare, Portable.bool_compare),
          Term.compare)))

fun rule_derivation spec th =
  let
    val kind = #kind spec
    fun derive th =
      let val orig = declared_rule_of spec th
      in
        (orig,
         Portable.HOLSusp.delay (fn () =>
           let val info = ext_info_of_canonical spec orig
           in (subgoals_of (is_elim kind, #1 (#rl info)), info) end))
      end
  in
    rule_decl_memo ((kind_name kind, #safe spec), concl th) th derive
  end

fun make_rule_decl spec (name, th) =
  let
    val (orig, rest) = rule_derivation spec th
    val (subgoals, info) = Portable.HOLSusp.force rest
  in
    assemble_decl name spec subgoals info orig
  end

fun declared_key spec th = canonical_key (#1 (rule_derivation spec th))

fun get_decls (Decls {byconcl, ...}) th =
  case Termtab.lookup byconcl (canonical_key th) of
      NONE => []
    | SOME ds => ds

fun find_decl (Decls {byname, ...}) name = Symtab.lookup byname name

fun decl_count (Decls {byname, ...}) = Symtab.size byname

fun decl_name_member decls name = Option.isSome (find_decl decls name)

fun dest_decls (Decls {ordered, ...}) = Portable.HOLSusp.force ordered

fun decls_for_derived_concl (Decls {derived, ...}) conclusion =
  Option.getOpt
    (Termtab.lookup (Portable.HOLSusp.force derived) conclusion, [])

fun duplicate (decl : decl) (ds : decl list) =
  List.exists (fn old => same_kind (#spec decl) (#spec old)) ds

fun rule_description ({kind, safe, ...} : rulespec) =
  (if safe then "safe " else "unsafe ") ^ kind_name kind ^ " rule"

fun indexed_decl index
      ({name, spec, tag = {weight, subgoals, ...}, info, orig} : decl)
    : decl =
  {name = name, spec = spec,
   tag = {weight = weight, subgoals = subgoals, index = index},
   info = info, orig = orig}

(* [bucket] is what [byconcl] holds under [key], the canonical key of the
   declaration's statement. *)
fun insert_decl next byconcl byname derived (key, bucket) (decl : decl) =
  make_decls next (Termtab.update (key, decl :: bucket) byconcl)
    (Symtab.update (#name decl, decl) byname)
    (add_derived decl derived)

fun canonical_bucket byconcl (decl : decl) =
  let val key = canonical_key (#orig decl)
  in (key, Option.getOpt (Termtab.lookup byconcl key, [])) end

(* [derived] marks a rule a library computed from a user declaration rather
   than one the user named.  Such a rule carries neither the duplicate and
   cross-kind diagnostics -- a rule the caller never named cannot be the
   declaration mistake those warnings are meant to report, and the
   invocation-scoped tactics would otherwise repeat them on every goal --
   nor the refusal of a rule whose canonical statement duplicates an
   installed rule of the same kind.
   A derived rule belongs to the declaration that produced it, so two
   declarations deriving the same rule each own a copy: retracting one must
   leave the other's contribution in place.  Name collisions are refused
   either way, since a name identifies at most one declaration. *)
fun extend_decl_gen {derived} (decl : decl)
      (decls as Decls {next, byconcl, byname, derived = index, ...}) =
  let
    val bucket as (_, old) = canonical_bucket byconcl decl
    fun warn message =
      if derived then ()
      else HOL_WARNING "clasetRules" "extend_decl" message
  in
    if (not derived andalso duplicate decl old) orelse
       Option.isSome (Symtab.lookup byname (#name decl))
    then
      (warn ("Ignoring duplicate " ^ rule_description (#spec decl));
       (NONE, decls))
    else
      let
        val _ =
          if not derived andalso
             List.exists (fn old => not (same_kind (#spec decl) (#spec old)))
               old
          then warn ("Rule already declared as a different " ^
                     rule_description (#spec (hd old)))
          else ()
        val decl' = indexed_decl next decl
      in
        (SOME decl',
         insert_decl (next - 1) byconcl byname index bucket decl')
      end
  end

val extend_decl = extend_decl_gen {derived = false}
val extend_derived_decl = extend_decl_gen {derived = true}

fun remove_decl name
      (decls as Decls {next, byconcl, byname, derived, ...}) =
  case Symtab.lookup byname name of
      NONE => ([], decls)
    | SOME decl =>
        let
          val (key, old) = canonical_bucket byconcl decl
          val kept = List.filter (fn d => #name d <> name) old
          val byconcl' =
            if List.null kept then Termtab.delete_safe key byconcl
            else Termtab.update (key, kept) byconcl
        in
          ([decl],
           make_decls next byconcl' (Symtab.delete_safe name byname)
             (remove_derived decl derived))
        end

(* The declaration [old] names, restated as [new] in [old]'s place: under
   its index, so that it keeps its rank among rules of equal weight. *)
fun restate_decl (old : decl) (new : decl) decls =
  let
    val (_, Decls {next, byconcl, byname, derived, ...}) =
      remove_decl (#name old) decls
    val new' = indexed_decl (#index (#tag old)) new
  in
    (new',
     insert_decl next byconcl byname derived
       (canonical_bucket byconcl new') new')
  end

fun merge_decls (left, Decls {byconcl, ...}) =
  let
    val incoming = Listsort.sort decl_merge_order (collect_decls byconcl)
    fun add [] decls added = (List.rev added, decls)
      | add (decl :: rest) decls added =
          (case extend_decl decl decls of
              (NONE, decls') => add rest decls' added
            | (SOME decl', decls') => add rest decls' (decl' :: added))
  in
    add incoming left []
  end

fun with_next next (Decls {byconcl, byname, ordered, derived, ...}) =
  Decls {next = next, byconcl = byconcl, byname = byname, ordered = ordered,
         derived = derived}

(* The merge numbers the incoming declarations from [gap] below the next
   free index, and the next free index stays where it was: the [gap]
   declarations made after the merge rank between the left's and the
   incoming ones, as they would had they been made before the merge. *)
fun merge_decls_below gap (left as Decls {next, ...}, right) =
  let val (added, merged) = merge_decls (with_next (next - gap) left, right)
  in (added, with_next next merged) end

fun decl_key (decl : decl) = canonical_key (#orig decl)

datatype looked_up =
    Found of thname * rulespec * thm
  | Missing of thname * rulespec

datatype cdelta = ADD of looked_up | RM of string

fun kind_encode Intro = ThyDataSexp.String "intro"
  | kind_encode Elim = ThyDataSexp.String "elim"
  | kind_encode Dest = ThyDataSexp.String "dest"
  | kind_encode Forward = ThyDataSexp.String "forward"
  | kind_encode Norm = ThyDataSexp.String "norm"

fun kind_decode (ThyDataSexp.String "intro") = SOME Intro
  | kind_decode (ThyDataSexp.String "elim") = SOME Elim
  | kind_decode (ThyDataSexp.String "dest") = SOME Dest
  | kind_decode (ThyDataSexp.String "forward") = SOME Forward
  | kind_decode (ThyDataSexp.String "norm") = SOME Norm
  | kind_decode _ = NONE

fun spec_encode ({kind, safe, prio} : rulespec) =
  ThyDataSexp.pair3_encode
    (kind_encode, ThyDataSexp.Bool,
     ThyDataSexp.option_encode ThyDataSexp.Int) (kind, safe, prio)

fun spec_decode sexp =
  Option.map (fn (kind, safe, prio) =>
                {kind = kind, safe = safe, prio = prio})
    (ThyDataSexp.pair3_decode
       (kind_decode, ThyDataSexp.bool_decode,
        ThyDataSexp.option_decode ThyDataSexp.int_decode) sexp)

fun look_up {name, spec} =
  Found (name, spec, DB.fetch_knm name)
  handle HOL_ERR _ => Missing (name, spec)

fun encode_add (name, spec) =
  ThyDataSexp.tag_encode "clasetADD1"
    (ThyDataSexp.pair_encode (ThyDataSexp.KName, spec_encode))
    (name, spec)

fun encode_delta (ADD (Found (name, spec, _))) = encode_add (name, spec)
  | encode_delta (ADD (Missing (name, spec))) = encode_add (name, spec)
  | encode_delta (RM name) =
      ThyDataSexp.tag_encode "clasetRM1" ThyDataSexp.String name

fun dec_add sexp =
  Option.map (fn (name, spec) => ADD (look_up {name = name, spec = spec}))
    (ThyDataSexp.tag_decode "clasetADD1"
       (ThyDataSexp.pair_decode (ThyDataSexp.kname_decode, spec_decode))
       sexp)

fun dec_rm sexp =
  Option.map RM
    (ThyDataSexp.tag_decode "clasetRM1" ThyDataSexp.string_decode sexp)

fun decode_delta sexp =
  ThyDataSexp.first [dec_add, dec_rm] sexp

fun take_looked_up (Found found) = SOME found
  | take_looked_up (Missing (name, _)) =
      (HOL_WARNING "clasetRules" "load_delta"
         ("Bad claset add command, dropping theorem " ^
          KernelSig.name_toString name);
       NONE)

fun uptodate_delta (ADD (Found (_, _, th))) = Theory.uptodate_thm th
  | uptodate_delta (ADD (Missing (name, _))) =
      (HOL_WARNING "clasetRules" "uptodate_delta"
         ("Bad claset add command, dropping theorem " ^
          KernelSig.name_toString name);
       false)
  | uptodate_delta (RM _) = true

end
