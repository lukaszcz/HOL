structure clasetNorm :> clasetNorm =
struct

open Abbrev HolKernel boolSyntax

type origin = string * string

fun error (origin_structure, origin_function) message =
  raise mk_HOL_ERR origin_structure origin_function message

(* Whether raw_fold shows a bound occurrence as its binder's variable,
   as the experimental kernel does, rather than as an index. *)
val bound_as_variable =
  let val x = mk_var ("x", Type.bool)
  in
    raw_fold
      {atom = fn _ => fn _ => true, bv = fn _ => fn _ => false,
       comb = fn _ => fn _ => fn x => x, abs = fn _ => fn _ => fn b => b}
      0 (mk_abs (x, x))
  end

(* On the indexed kernel raw_fold normalizes suspended substitutions
   before calling back. Walk applications one node at a time first.
   Open binders lazily with a dummy: only size matters, not names.
   The named kernel has no suspensions and its Beta is eager. *)
fun visit_suspended {node,binder,inference} =
  let
    fun visit t =
      (node ();
       if is_comb t then (visit (rator t); visit (rand t))
       else if is_abs t then
         let
           (* REFL instantiates equality at the result type too. *)
           val ty = type_of t
           val _ = binder ty
           val x = mk_var ("x",fst (Type.dom_rng ty))
           val _ = inference ()
           val eq = REFL (mk_comb (t,x))
           val _ = inference ()
         in visit (rhs (concl (Thm.Beta eq))) end
       else ())
  in if bound_as_variable then ignore else visit end

(* [IN] is a boolTheory constant, [IN = \x f. f x], so [x IN P] and [P x]
   are one proposition written two ways, and a search that reads them as
   two atoms cannot get from one to the other.  Membership is the normal
   form because it is the one a search can hold on to: a set inside
   [x IN A] stays inside it however [A] is instantiated, whereas [A x]
   with [A] instantiated to a set former is an atom no rule about that
   former can match.

   The crossing is made at formula positions only.  Term positions keep
   beta-eta, so [\x. f x] still contracts to [f]; and a body wrapped as
   [x IN P] is no longer an eta redex, which is what stops [!x. P x] from
   collapsing to [$! P] and coming back applied when a search instantiates
   it.  A formula position is one the engines themselves decompose; an
   atom is compared whole, so a formula buried in a term position needs no
   crossing. *)

(* |- !item set. item IN set = set item *)
val membership_thm =
  let
    val item = mk_var ("item", Type.alpha)
    val set = mk_var ("set", Type.alpha --> Type.bool)
    val definition =
      Thm.AP_THM (Thm.AP_THM boolTheory.IN_DEF item) set
  in
    GENL [item, set]
      (Conv.CONV_RULE
        (Conv.RAND_CONV (Conv.REDEPTH_CONV BETA_CONV))
        definition)
  end

(* |- !item set. set item = item IN set *)
val applied_thm = Conv.GSYM membership_thm

fun head_beta_conv tm =
  if is_abs (rator tm) then BETA_CONV tm
  else Conv.RATOR_CONV head_beta_conv tm

fun expand_conv tm =
  let
    val (domain, _) = Type.dom_rng (type_of tm)
    val variable = variant (free_vars tm) (mk_var ("x", domain))
  in
    Thm.SYM (Drule.ETA_CONV (mk_abs (variable, mk_comb (tm, variable))))
  end

fun connective (head, arguments) =
  if is_const head then
    let val {Thy, Name, ...} = dest_thy_const head
    in SOME (Thy, Name, arguments) end
  else NONE

(* [is_hole] tells the crossing which variables stand for an unknown rather
   than for a set.  [?P x] is how a search asks pattern unification to build
   a predicate, and writing it as a membership would leave a first-order
   problem that only another membership can solve.  Each engine names its own
   holes: the classical engine's metavariables, blast's rule variables.

   [total] decides how much of an application counts as a set.  The crossing
   proper answers only where the spelling is forced -- an application of a
   variable -- and leaves a compound head alone, because a rule may be
   stated either way over one and canonicalising would lose the other.  A
   total crossing answers everywhere, and is a spelling rather than a normal
   form for exactly that reason: it exists so a lookup can ask for the
   membership form of a goal the way [applied_conv] asks for the applied
   one. *)
fun formula total is_hole tm =
  let
    val application as (head, arguments) = strip_comb tm
    val fallback = shape total is_hole application
  in
    (* strip_comb uses dest_comb, so the spine includes applications
       inside delayed substitutions. *)
    if not (null arguments) andalso is_abs head then
      Conv.ORELSEC
        (Conv.THENC (head_beta_conv, formula total is_hole), fallback) tm
    else fallback tm
  end

and shape total is_hole (application as (head, _)) tm =
    let
      val descend = formula total is_hole
    in
      case connective application of
          SOME ("bool", "!", [_]) => binder total is_hole tm
        | SOME ("bool", "?", [_]) => binder total is_hole tm
        | SOME ("bool", "?!", [_]) => binder total is_hole tm
        | SOME ("bool", "~", [_]) => Conv.RAND_CONV descend tm
        | SOME ("bool", "/\\", [_, _]) => Conv.BINOP_CONV descend tm
        | SOME ("bool", "\\/", [_, _]) => Conv.BINOP_CONV descend tm
        | SOME ("min", "==>", [_, _]) => Conv.BINOP_CONV descend tm
        | SOME ("min", "=", [left, _]) =>
            if type_of left = Type.bool then Conv.BINOP_CONV descend tm
            else atom total is_hole head tm
        | SOME ("bool", "IN", [_, set]) =>
            if is_abs set then
              Conv.THENC
                (Conv.REWR_CONV membership_thm,
                 Conv.THENC (BETA_CONV, descend)) tm
            else Conv.ALL_CONV tm
        | _ => atom total is_hole head tm
    end

and binder total is_hole tm =
    let
      val predicate = rand tm
    in
      if is_abs predicate then
        Conv.RAND_CONV (Conv.ABS_CONV (formula total is_hole)) tm
      else if is_hole predicate then Conv.ALL_CONV tm
      else
        (* [!x. P x] contracted to [$! P] would come back applied when a
           search instantiates it, so it is expanded and its body crossed. *)
        Conv.THENC (Conv.RAND_CONV expand_conv, formula total is_hole) tm
    end

and atom total is_hole head tm =
    (* The type test keeps the conversion total: a caller may hand it a term
       position, where an application over a variable is not an atom at
       all. *)
    if is_comb tm andalso type_of tm = Type.bool andalso
       (if total then not (is_hole head)
        else is_var (rator tm) andalso not (is_hole (rator tm)))
    then Conv.REWR_CONV applied_thm tm
    else Conv.ALL_CONV tm

fun membership_conv_with is_hole = Conv.QCONV (formula false is_hole)

val membership_conv = membership_conv_with clasetMeta.is_meta

(* Membership at every position, the mirror of [applied_conv]: a spelling
   for lookups, not a normal form. *)
val crossed_conv = Conv.QCONV (formula true clasetMeta.is_meta)

(* The other direction: [IN] unfolded, which is its definition.  Unfolding is
   sound at every position, so this needs no notion of a formula position.
   It exists for looking a goal up in an index keyed on the rules as stated;
   nothing normalises to it. *)
fun membership_operator operator =
  is_comb operator andalso same_const (rator operator) IN_tm

val unfold_membership = Conv.REWR_CONV membership_thm

fun applied_step tm =
  if is_comb tm then
    let val operator = rator tm
    in
      if membership_operator operator then unfold_membership tm
      else if is_abs operator then BETA_CONV tm
      else Conv.NO_CONV tm
    end
  else Conv.NO_CONV tm

val applied_conv = Conv.QCONV (Conv.REDEPTH_CONV applied_step)

(* The applied spelling a lookup asks for first.  A membership in a set
   the search has yet to choose stays one, as in blast's unifier
   ([blastTerm.crossing]); Isabelle's [x : ?A] keeps its constant head
   likewise.  [clasetStep.held_back_results] asks for its applied
   spelling after the rest. *)
fun is_membership tm = is_comb tm andalso membership_operator (rator tm)

fun unknown_membership tm =
  is_membership tm andalso clasetMeta.is_meta (rand tm)

fun has_unknown_membership tm = Lib.can (find_term unknown_membership) tm

fun has_unknown_summand tm =
  let
    fun is_unknown summand =
      clasetMeta.is_meta (fst (boolSyntax.strip_comb summand))
    fun unknown_summand sum =
      numSyntax.is_plus sum andalso
      let val (left, right) = numSyntax.dest_plus sum
      in is_unknown left orelse is_unknown right end
  in
    Lib.can (find_term unknown_summand) tm
  end

fun unknowns_used terms =
  let
    fun use_of tm (used as {applied, bare}) =
      if clasetMeta.is_meta tm then
        {applied = applied, bare = HOLset.add (bare, tm)}
      else if is_comb tm then
        let val (operator, operand) = dest_comb tm
        in
          if clasetMeta.is_meta operator then
            use_of operand
              {applied = HOLset.add (applied, operator), bare = bare}
          else if unknown_membership tm then use_of (rand operator) used
          else use_of operand (use_of operator used)
        end
      else if is_abs tm then use_of (body tm) used
      else used
  in
    List.foldl (fn (tm, used) => use_of tm used)
      {applied = empty_tmset, bare = empty_tmset} terms
  end

val lookup_applied_conv =
  Conv.QCONV
    (Conv.REDEPTH_CONV
       (fn tm =>
          if unknown_membership tm then Conv.NO_CONV tm
          else applied_step tm))

(* The spelling in which a pattern meets a term the way the unifiers meet
   them: a membership facing an application that is not one is unfolded,
   on whichever side it stands, and nothing else is touched -- what the
   pattern holds at a position is what the term is spelt to there. *)
fun meeting_conv pattern tm =
  let
    fun application t = is_comb t andalso not (is_membership t)
  in
    if is_membership tm andalso application pattern then
      Conv.THENC (unfold_membership, meeting_conv pattern) tm
    else if is_membership pattern andalso application tm then
      Conv.THENC (Conv.REWR_CONV applied_thm, meeting_conv pattern) tm
    else if is_comb tm andalso is_comb pattern then
      Conv.COMB2_CONV
        (meeting_conv (rator pattern), meeting_conv (rand pattern)) tm
    else if is_abs tm andalso is_abs pattern then
      Conv.ABS_CONV (meeting_conv (#2 (dest_abs pattern))) tm
    else Conv.ALL_CONV tm
  end

(* [x IN (\y. b)] is a beta redex written through the definition of [IN],
   so reducing it is reduction and not the crossing: it makes a strictly
   simpler term, and a membership in anything else is left alone.  Leaving
   it unreduced would keep the engine's state opaque -- every step would
   have to re-cross an atom whose body the rules are stated about. *)
val member_beta_conv = Conv.THENC (unfold_membership, BETA_CONV)

(* Eta contracts [\x. a = x] to [$= a], after which a membership in it is
   no beta redex, though it is one before.  A connective short of its last
   argument is a predicate whose only reading is the formula, as Isabelle's
   mem_Collect_eq reads [S : {x. a = x}], so a membership in one is reduced
   to that formula: [S IN $= a] is [a = S]. *)
val connective_constants =
  [boolSyntax.equality, boolSyntax.implication, boolSyntax.conjunction,
   boolSyntax.disjunction, boolSyntax.negation]

val connective_names =
  map (fn constant =>
         let val {Thy, Name, ...} = dest_thy_const constant
         in {Thy = Thy, Name = Name} end)
    connective_constants

fun formula_connective name =
  List.exists (fn connective => connective = name) connective_names

(* A connective short of its last argument is the constant itself or the
   constant applied once. *)
fun connective_predicate tm =
  let val head = if is_comb tm then rator tm else tm
  in
    is_const head andalso List.exists (same_const head) connective_constants
  end

(* [reduce_conv] is what shapes the engine's terms: an instantiated rule is
   reduced, and its premises become goals the caller reads.  The crossing
   deliberately stays out of it, so a residual goal comes back written the
   way it was posed.  [normalize_conv] adds the crossing and is for
   comparing: [align_conclusion] uses it, and nothing that builds a goal
   does. *)
(* [FST (a, b)] and [SND (a, b)] are redexes of the same kind, and the
   engines meet them because a translated [Sigma] is a set former over FST
   and SND, so a membership crossed against a pair leaves one behind. *)
val fst_conv = Conv.REWR_CONV pairTheory.FST
val snd_conv = Conv.REWR_CONV pairTheory.SND

(* A bottom-up traversal visits every subterm. Test the redex shape before
   attempting a kernel conversion, especially on the usual unchanged path. *)
fun reduction_step eta tm =
  if is_comb tm then
    let val (operator, operand) = dest_comb tm
    in
      if is_abs operator then BETA_CONV tm
      else if membership_operator operator then
        if is_abs operand then member_beta_conv tm
        else if connective_predicate operand then unfold_membership tm
        else Conv.NO_CONV tm
      else if same_const operator pairSyntax.fst_tm then fst_conv tm
      else if same_const operator pairSyntax.snd_tm then snd_conv tm
      else Conv.NO_CONV tm
    end
  else if eta andalso is_abs tm then Drule.ETA_CONV tm
  else Conv.NO_CONV tm

(* [dest_forall] fails on [$! P], so a quantifier that reaches a caller's
   goal contracted is one no step can take apart.  The crossing spells such
   a predicate out for the engine's own terms; a goal is not crossed, so it
   is spelled out here instead.  A hole predicate stays contracted: [$! ?P]
   is the first-order pattern a search instantiates, and [!x. ?P x] is
   not. *)
fun expand_binders is_hole tm =
  let
    fun is_binder operator =
      is_const operator andalso
      (case dest_thy_const operator of
           {Thy = "bool", Name = "!", ...} => true
         | {Thy = "bool", Name = "?", ...} => true
         | {Thy = "bool", Name = "?!", ...} => true
         | _ => false)
    fun traverse term =
      if is_comb term then
        if is_binder (rator term) then
          let val predicate = rand term
          in
            if is_abs predicate orelse is_hole predicate then
              descend_comb term
            else Conv.THENC (Conv.RAND_CONV expand_conv, descend_comb) term
          end
        else descend_comb term
      else if is_abs term then Conv.TRY_CONV (Conv.ABS_CONV traverse) term
      else Conv.ALL_CONV term
    and descend_comb term = Conv.TRY_CONV (Conv.COMB_CONV traverse) term
  in
    traverse tm
  end

(* Whether [reduction_step eta] fires at the top of a term, read off its
   shape without attempting the step. *)
fun redex_at eta tm =
  if is_comb tm then
    let val (operator, operand) = dest_comb tm
    in
      is_abs operator orelse
      (membership_operator operator andalso
       (is_abs operand orelse connective_predicate operand)) orelse
      ((same_const operator pairSyntax.fst_tm orelse
        same_const operator pairSyntax.snd_tm) andalso
       pairSyntax.is_pair operand)
    end
  else
    eta andalso is_abs tm andalso
    let val (bound, body) = dest_abs tm
    in
      is_comb body andalso term_eq (rand body) bound andalso
      not (free_in bound (rator body))
    end

(* Whether [reduction_step eta] fires anywhere in a term. *)
fun reducible eta tm =
  redex_at eta tm orelse
  (if is_comb tm then
     reducible eta (rator tm) orelse reducible eta (rand tm)
   else is_abs tm andalso reducible eta (#2 (dest_abs tm)))

(* [Conv.REDEPTH_CONV (reduction_step eta)], asking [redex_at] before
   attempting the step.  Replay meets mostly terms already reduced, where
   the plain traversal attempts the step, and builds its failure, at
   every subterm; such a term is answered by one walk. *)
fun reduce_depth eta =
  let
    fun traverse tm =
      let
        fun top tm =
          if redex_at eta tm then
            Conv.THENC (reduction_step eta, traverse) tm
          else raise Conv.UNCHANGED
        val inside =
          if is_comb tm then Conv.COMB_CONV traverse
          else if is_abs tm then Conv.ABS_CONV traverse
          else Conv.ALL_CONV
      in
        Conv.THENC (inside, top) tm
      end
  in
    fn tm => if reducible eta tm then traverse tm else raise Conv.UNCHANGED
  end

val reduction = reduce_depth true

val reduce_conv = Conv.QCONV reduction

(* The same reduction for a goal arriving from the caller, without eta:
   the caller's terms are its own and contracting one would re-spell a
   quantifier the caller wrote out.  A quantifier that arrives contracted
   is expanded, so a goal posed as [$! P] is as strippable as one posed as
   [!x. P x]. *)
val goal_reduce_conv =
  Conv.QCONV
    (Conv.THENC
      (reduce_depth false,
       expand_binders clasetMeta.is_meta))

val normalize_conv =
  Conv.QCONV (Conv.THENC (formula false clasetMeta.is_meta, reduction))

(* A rule application proves a goal in the normal form; the goal is the
   user's, as written.  This carries the proof back to the statement the
   caller has to produce. *)
(* A conclusion already spelt as the target, bound names included, is
   the target, and needs no inference to become it. *)
fun restate_as target theorem =
  if Term.identical (concl theorem) target then theorem
  else EQ_MP (ALPHA (concl theorem) target) theorem

(* A goal comes to hold a pair written out where it is read when an unknown
   is bound to the pair, and the safe step that reduces it
   ([clasetReplay.SPLIT_CONV_TAC]) is the one to change the goal; a
   comparison reads it reduced. *)
val paired_reduce_conv =
  Conv.QCONV (Conv.THENC (clasetRules.paired_conv, reduce_conv))

fun paired_conclusion_rule arity =
  Conv.CONV_RULE (funpow arity Conv.RAND_CONV paired_reduce_conv)

(* Successors and numeral summands, gathered into one numeral at the end of
   each sum: [SUC (SUC t)] and [2 + t] are both [t + 2]. *)
local
  fun number name = mk_var (name, numSyntax.num)
  val a = number "a" and b = number "b"
  val m = number "m" and n = number "n"
  val add = numSyntax.mk_plus
  fun law sides = Drule.EQT_ELIM (Arith.ARITH_CONV (boolSyntax.mk_eq sides))
  val successor = arithmeticTheory.ADD1
  val successor_of_sum = arithmeticTheory.ADD_SUC
  val exchanged = arithmeticTheory.ADD_COMM
  val both =
    law (add (add (a, m), add (b, n)), add (add (a, b), add (m, n)))
  val from_first = law (add (add (a, m), b), add (add (a, b), m))
  val from_second = arithmeticTheory.ADD_ASSOC
  fun is_offset tm =
    numSyntax.is_plus tm andalso
    numSyntax.is_numeral (snd (numSyntax.dest_plus tm))
in
  fun successor_offset tm =
    let val operand = numSyntax.dest_suc tm
    in
      if numSyntax.is_numeral operand then Arithconv.SUC_CONV tm
      else if is_offset operand then
        Conv.THENC
          (Conv.REWR_CONV successor_of_sum,
           Conv.RAND_CONV Arithconv.SUC_CONV) tm
      else Conv.REWR_CONV successor tm
    end
  fun gather tm =
    if numSyntax.is_suc tm then successor_offset tm
    else if numSyntax.is_plus tm then
      let
        val (left, right) = numSyntax.dest_plus tm
      in
        if numSyntax.is_numeral left then
          if numSyntax.is_numeral right then Arithconv.ADD_CONV tm
          else Conv.THENC (Conv.REWR_CONV exchanged, gather) tm
        else
          case (is_offset left, is_offset right) of
              (true, true) =>
                Conv.THENC
                  (Conv.REWR_CONV both,
                   Conv.RAND_CONV Arithconv.ADD_CONV) tm
            | (true, false) =>
                if numSyntax.is_numeral right then
                  Conv.THENC
                    (Conv.REWR_CONV (Conv.GSYM from_second),
                     Conv.RAND_CONV Arithconv.ADD_CONV) tm
                else Conv.REWR_CONV from_first tm
            | (false, true) => Conv.REWR_CONV from_second tm
            | (false, false) => raise Conv.UNCHANGED
      end
    else raise Conv.UNCHANGED
  val gather_conv = Conv.QCONV (Conv.DEPTH_CONV (Conv.CHANGED_CONV gather))

  (* Exchanging an offset needs no new replay instruction: [gather_conv]
     puts it last in either spelling, also after further instantiation. *)
  fun numeral_sum tm =
    numSyntax.is_plus tm andalso
    let val (l, r) = numSyntax.dest_plus tm
    in numSyntax.is_numeral l orelse numSyntax.is_numeral r end
  fun exchange_offsets tm =
    let
      fun swap sum =
        if numeral_sum sum then Conv.REWR_CONV exchanged sum
        else raise mk_HOL_ERR "clasetNorm" "swap" "not an offset"
    in
      if can (find_term numeral_sum) tm then
        SOME (rhs (concl (Conv.ONCE_DEPTH_CONV swap tm)))
      else NONE
    end
end

(* Unfolding [IN] can expose a pair reader, and reading a pair can
   complete an application of [IN]. Reduce the two together, without
   crossing back to membership. A tupled abstraction can duplicate its
   argument at every level. Look only for copies that fit in the other
   spelling. Do not recover room from later contractions: even when the
   result is small, duplicating a function can double the work at each
   application. *)
local
  exception Growing
  val uncurry = Conv.REWR_CONV pairTheory.UNCURRY_DEF
  fun beta room tm =
    let
      val (f, x) = dest_comb tm
      val (v, body) = dest_abs f
      val size = Term.term_size x
      (* The first occurrence uses the argument already present. Pay
         for each further occurrence before performing the substitution. *)
      fun copies t seen =
        if is_comb t then copies (rand t) (copies (rator t) seen)
        else if is_abs t then
          let val (w, b) = dest_abs t
          in if aconv w v then seen else copies b seen end
        else if not (aconv v t) then seen
        else if not seen then true
        else if !room < size then raise Growing
        else (room := !room - size; true)
    in
      ignore (copies body false);
      BETA_CONV tm
    end
in
  fun mixed_conv other tm =
    let
      val room = ref (Term.term_size other)
      fun step t =
        if is_membership t then unfold_membership t
        else if is_comb t andalso is_comb (rator t) andalso
                same_const (rator (rator t)) pairSyntax.uncurry_tm then
          uncurry t
        else if is_comb t andalso is_abs (rator t) then beta room t
        else reduction_step true t
    in
      Conv.REDEPTH_CONV step tm handle Growing => raise Conv.UNCHANGED
    end
end

(* A term with what it reads as in each spelling a comparison comes to,
   worked out once and only where a comparison asks for it. *)
type readings =
  {term : term, normal : thm Portable.HOLSusp.susp,
   applied : thm Portable.HOLSusp.susp, paired : thm Portable.HOLSusp.susp,
   reads_pair : bool Portable.HOLSusp.susp,
   gathered : thm Portable.HOLSusp.susp}

fun readings term : readings =
  let
    fun reading conversion =
      Portable.HOLSusp.delay (fn () => conversion term)
  in
    {term = term,
     normal = reading normalize_conv,
     applied = reading applied_conv,
     paired =
       reading
         (Conv.QCONV
            (Conv.THENC (clasetRules.paired_conv, normalize_conv))),
     reads_pair =
       Portable.HOLSusp.delay
         (fn () => Lib.can (find_term clasetNet.reads_pairs) term),
     gathered =
       reading (Conv.QCONV
         (Conv.EVERY_CONV [clasetRules.paired_conv, normalize_conv,
                           applied_conv, gather_conv]))}
  end

(* The rule that takes a proof of the second term to one of the first,
   where they are one formula in some spelling. *)
fun restating (target : readings) (conclusion : readings) =
  let
    fun bridge target_equality conclusion_equality =
      let val target' = rhs (concl target_equality)
      in
        if aconv (rhs (concl conclusion_equality)) target' then
          SOME
            (EQ_MP (Thm.SYM target_equality) o restate_as target' o
             EQ_MP conclusion_equality)
        else NONE
      end
    fun carry reading =
      bridge (Portable.HOLSusp.force (reading target))
             (Portable.HOLSusp.force (reading conclusion))
    fun reads_pair (side : readings) =
      Portable.HOLSusp.force (#reads_pair side)
    (* A pair supplied by unification can complete an application:
       [UNCURRY $+ (a,b)] is a sum only in the paired reading. *)
    fun has test (side : readings) =
      Lib.can (find_term test) (#term side) orelse
      (reads_pair side andalso
       Lib.can (find_term test)
         (rhs (concl (Portable.HOLSusp.force (#paired side)))))
    fun sum_meets_offset contains (target, conclusion) =
      let
        fun meets (sum, offset) =
          (contains numSyntax.is_suc offset orelse
           contains numeral_sum offset) andalso
          contains numSyntax.is_plus sum
      in
        meets (target, conclusion) orelse meets (conclusion, target)
      end
    fun mixed () =
      let
        fun mentions_in (side : readings) =
          Lib.can (find_term (same_const IN_tm)) (#term side)
        fun term eq = rhs (concl eq)
        fun contains test eq = Lib.can (find_term test) (term eq)
        fun extend conv = Conv.CONV_RULE (Conv.RAND_CONV conv)
      in
        if (reads_pair target orelse reads_pair conclusion) andalso
           (mentions_in target orelse mentions_in conclusion) then
          let
            val x = Portable.HOLSusp.force (#applied target)
            val y = Portable.HOLSusp.force (#applied conclusion)
            val a = extend (mixed_conv (term y)) x
            val b = extend (mixed_conv (term x)) y
          in
            case bridge a b of
                SOME rule => SOME rule
              | NONE =>
                  if sum_meets_offset contains (a, b) then
                    bridge (extend gather_conv a) (extend gather_conv b)
                  else NONE
          end
        else NONE
      end
  in
    if aconv (#term conclusion) (#term target) then
      SOME (restate_as (#term target))
    else
      case carry (fn side : readings => #normal side) of
          SOME rule => SOME rule
        | NONE =>
            (* The crossing turns an application into a membership on a
               variable function, so where the set is a compound -- the
               [UNCURRY P] a set comprehension over a pair translates to --
               it crosses neither way and both spellings are normal forms.
               [applied_conv] unfolds [IN] at every position, so it decides
               that case; it is a spelling and not a normal form, which is
               why it settles a comparison the normal form leaves open
               rather than replacing it. *)
            (case carry (fn side : readings => #applied side) of
                 SOME rule => SOME rule
               | NONE =>
                   (* A unification that wrote an unknown as a pair to
                      meet a tupled abstraction applied to it leaves the
                      abstraction applied to that pair.  Where neither
                      side reads a pair, this is the normal form again. *)
                   let
                     fun paired () =
                       if reads_pair target orelse reads_pair conclusion then
                         carry (fn side : readings => #paired side)
                       else NONE
                   in
                     case paired () of
                         SOME rule => SOME rule
                       | NONE =>
                           (* A sum and a pair may occur together: gather
                              after normalizing the pair and memberships. *)
                           if sum_meets_offset has (target, conclusion) then
                             (case carry #gathered of
                                  SOME rule => SOME rule
                                | NONE => mixed ())
                           else mixed ()
                   end)
  end

fun restatement target conclusion =
  restating (readings target) (readings conclusion)

fun align_conclusion target theorem =
  case restatement target (concl theorem) of
      SOME rule => rule theorem
    | NONE =>
        error ("clasetNorm", "align_conclusion")
          "the theorem does not prove the target in normal form"

(* The engine renders a goal reduced, so a step's child is proved in the
   reduced spelling while the step's own validation was built on the
   spelling the step returned.  This restates such a proof: the conclusion
   through [align_conclusion], and each hypothesis the proof states in a
   spelling of its own through the assumption the goal poses it in.
   Both spellings are the same formula, so the bridge is
   [align_conclusion] again, applied to the assumption: which spellings
   can differ is the entry's business -- one entry eta-contracts, another
   spells a contracted binder out -- and comparing in the normal form
   settles them all, where naming one entry's conversion here would leave
   the others' assumptions undischarged. *)
fun align_goal (asl, w) theorem =
  let
    val aligned = align_conclusion w theorem
    fun posed hypothesis = tmem hypothesis asl
    (* Most steps use the assumptions as posed. Prepare other readings
       only when a hypothesis actually needs a bridge. *)
    val assumptions = Portable.HOLSusp.delay (fn () => map readings asl)
    fun restore (hypothesis, th) =
      let
        val restated = restating (readings hypothesis)
        fun bridge [] = th
          | bridge ((assumption : readings) :: rest) =
              case restated assumption of
                  SOME rule =>
                    Drule.PROVE_HYP (rule (ASSUME (#term assumption))) th
                | NONE => bridge rest
      in
        bridge (Portable.HOLSusp.force assumptions)
      end
  in
    List.foldl restore aligned (List.filter (not o posed) (hyp aligned))
  end

(* A step's children are stated by the tactic that returned them, and the
   engine renders every goal reduced, so a child carrying a redex is proved
   in the reduced spelling and not in the one the tactic's validation was
   built on.  This is the boundary back: each child theorem is restated in
   the tactic's own spelling, mirroring [align_conclusion], which carries a
   step's result forward to the goal the caller posed. *)
fun aligned_result (goals, validation) =
  let
    fun aligned theorems =
      if length theorems <> length goals then validation theorems
      else validation (ListPair.map (Lib.uncurry align_goal) (goals, theorems))
  in
    (goals, aligned)
  end

(* A reduced term is left alone, with no inference spent on it. *)
fun normalize_thm theorem =
  Conv.CONV_RULE reduction theorem

fun normalize_rule_thm theorem =
  let
    fun normalize_hypothesis (hypothesis, current) =
      let
        val equality = reduction hypothesis
        val normalized = rhs (concl equality)
        val original = EQ_MP (SYM equality) (ASSUME normalized)
      in
        Drule.PROVE_HYP original current
      end
      handle Conv.UNCHANGED => current
  in
    normalize_thm
      (List.foldl normalize_hypothesis theorem (hyp theorem))
  end

fun normalize_assumption_thm theorem =
  let
    val equality = reduction (concl theorem)
  in
    (rhs (concl equality), EQ_MP equality theorem)
  end
  handle Conv.UNCHANGED => (concl theorem, theorem)

fun normalize_assumption assumption =
  normalize_assumption_thm (ASSUME assumption)

fun split_imp_prefix origin arity tm =
  let
    fun split 0 premises conclusion =
          (List.rev premises, conclusion)
      | split remaining premises current =
          (case total dest_imp_only current of
               SOME (premise, rest) =>
                 split (remaining - 1) (premise :: premises) rest
             | NONE =>
                 error origin
                   "the instantiated rule has fewer premises than recorded")
  in
    if arity < 0 then
      error origin "negative implication-prefix arity"
    else
      split arity [] tm
  end

fun nth1 origin values pos =
  if pos < 1 then error origin "positions are one-based"
  else
    List.nth (values, pos - 1)
    handle Subscript => error origin "position out of range"

fun splice_nth origin values pos replacements =
  if pos < 1 then error origin "positions are one-based"
  else
    let
      fun splice _ [] _ = error origin "position out of range"
        | splice 1 (_ :: tail) prefix =
            List.revAppend (prefix, replacements @ tail)
        | splice n (value :: tail) prefix =
            splice (n - 1) tail (value :: prefix)
    in
      splice pos values []
    end

fun delete_nth origin values pos = splice_nth origin values pos []

end
