structure blastRule :> blastRule =
struct

open HolKernel boolSyntax blastTerm listUtil

infix 9 $
infix |->

type hol_term = Term.term
type hol_type = Type.hol_type
type thm = Thm.thm
type goal = Abbrev.goal
type pterm = blastTerm.term
type var = blastTerm.var

datatype origin =
    Stored of {is_elim : bool, theorem : thm}
  | ImpIntro
  | AllIntro

type cells = {terms : pterm list, types : (hol_type * pterm) list}
type instance =
  {outer : hol_term list,
   cells : cells Portable.HOLSusp.susp,
   conclusion : hol_term option}

datatype provenance =
    Converted of {instance : instance option, eigens : pterm list list}
  | Copied of
      {pattern : pterm, premises : pterm list list, source : provenance}
  | Rotated of {index : int, source : provenance}

type tableau_rule =
  {origin : origin,
   pattern : pterm,
   premises : pterm list list,
   hidden_assumptions : int option list,
   provenance : provenance}

type monitor =
  {candidate : unit -> unit,
   conversion : unit -> unit,
   checkpoint : unit -> unit}

(* A formula's rules are converted as the search reaches them, so a
   template is made when its rule is, and [size] counts the candidates
   the templates will come from.  Beside each template, whether it can be
   used directly: see [shareable_rule]. *)
type template = tableau_rule * bool Portable.HOLSusp.susp

type templates = {rules : template seq.seq, size : int}

type offer = {rules : template seq.seq, copy : template -> tableau_rule}

fun templatePattern (({pattern, ...} : tableau_rule, _) : template) = pattern

(* [shape] is the formula's shape when the entry was made
   ([freeze_shape]).  Pseudo-rules hold the formula and the unknowns they
   were made from, so an entry with any keeps the rules of the formula it
   was last asked for, and [remake] gives those of another formula of the
   shape.  A branch that takes one assumption apart again and again asks
   for the shape with new unknowns each time. *)
type entry =
  {safe : bool,
   shape : pterm,
   size : int,
   last : {formula : pterm, vars : var list, rules : template seq.seq} ref,
   remake : ((unit -> unit) -> pterm -> template seq.seq) option}

(* A formula's rules depend on its shape alone: the claset is asked
   about the formula with its assigned unknowns followed and its
   unassigned ones as schematic, and a template takes the branch's
   unknowns only when it is copied ([rule_copier]).  Two formulas that
   differ only in which unassigned unknowns they hold, consistently, so
   get the same rules.  The cache keys a formula by a hash of its shape
   and keeps, for each entry, the shape it was converted at:
   assignments made since then do not move it to another shape. *)
type cache_key = int

fun bool_compare (false, true) = LESS
  | bool_compare (true, false) = GREATER
  | bool_compare _ = EQUAL

val cache_key_compare = Int.compare

(* The shape hash of a formula looked up [safe] or not reads every
   unassigned unknown alike and a name by its length and ends. It reads
   the first [shape_hash_nodes] nodes and, for a longer formula, the
   length of its right spine. The tails of a conjunction may all have
   the same prefix; comparing each with every previous tail would be
   cubic. [same_shape] decides equality, not the hash.
   The walk also tells whether the nodes it visited hold an
   unknown, and a formula it does not read to the end may hold one.
   Measured, the walks below poll at each node they visit, and a poll is
   charged as a candidate.  The hash polls at its first
   [shape_hash_polls] nodes only: reading more of a formula to tell it
   from others must not take from what a search can try. *)
val shape_hash_nodes = 64
val shape_hash_polls = 8

fun shape_hash private measured checkpoint safe formula =
  let
    val unknown = ref false
    val budget = ref shape_hash_nodes
    fun string_hash (text, hash) =
      let
        val size = String.size text
        fun character index =
          Word.fromInt (Char.ord (String.sub (text, index)))
      in
        if size = 0 then hash * 0w31
        else
          ((hash * 0w31 + Word.fromInt size) * 0w31 + character 0) * 0w31 +
          character (size - 1)
      end
    (* A global fresh-name serial must not change the bucket lengths
       seen by the private turn. Equality still checks the names. *)
    fun name_hash (name, hash) =
      if private then hash else string_hash (name, hash)
    fun walk (term, hash) =
      if !budget = 0 then (unknown := true; hash)
      else
        ((if measured andalso shape_hash_nodes - !budget < shape_hash_polls
          then checkpoint ()
          else ());
         budget := !budget - 1;
         case term of
             Var (variable, _) =>
               (unknown := true;
                case !variable of
                    SOME assigned => walk (assigned, hash)
                  | NONE => hash * 0w31 + 0w1)
           | Const ({Name, ...}, args) =>
               walks (args, string_hash (Name, hash * 0w31 + 0w2))
           | Skolem (name, _, _) => name_hash (name, hash * 0w31 + 0w3)
           | Fvar (name, _) => name_hash (name, hash * 0w31 + 0w4)
           | Goal => hash * 0w31 + 0w5
           | False => hash * 0w31 + 0w6
           | Bound index => (hash * 0w31 + 0w7) * 0w31 + Word.fromInt index
           | Abs (_, body) => walk (body, hash * 0w31 + 0w8)
           | left $ right => walk (right, walk (left, hash * 0w31 + 0w9)))
    and walks ([], hash) = hash
      | walks (term :: terms, hash) = walks (terms, walk (term, hash))
    fun spine (_ $ right, hash) = spine (right, hash + 0w1)
      | spine (Var (variable, _), hash) =
          (case !variable of
               SOME assigned => spine (assigned, hash)
             | NONE => hash)
      | spine (_, hash) = hash
    val prefix = walk (formula, if safe then 0w1 else 0w0)
    val hash = Word.toIntX (if !budget = 0 then spine (formula, prefix)
                            else prefix)
  in
    (hash, !unknown)
  end

(* The formula as it stands, with a private unknown for each of its
   unassigned ones: no search can reach those, so the copy keeps the
   shape the formula had when it was made.  The parts without unknowns
   are shared. *)
fun freeze_shape measured checkpoint formula =
  let
    val renamed = ref ([] : (var * var) list)
    fun private variable =
      case List.find (fn (source, _) => source = variable) (!renamed) of
          SOME (_, copy) => copy
        | NONE =>
            let val copy = ref NONE
            in renamed := (variable, copy) :: !renamed; copy end
    fun unchanged (old, new) = Portable.pointer_eq (old, new)
    fun copy term =
      ((if measured then checkpoint () else ());
       case term of
           Var (variable, ty) =>
             (case !variable of
                  SOME assigned => copy assigned
                | NONE => Var (private variable, copy ty))
         | Const (name, args) =>
             let val args' = copies args
             in if unchanged (args, args') then term else Const (name, args')
             end
         | Fvar (name, ty) =>
             let val ty' = copy ty
             in if unchanged (ty, ty') then term else Fvar (name, ty') end
         | Skolem (name, variables, ty) =>
             let val ty' = copy ty
             in
               if unchanged (ty, ty') then term
               else Skolem (name, variables, ty')
             end
         | Abs (name, body) =>
             let val body' = copy body
             in if unchanged (body, body') then term else Abs (name, body')
             end
         | left $ right =>
             let
               val left' = copy left
               val right' =
                 if not measured andalso unchanged (left, left') andalso
                    sharedArgument left right
                 then right else copy right
             in
               if unchanged (left, left') andalso unchanged (right, right')
               then term
               else left' $ right'
             end
         | _ => term)
    and copies [] = []
      | copies (terms as term :: rest) =
          let
            val term' = copy term
            val rest' = copies rest
          in
            if unchanged (term, term') andalso unchanged (rest, rest')
            then terms
            else term' :: rest'
          end
  in
    copy formula
  end

(* Whether [formula] is [shape] with its unknowns, those of its types
   among them, renamed one to one.  [shape] holds no assigned unknown
   ([freeze_shape]).  Skolems compare by name, as [aconv] compares them.
   An unknown, a free variable and a Skolem compare their types too.
   The rules retrieved for a formula do not read those types, but the
   cache does not rest on that. *)
fun same_shape measured checkpoint (shape, formula) =
  let
    val renaming = ref ([] : (var * var) list)
    fun rename (private, variable) =
      case List.find (fn (source, _) => source = private) (!renaming) of
          SOME (_, target) => target = variable
        | NONE =>
            not (List.exists (fn (_, target) => target = variable)
                   (!renaming)) andalso
            (renaming := (private, variable) :: !renaming; true)
    fun same (left, right) =
      Portable.pointer_eq (left, right) orelse
      ((if measured then checkpoint () else ());
       case (left, right) of
           (_, Var (variable, ty)) =>
             (case !variable of
                  SOME assigned => same (left, assigned)
                | NONE =>
                    (case left of
                         Var (private, private_ty) =>
                           rename (private, variable) andalso
                           same (private_ty, ty)
                       | _ => false))
         | (Const (a, ts), Const (b, us)) => a = b andalso sames (ts, us)
         | (Skolem (a, _, ta), Skolem (b, _, tb)) =>
             a = b andalso same (ta, tb)
         | (Fvar (a, ta), Fvar (b, tb)) => a = b andalso same (ta, tb)
         | (Goal, Goal) => true
         | (False, False) => true
         | (Bound i, Bound j) => i = j
         | (Abs (_, t), Abs (_, u)) => same (t, u)
         | (f $ t, g $ u) => same (f, g) andalso same (t, u)
         | _ => false)
    and sames ([], []) = true
      | sames (t :: ts, u :: us) = same (t, u) andalso sames (ts, us)
      | sames _ = false
  in
    same (shape, formula)
  end

fun containsZeroMeasured checkpoint =
  existsMeasured checkpoint (fn i => i = 0)

(* [goal_terms] is how the search translated the free variables of the
   goal and those fixed by a rule's hypotheses: see
   [canonical_dataMeasured].
   The contents are two generations, [entries] and [older]: see
   [cache_capacity].  [absent] keeps the formulas no rule applies to
   apart from them: see [remember_absent].  [reported] holds the rules
   the search was told it cannot use: see [report_once]. *)
datatype cache = Cache of
  {contents :
     {entries : (cache_key, entry list) Redblackmap.dict,
      older : (cache_key, entry list) Redblackmap.dict,
      templates : int} ref,
   absent :
     {buckets : (cache_key, (bool * pterm) list) Redblackmap.dict,
      count : int} ref,
   checks : (int * int * (clasetLib.claset -> bool) list) option ref,
   recent : entry option ref,
   goal_terms : (hol_term, pterm) Redblackmap.dict ref,
   taken : int ref,
   reported : thm list ref,
   hits : int ref,
   isolated : bool,
   level : traceUtil.level}

fun makeCache isolated level =
  Cache
    {contents = ref
       {entries = Redblackmap.mkDict cache_key_compare,
        older = Redblackmap.mkDict cache_key_compare, templates = 0},
     absent = ref {buckets = Redblackmap.mkDict cache_key_compare, count = 0},
     checks = ref NONE,
     recent = ref NONE,
     goal_terms = ref (Redblackmap.mkDict Term.compare),
     taken = ref 0, reported = ref [], hits = ref 0,
     isolated = isolated, level = level}

val newCache = makeCache false
val privateCache = makeCache true
fun isPrivate (Cache {isolated, ...}) = isolated

fun cache_level (Cache {level, ...}) = level

fun templatesTaken (Cache {taken, ...}) = !taken
fun hitCount (Cache {hits, ...}) = !hits

(* Skolem identity is name identity in blastTerm.  A session-global supply
   therefore prevents separate node caches from accidentally sharing one,
   and threads search at once, so it is the one supply for the session. *)
val next_skolem = Portable.make_counter {init = 1, inc = 1}

(* The number of the last name this thread took.  Other threads'
   names do not move it. *)
val last_name = memoUtil.per_thread (fn () => ref 0)

(* A witness for the reads of the external rule tables by one depth.
   Never reuse a traversal in which this thread took a fresh name. *)
fun forget (Cache {checks, ...}) = checks := NONE

(* Bound both the number of dependencies and the size of the
   candidate lists kept alive by them. *)
fun recordCheck (Cache {checks, ...}) candidates condition =
  case !checks of
      SOME (names, n, tests) =>
        let
          fun save 0 _ = NONE
            | save left [] = SOME (names, left - 1, condition :: tests)
            | save left (_ :: more) = save (left - 1) more
        in
          checks :=
            (if names = !(last_name ()) then save n candidates else NONE)
        end
    | NONE => ()

fun remember cache test = recordCheck cache [] test

fun observe (cache as Cache {checks, ...}) =
  let
    val names = !(last_name ())
    val _ = checks := SOME (names, 256, [])
  in
    fn () =>
      case !checks before forget cache of
          NONE => NONE
        | SOME (_, _, tests) =>
            if names <> !(last_name ()) then NONE
            else
              let val ordered = List.rev tests
              in SOME (fn cs => List.all (fn test => test cs) ordered) end
  end

fun freshName _ prefix =
  let val n = next_skolem ()
  in last_name () := n; prefix ^ Int.toString n end

val tracer =
    traceUtil.create {group = "blast", max = 7, emit = Feedback.HOL_MESG}

(* Where two applications meet, their heads are unified first, and
   heads of one type make their arguments' types agree: two constants by
   their type instantiations, two equal free variables or Skolems by
   being one.  Only an unknown that heads an application can meet a term
   of another type, one heading a longer or shorter application, so
   unification compares types only there, and only an atom that can head
   an application carries its type: one of function type, or of a type
   variable, which a rule's instance may make a function type. *)
fun can_head ty =
  Type.is_vartype ty orelse
  (case Type.dest_thy_type ty of
       {Thy = "min", Tyop = "fun", ...} => true
     | _ => false)

fun encoded_atom_type
      (ty as (Const ({Thy = "min", Name = "fun"}, _) $ _) $ _) = ty
  | encoded_atom_type (ty as Var _) = ty
  | encoded_atom_type (ty as Fvar _) = ty
  | encoded_atom_type _ = untyped

fun member_term_measured checkpoint tm =
  existsMeasured checkpoint (Term.aconv tm)

fun translatorMeasured checkpoint
      {rigid_types, fresh_atom, rule_vars, term_map, type_map, fixed} =
  let

    fun type_variable ty =
      if rigid_types then Fvar (Type.dest_vartype ty, untyped)
      else
        case Redblackmap.peek (!type_map, ty) of
            SOME value => value
          | NONE =>
              let val value = Var (ref NONE, untyped)
              in
                type_map := Redblackmap.insert (!type_map, ty, value);
                value
              end

    val encode_type = encodeTypeWith checkpoint type_variable

    fun atom_type ty =
      if can_head ty then encode_type ty else untyped

    fun generic name = (checkpoint (); generic_info name)

    fun const_args {Thy, Name, Ty} =
      let
        val _ = checkpoint ()
        val (generic_type, generic_vars) = generic {Thy = Thy, Name = Name}
        val _ = checkpoint ()
        val subst = Type.match_type generic_type Ty
      in
        mapMeasured checkpoint
          (encode_type o Type.type_subst subst) generic_vars
      end

    fun fresh_variable tm make =
      (checkpoint ();
       case Redblackmap.peek (!term_map, tm) of
           SOME value => value
         | NONE =>
             let val value = make ()
             in
               term_map := Redblackmap.insert (!term_map, tm, value);
               value
             end)

    fun variable depth bounds tm =
      (checkpoint ();
       case Redblackmap.peek (bounds, tm) of
           SOME binder_depth => Bound (depth - binder_depth)
         | NONE =>
             if member_term_measured checkpoint tm rule_vars then
               fresh_variable tm
                 (fn () => Var (ref NONE, atom_type (type_of tm)))
             else
               case fresh_atom of
                   SOME make =>
                     fresh_variable tm (fn () => make (atom_type (type_of tm)))
                 | NONE =>
                     case fixed tm of
                         SOME goal_term => goal_term
                       | NONE =>
                           let val (name, ty) = dest_var tm
                           in Fvar (name, atom_type ty) end)

    fun from depth bounds tm =
      let
        val _ = checkpoint ()
      in
        if is_const tm then
          let
            val info as {Thy, Name, ...} = dest_thy_const tm
            val args = const_args info
          in
            Const ({Thy = Thy, Name = Name}, args)
          end
        else if is_var tm then variable depth bounds tm
        else if is_abs tm then
          let
            val (binder, body) = dest_abs tm
            val (name, _) = dest_var binder
            val body_depth = depth + 1
            val body_bounds =
              Redblackmap.insert (bounds, binder, body_depth)
            val body' = from body_depth body_bounds body
          in
            case body' of
                f $ Bound 0 =>
                  (checkpoint ();
                   if containsZeroMeasured checkpoint
                        (loose_bnos_measured checkpoint f) then
                     Abs (name, body')
                   else incr_boundvars_measured checkpoint ~1 f)
              | _ => Abs (name, body')
          end
        else
          let
            val (rator, argument) = dest_comb tm
            val rator' = from depth bounds rator
            val argument' = from depth bounds argument
          in
            rator' $ argument'
          end
      end
  in
    fn hol_term =>
      from 0 (Redblackmap.mkDict Term.compare) hol_term
  end

(* A set former's body is a formula once a membership in the set is
   reduced, and the classical engine crosses it then.  Blast reduces such
   a membership on pterms it has already built, so it crosses the body on
   the way in, and [x IN (\y. y IN A /\ P y)] reduces to [x IN A /\ x IN P]
   as the goal's own [P x] is spelt.  A quantifier's body is crossed with
   the formula it is in, and an eta redex is read as the set at its head,
   so neither is a set former here; nor is a body with no predicate
   variable applied in it, which the crossing would leave as it is. *)
fun set_former is_hole tm =
  let
    val (variable, body) = Term.dest_abs tm
    fun crosses tm =
      Term.is_comb tm andalso
      let val head = #1 (boolSyntax.strip_comb tm)
      in
        Term.is_var head andalso not (is_hole head) andalso
        Term.type_of tm = Type.bool
      end
  in
    Term.type_of body = Type.bool andalso
    not (Term.is_comb body andalso
         Term.aconv (Term.rand body) variable andalso
         not (Term.free_in variable (Term.rator body))) andalso
    can (HolKernel.find_term crosses) body
  end

fun quantified tm =
  boolSyntax.is_forall tm orelse boolSyntax.is_exists tm orelse
  boolSyntax.is_exists1 tm

fun set_formers_conv is_hole tm =
  if Term.is_abs tm then
    if set_former is_hole tm then
      Conv.ABS_CONV
        (Conv.THENC (clasetNorm.membership_conv_with is_hole,
                     set_formers_conv is_hole)) tm
    else Conv.ABS_CONV (set_formers_conv is_hole) tm
  else if quantified tm then
    Conv.RAND_CONV (Conv.ABS_CONV (set_formers_conv is_hole)) tm
  else if Term.is_comb tm then Conv.COMB_CONV (set_formers_conv is_hole) tm
  else raise Conv.UNCHANGED

(* [IN] is a boolTheory constant, [IN = \x f. f x], so [x IN P] and [P x] are
   one proposition.  A tableau cannot re-derive the crossing the way the
   classical engine does -- it compares pterms it has already built -- so the
   membership spelling is the form blast holds: everything that becomes a
   pterm crosses on the way in, goal and rule alike, and the two then meet.
   Membership is the stable spelling under instantiation: a set inside
   [x IN A] stays inside it however [A] is instantiated, where [A x] with [A]
   a set former is an atom no rule can see.  Reconstruction spells the
   goal and every stated rule through this conversion, so the kernel
   replay meets each term in the form the search held. *)
(* The goal is reduced on the way in, as it is when it enters the
   classical engine: blast holds pterms it has already crossed, so a
   redex the goal carried would otherwise stay in the branch with no
   step able to see past it.  [goal_reduce_conv] is the engines' shared
   normal form for a goal. *)
fun crossed_conv_with is_hole =
  Conv.THENC
    (Conv.THENC (clasetNorm.goal_reduce_conv,
                 clasetNorm.membership_conv_with is_hole),
     Conv.QCONV (set_formers_conv is_hole))

(* The search takes in the crossed terms alone; [crossed_conv_with]
   proves the same crossing for reconstruction. *)
fun crossed_with is_hole tm =
  let
    val crossed =
      boolSyntax.rhs
        (Thm.concl
          (Conv.THENC (clasetNorm.goal_reduce_conv,
                       clasetNorm.membership_conv_with is_hole) tm))
  in
    boolSyntax.rhs (Thm.concl (set_formers_conv is_hole crossed))
    handle Conv.UNCHANGED => crossed
  end

(* The formula a rule is met at, an introduction's conclusion or an
   elimination's major premise, keeps a membership in an abstraction as
   it is stated, negated or not, the abstraction's body and the item
   crossed.  Isabelle's blast meets [x : {y. B y}] with [a : ?S], [?S]
   taking the set, and so meets a deferred goal [~(a : ?S)] with the
   swapped rule's [~(x : {y. B y})]; reduced to [B x], the membership
   would meet [?S a] only along B's spine.  The unifiers compare the two
   reduced first ([blastTerm.unify]), so a meeting the reduced form finds
   is found as before.  Reconstruction instantiates the rule's statement
   as it spells it: a step's cells, not this spelling, carry the
   instance. *)
fun stated_membership is_hole tm =
  case total boolSyntax.dest_IN tm of
      SOME (item, set) =>
        if Term.is_abs set then
          let
            val (variable, body) = Term.dest_abs set
            val item' =
              boolSyntax.rhs (Thm.concl (set_formers_conv is_hole item))
              handle Conv.UNCHANGED => item
          in
            SOME (boolSyntax.mk_IN
                    (item', Term.mk_abs (variable, crossed_with is_hole body)))
          end
        else NONE
    | NONE => NONE

fun stated_crossed_with is_hole tm =
  let
    val stated =
      case total boolSyntax.dest_neg tm of
          SOME negated =>
            Option.map boolSyntax.mk_neg (stated_membership is_hole negated)
        | NONE => stated_membership is_hole tm
  in
    case stated of
        SOME spelt => spelt
      | NONE => crossed_with is_hole tm
  end

(* A goal carries no holes; a rule's schematic variables are its own. *)
val crossed_conv = crossed_conv_with (fn _ => false)
fun crossed tm = crossed_with (fn _ => false) tm

type crossed_goal = Abbrev.goal
fun crossed_goal (assumptions, conclusion) =
  (map crossed assumptions, crossed conclusion)

fun no_fixed _ = NONE

fun rigid_translator make checkpoint goal_terms =
  translatorMeasured checkpoint
    {rigid_types = true, fresh_atom = SOME make, rule_vars = [],
     term_map = goal_terms,
     type_map = ref (Redblackmap.mkDict Type.compare), fixed = no_fixed}

val goal_translator =
  rigid_translator (fn ty => Skolem (freshName () "*Free*", [], ty))
val fixed_translator =
  rigid_translator (fn ty => Fvar (freshName () "*Fixed*", ty))

fun fromGoalTerm tm =
  goal_translator (fn () => ()) (ref (Redblackmap.mkDict Term.compare)) tm

fun initialBranchWith read checkpoint (Cache {goal_terms, ...})
      (assumptions, conclusion) =
  let
    val from = goal_translator checkpoint goal_terms o read
    val _ = checkpoint ()
    val conclusion' = from conclusion
    (* Isabelle's blast queues a subgoal's premises in order, the oldest
       first (blast.ML:1259, 1274); a HOL goal lists its assumptions the
       newest first. *)
    val formulas =
      mkGoal conclusion' ::
        List.rev
          (mapMeasured checkpoint from assumptions)
  in
    formulas
  end

val initialBranchMeasured = initialBranchWith Lib.I
val initialGoalMeasured = initialBranchWith crossed
val initialBranch = initialBranchMeasured listUtil.no_checkpoint

fun proto_imp ((Const ({Thy = "min", Name = "==>"}, _) $ left) $ right) =
      SOME (left, right)
  | proto_imp _ = NONE

(* The type the binder's Skolem carries and the predicate. *)
fun dest_forall_body
      (Const ({Thy = "bool", Name = "!"}, [binder]) $ predicate) =
      SOME (encoded_atom_type binder, predicate)
  | dest_forall_body _ = NONE

fun apply_predicate_measured checkpoint predicate argument =
  (checkpoint ();
   case predicate of
       Abs (_, body) => subst_bound_measured checkpoint (argument, body)
     | _ => predicate $ argument)

(* A Skolem depends on the unknowns of the branch it is made on.  A rule
   template is converted once, for every branch, so its Skolems depend on
   [template_vars], which no branch has; each copy of the template puts
   the branch's unknowns there (see [rule_copier]). *)
val template_vars : var list = [ref NONE]

(* The premise's body and the Skolems standing for its binders, the
   outermost first. *)
fun skoPremMeasured checkpoint cache vars term =
  (checkpoint ();
   case dest_forall_body term of
       SOME (binder, predicate) =>
         let
           val skolem = Skolem (freshName cache "S", vars, binder)
           val _ = checkpoint ()
           val body = apply_predicate_measured checkpoint predicate skolem
           val (inner, skolems) =
             skoPremMeasured checkpoint cache vars body
         in
           (inner, skolem :: skolems)
         end
     | NONE => (term, []))

fun convertPremMeasured checkpoint term =
  let
    fun strip formula =
      (checkpoint ();
       case proto_imp formula of
           SOME (premise, rest) =>
             let val (hypotheses, conclusion) = strip rest
             in (premise :: hypotheses, conclusion) end
         | NONE => ([], formula))
    val (hypotheses, conclusion) = strip term
  in
    mkGoal conclusion :: hypotheses
  end

exception ElimBadConcl
exception ElimBadPrem

fun is_false_var term =
  case term of
      Var (v, _) =>
        (case !v of
             SOME False => true
           | _ => false)
    | _ => false

fun compute_canonical_data checkpoint fixed is_elim theorem =
  let
    val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
    val form =
      clasetRules.canonical_form_of_measured checkpoint kind theorem
    fun outer_vars tm =
      (checkpoint ();
       case total dest_forall tm of
           NONE => []
         | SOME (variable, body) => variable :: outer_vars body)
    val outer = outer_vars (concl (#thm form))
    (* A rule variable in head position is a hole, not a set: [?P x] is how
       the tableau asks for a predicate, and a membership there would leave a
       first-order problem no instantiation can solve. *)
    fun hole variable = boolSyntax.tmem variable outer
    val cross = crossed_with hole
    val term_map = ref (Redblackmap.mkDict Term.compare)
    val type_map = ref (Redblackmap.mkDict Type.compare)
    val from =
      translatorMeasured checkpoint
        {rigid_types = false, fresh_atom = NONE, rule_vars = outer,
         term_map = term_map, type_map = type_map, fixed = fixed}
    val stated = stated_crossed_with hole
    val premises =
      case #prems form of
          major :: minors =>
            if is_elim then
              from (stated major) ::
                mapMeasured checkpoint (from o cross) minors
            else mapMeasured checkpoint (from o cross) (#prems form)
        | [] => []
    val _ = checkpoint ()
    val conclusion =
      from ((if is_elim then cross else stated) (#concl form))
    (* A variable the statement binds and never uses has no cell yet; it
       gets one no step can reach, which reconstruction grounds. *)
    fun cell variable =
      case Redblackmap.peek (!term_map, variable) of
          SOME value => value
        | NONE => Var (ref NONE, untyped)
  in
    {outer = outer, hol_conclusion = #concl form,
     premises = premises, conclusion = conclusion,
     cells =
       let
         val cells =
           {terms = map cell outer,
            types = Redblackmap.listItems (!type_map)}
       in
         Portable.HOLSusp.delay (fn () => cells)
       end}
  end

(* The HOL side of a rule's conversion -- the canonical form, the
   membership crossing and the translation into prototerms -- is a
   function of the rule's statement, and a search meets the same rule
   again at every branch whose atom it indexes.  Isabelle rebuilds a rule
   from [Thm.prop_of] with no kernel inference (blast.ML:503); this port
   derives a canonical form and runs two conversions, which is affordable
   once for a rule and not once for an acquisition.  The memo is keyed on
   the statement because that is all the conversion reads, and every
   retrieval copies: the prototerms carry the mutable cells unification
   assigns, and the stored one must stay pristine. *)
type canonical_data =
  {outer : hol_term list,
   hol_conclusion : hol_term,
   premises : pterm list,
   conclusion : pterm,
   cells : cells Portable.HOLSusp.susp}

val canonical_memo :
  unit -> (bool * hol_term, canonical_data) Redblackmap.dict ref =
  memoUtil.per_thread (fn () =>
    ref (Redblackmap.mkDict
           (Portable.pair_compare (bool_compare, Term.compare))))

fun copy_canonical checkpoint
      ({outer, hol_conclusion, premises, conclusion, cells}
         : canonical_data) =
  let
    val copies = ref ([] : (var * var) list)

    fun copy_variable poll variable =
      (poll ();
       case findMeasured poll
              (fn (source, _) => source = variable) (!copies) of
           SOME (_, copy) => copy
         | NONE =>
             let
               val copy = ref NONE
               val _ = copies := (variable, copy) :: !copies
               val _ =
                 case !variable of
                     NONE => ()
                   | SOME term => copy := SOME (copy_term poll term)
             in
               copy
             end)

    and copy_term poll term =
      (poll ();
       case term of
           Const (name, args) =>
             Const (name, mapMeasured poll (copy_term poll) args)
         | Skolem (name, arguments, ty) =>
             Skolem
               (name, mapMeasured poll (copy_variable poll) arguments,
                copy_term poll ty)
         | Fvar (name, ty) => Fvar (name, copy_term poll ty)
         | Goal => Goal
         | False => False
         | Var (variable, ty) =>
             Var (copy_variable poll variable, copy_term poll ty)
         | Bound index => Bound index
         | Abs (name, body) => Abs (name, copy_term poll body)
         | left $ right => copy_term poll left $ copy_term poll right)
    val premises' = mapMeasured checkpoint (copy_term checkpoint) premises
    val conclusion' = copy_term checkpoint conclusion
    (* A cell no premise holds is copied afresh, and every other one is
       met again in [copies], however late the pairing is asked for.  That
       may be a later search's reconstruction, as the rule's template is
       kept: the search that made it has nothing to say then, and its
       budget may be spent. *)
    fun copy_cells () =
      let
        val {terms, types} = Portable.HOLSusp.force cells
        val copy = copy_term ignore
      in
        {terms = map copy terms,
         types = map (fn (ty, value) => (ty, copy value)) types}
      end
  in
    {outer = outer, hol_conclusion = hol_conclusion,
     premises = premises', conclusion = conclusion',
     cells = Portable.HOLSusp.delay copy_cells}
  end

(* Only hypothesis-free theorems are memoised.  A rule carrying
   hypotheses, such as one derived from a supplied fact with support, is
   converted afresh, in the search's goal: its hypotheses are the goal's
   assumptions, so a free variable they fix is the goal's Skolem for
   it, as in Isabelle, where a rule and a goal mentioning one Free
   mention one term.  A rule derived from an assumption about a goal
   relation [r] is about [r], not about a constant named r.  A cited
   hypothesis may fix a variable the goal itself does not mention.  Keep
   it in the same table, for other rules to use as a witness, but as a
   free variable: substitution with an equation between it and a goal
   parameter must eliminate the parameter, not the free variable that
   the other rules still mention.  Use a fresh name, as two HOL variables
   of different types can have the same name.  The rule's
   other free variables are its parameters, bound before it reaches
   here (clasetRules.generalise_parameters), and no copy of the rule
   renames a goal Skolem ([rule_copier]). *)
fun canonical_dataMeasured checkpoint (cache as Cache {goal_terms, ...})
      is_elim theorem =
  if not (List.null (Thm.hyp theorem)) then
    let
      fun fixed tm =
        (forget cache;
         case Redblackmap.peek (!goal_terms, tm) of
             SOME value => SOME value
           | NONE => SOME (fixed_translator checkpoint goal_terms tm))
    in compute_canonical_data checkpoint fixed is_elim theorem end
  else if isPrivate cache then
    compute_canonical_data checkpoint no_fixed is_elim theorem
  else
    let
      val _ = forget cache
      val key = (is_elim, Thm.concl theorem)
      val _ = checkpoint ()
    in
      case Redblackmap.peek (!(canonical_memo ()), key) of
          SOME data => copy_canonical checkpoint data
        | NONE =>
            let
              val data =
                compute_canonical_data checkpoint no_fixed is_elim theorem
              val stored = copy_canonical checkpoint data
            in
              canonical_memo () :=
                Redblackmap.insert (!(canonical_memo ()), key, stored);
              data
            end
    end

fun countTaken (Cache {taken, ...}) = taken := !taken + 1

fun convertIntroMeasured checkpoint cache vars theorem =
  let
    val {premises, conclusion, outer, cells, ...} =
      canonical_dataMeasured checkpoint cache false theorem
    val skolemised =
      mapMeasured checkpoint (skoPremMeasured checkpoint cache vars) premises
  in
    {origin = Stored {is_elim = false, theorem = theorem},
     pattern = mkGoal conclusion,
     premises =
       mapMeasured checkpoint (convertPremMeasured checkpoint o #1)
         skolemised,
     hidden_assumptions = mapMeasured checkpoint (fn _ => NONE) premises,
     provenance =
       Converted
         {instance =
            SOME {outer = outer, cells = cells, conclusion = NONE},
          eigens = map #2 skolemised}}
  end

fun convertIntro cache vars theorem =
  convertIntroMeasured (fn () => ()) cache vars theorem

(* Why an elimination rule is not used. *)
datatype elim_fault = Weak | IllFormed

(* A conversion: the rule, or why there is none. *)
datatype 'a conversion = Rule of 'a | Fault of elim_fault

fun report_fault cache theorem Weak =
      if traceUtil.enabled (cache_level cache) 1 then
        HOL_WARNING "blastRule" "convertElim"
          ("Ignoring weak elimination rule\n" ^ Parse.thm_to_string theorem)
      else ()
  | report_fault cache theorem IllFormed =
      traceUtil.trace (cache_level cache) 1
        (fn () =>
           "Ignoring ill-formed elimination rule:\n" ^
           "conclusion should be a variable\n" ^ Parse.thm_to_string theorem)

fun delete_concl_measured_from checkpoint _ [] =
      (checkpoint (); raise ElimBadPrem)
  | delete_concl_measured_from checkpoint assumption_index
      (formula :: formulas) =
      (checkpoint ();
       case formula of
           Goal $ value =>
             if is_false_var value then (formulas, NONE)
             else
               let
                 val (remaining, hidden) =
                   delete_concl_measured_from checkpoint
                     assumption_index formulas
               in
                 (formula :: remaining, hidden)
               end
         | Const ({Thy = "bool", Name = "~"}, _) $ value =>
             if is_false_var value then
               (formulas, SOME assumption_index)
             else
               let
                 val (remaining, hidden) =
                   delete_concl_measured_from checkpoint
                     (assumption_index + 1) formulas
               in
                 (formula :: remaining, hidden)
               end
         | _ =>
             let
               val (remaining, hidden) =
                 delete_concl_measured_from checkpoint
                   (assumption_index + 1) formulas
             in
               (formula :: remaining, hidden)
             end)

fun delete_concl_measured checkpoint formulas =
  delete_concl_measured_from checkpoint 0 formulas

fun elimConversionMeasured checkpoint cache vars theorem =
  let
    val data = canonical_dataMeasured checkpoint cache true theorem
    val outer = #outer data
    val hol_conclusion = #hol_conclusion data
    val premises = #premises data
    val conclusion = #conclusion data
    val _ = checkpoint ()
    val formula_variable =
      is_var hol_conclusion andalso
      type_of hol_conclusion = bool andalso
      member_term_measured checkpoint hol_conclusion outer
    val _ = if formula_variable then () else raise ElimBadConcl
    val false_var =
      case conclusion of
          Var (variable, _) => variable
        | _ => raise ElimBadConcl
    val (major, minors) =
      case premises of
          premise :: rest => (premise, rest)
        | [] => raise ElimBadConcl
    val _ = false_var := SOME False
    fun convert premise =
      let
        val (body, skolems) = skoPremMeasured checkpoint cache vars premise
        val (formulas, hidden) =
          delete_concl_measured checkpoint
            (convertPremMeasured checkpoint body)
      in
        (formulas, hidden, skolems)
      end
  in
    let val converted = mapMeasured checkpoint convert minors
    in Rule
      {origin = Stored {is_elim = true, theorem = theorem},
       pattern = major,
       premises = mapMeasured checkpoint #1 converted,
       hidden_assumptions = mapMeasured checkpoint #2 converted,
       provenance =
         Converted
           {instance =
              SOME {outer = outer, cells = #cells data,
                    conclusion = SOME hol_conclusion},
            eigens = map #3 converted}}
    end
  end
  handle ElimBadPrem => Fault Weak
       | ElimBadConcl => Fault IllFormed

fun convertElim cache vars theorem =
  case elimConversionMeasured (fn () => ()) cache vars theorem of
      Rule rule => SOME rule
    | Fault fault => (report_fault cache theorem fault; NONE)

fun bucket entries key =
  case Redblackmap.peek (entries, key) of
      NONE => []
    | SOME values => values

(* A formula a lookup misses, with its key and whether it holds an
   unknown: a formula without any is its own shape. *)
datatype lookup_result =
    Cached of templates
  | Uncached of {key : cache_key, unknown : bool}

(* The cache keeps two generations of at most [cache_capacity] entries
   and rule templates each.  When the newer fills, it becomes the older
   and the older is let go; a hit in the older moves its entry to the
   newer.  A search so keeps the formulas it keeps returning to, but not
   every formula it ever acquired rules for: kept, those grow the heap
   with the search until collection dominates it and starves the thread
   that would interrupt it. *)
val cache_capacity = 4096

fun insert_entry (Cache {contents, recent, ...}) key entry =
  let
    val _ = recent := SOME entry
    val {entries, older, templates} = !contents
    val size = 1 + #size (entry : entry)
    val (entries, older, templates) =
      if templates + size > cache_capacity then
        (Redblackmap.mkDict cache_key_compare, entries, 0)
      else (entries, older, templates)
  in
    contents :=
      {entries =
         Redblackmap.insert (entries, key, entry :: bucket entries key),
       older = older, templates = templates + size}
  end

(* A literal a branch keeps is looked up again at every step, and when no
   rule applies to it the net would be asked again each time.  Such
   formulas are kept apart from the entries, at most [absent_per_key] of
   the newest under each key and [cache_capacity] in all, and a lookup
   asks them first. *)
val absent_per_key = 16

fun take_at_most count items =
  List.take (items, count) handle Subscript => items

fun remember_absent (Cache {absent, ...}) key item =
  let
    val {buckets, count} = !absent
    val (buckets, count) =
      if count >= cache_capacity then
        (Redblackmap.mkDict cache_key_compare, 0)
      else (buckets, count)
  in
    absent :=
      {buckets =
         Redblackmap.insert
           (buckets, key,
            item :: take_at_most (absent_per_key - 1) (bucket buckets key)),
       count = count + 1}
  end

(* Whether a formula has pseudo-rules ([pseudoRulesMeasured]). *)
fun has_pseudo_rules safe formula =
  safe andalso isGoal formula andalso
  (isSome (proto_imp (rand formula)) orelse
   isSome (dest_forall_body (rand formula)))

(* A hit is an entry made at the formula's shape.  A formula without
   unknowns is its own shape, so the entry last made or hit is the
   formula's if its shape is the formula itself.  Measured lookup polls
   once for every visited member of the bucket, and as it reads the
   formula. *)
fun cachedWith measured checkpoint
      (cache as Cache {contents, absent, recent, hits, ...}) safe vars
      formula =
  let
    fun poll () = if measured then checkpoint () else ()
    val equal = if measured then aconvMeasured checkpoint else aconv
    fun same_vars (left, right) =
      Portable.pointer_eq (left, right) orelse
      ListPair.allEq (fn pair => (poll (); op = pair)) (left, right)
    fun same_formula (safe', shape) =
      safe' = safe andalso same_shape measured checkpoint (shape, formula)
    fun matches ({safe = safe', shape, ...} : entry) =
      (poll (); same_formula (safe', shape))
    fun rules_of ({last, remake = NONE, ...} : entry) = #rules (!last)
      | rules_of {last, remake = SOME remake, ...} =
          let val {formula = made_from, vars = made_with, rules} = !last
          in
            if same_vars (made_with, vars) andalso equal (made_from, formula)
            then rules
            else
              let val rules = remake checkpoint formula
              in
                last := {formula = formula, vars = vars, rules = rules};
                rules
              end
          end
    fun hit entry =
      (hits := !hits + 1; recent := SOME entry;
       Cached {rules = rules_of entry, size = #size entry})
    fun lookup () =
      let
        val (key, unknown) =
          shape_hash (isPrivate cache) measured checkpoint safe formula
        val {entries, older, ...} = !contents
      in
        if List.exists (fn item => (poll (); same_formula item))
             (bucket (#buckets (!absent)) key)
        then Cached {rules = seq.empty, size = 0}
        else
          case List.find matches (bucket entries key) of
              SOME entry => hit entry
            | NONE =>
                case List.find matches (bucket older key) of
                    NONE => Uncached {key = key, unknown = unknown}
                  | SOME entry => (insert_entry cache key entry; hit entry)
      end
  in
    case !recent of
        SOME (entry as {safe = safe', shape, ...}) =>
          if safe' = safe andalso Portable.pointer_eq (shape, formula) then
            hit entry
          else lookup ()
      | NONE => lookup ()
  end

(* A rigid type variable of the goal may be one [Type.gen_tyvar] made,
   such as the type of a fact's schematic view.  Decoding its name
   re-creates a type variable that already exists, so it does not
   repeat the complaint [Type.mk_vartype] makes about a name
   [Lexis.allowed_user_type_var] rejects.  Turning the complaint off
   costs more than the decoding, so only those names do. *)
val quiet_vartype =
  HOLFlags.with_bflags [(Type.vartype_fmt_complaint, false)] Type.mk_vartype

fun decode_vartype name =
  if Lexis.allowed_user_type_var name then Type.mk_vartype name
  else quiet_vartype name

(* The constructor-pair query: the formula as a HOL equation, to the
   depth the static lookup reads, its unknowns tracked as the query's
   metas.  Rigid goal types decode to named type variables; only the
   generated ones stand for type metas. *)
fun pair_query_measured checkpoint measured body =
  let
    val depth = 3
    val decoded = ref []
    val variables = ref []
    val qvars = ref Term.empty_tmset

    fun strip term =
      let
        fun collect (left $ right, args) =
              (checkpoint (); collect (left, right :: args))
          | collect result = (checkpoint (); result)
      in
        collect (term, [])
      end

    fun poll_head (left $ _) = (checkpoint (); poll_head left)
      | poll_head term = (checkpoint (); term)

    val query_head = if measured then poll_head else blastTerm.head_of

    fun find_decoded variable entries =
      Option.map #2
        (findMeasured checkpoint (fn (key, _) => key = variable) entries)

    fun decode term =
      (checkpoint ();
       case term of
           Fvar (name, _) => decode_vartype name
         | Var (variable, _) =>
             (case !variable of
                  SOME value => decode value
                | NONE =>
                    (case find_decoded variable (!decoded) of
                         SOME ty => ty
                       | NONE =>
                           let val ty = Type.gen_tyvar ()
                           in
                             decoded := (variable, ty) :: !decoded;
                             ty
                           end))
         | _ =>
             let
               val (head, args) = strip term
             in
               case head of
                   Const ({Thy, Name}, []) =>
                     Type.mk_thy_type
                       {Thy = Thy, Tyop = Name,
                        Args = mapMeasured checkpoint decode args}
                 | _ => Type.gen_tyvar ()
             end)

    fun constant (name, proto_args) =
      (checkpoint ();
       let
         val (generic, generic_vars) = generic_info name
               fun substitutions ([], []) = []
                 | substitutions (variable :: variables, arg :: args) =
                     (checkpoint ();
                      (variable |-> decode arg) ::
                        substitutions (variables, args))
                 | substitutions _ = []
               val subst = substitutions (generic_vars, proto_args)
               val _ = checkpoint ()
         in
           mk_thy_const
             {Thy = #Thy name, Name = #Name name,
              Ty = Type.type_subst subst generic}
         end)

    fun unknown expected term head =
      case head of
          Var _ =>
            (case findMeasured checkpoint
               (fn (key, tm) =>
                 aconvMeasured checkpoint (key, term) andalso
                 type_of tm = expected) (!variables) of
                 SOME (_, tm) => tm
               | NONE =>
                   let val tm = genvar expected
                   in
                     variables := (term, tm) :: !variables;
                     qvars := HOLset.add (!qvars, tm);
                     tm
                   end)
        | _ => genvar expected

    fun build expected 0 term =
          (checkpoint (); unknown expected term (query_head term))
      | build expected level term =
          (checkpoint ();
           (case strip term of
                (Const (name, proto_args), actual_args) =>
                  let
                    fun apply (head, []) = head
                      | apply (head, arg :: args) =
                          let
                            val _ = checkpoint ()
                            val (domain, _) = Type.dom_rng (type_of head)
                            val arg' = build domain (level - 1) arg
                            val _ = checkpoint ()
                          in
                            apply (mk_comb (head, arg'), args)
                          end
                    val result =
                      apply (constant (name, proto_args), actual_args)
                    val _ = checkpoint ()
                  in
                    if type_of result = expected then result
                    else genvar expected
                  end
              (* A Skolem term, which a goal's free variable also
                 becomes, and a free variable are rigid. *)
              | (Fvar (name, _), []) => mk_var (name, expected)
              | (Skolem (name, _, _), []) => mk_var (name, expected)
              | (head, _) =>
                  (* A measured query polls while walking to the head. *)
                  unknown expected term
                    (if measured then poll_head term else head))
           handle HOL_ERR _ => genvar expected)
  in
    {q = build bool depth body, qvars = !qvars,
     flexible_type = Type.is_gen_tyvar}
  end

val membership_name = {Thy = "bool", Name = "IN"}

(* Only an equation can be a constructor clash. *)
fun equation_measured checkpoint term =
  let
    fun spine (left $ _) count = (checkpoint (); spine left (count + 1))
      | spine head count = (head, count)
  in
    case spine term 0 of
        (Const ({Thy = "min", Name = "="}, _), 2) => true
      | _ => false
  end

(* The formula as the static index reads it ([clasetNet.view]), without
   building a HOL term: to depth three below a literal's top and two below
   a goal's, its constants labelled and its Skolem and free-variable atoms
   opaque; an unknown, any other head, and whatever lies deeper are
   schematic.  Assignments are not followed, so a position an unknown
   holds is schematic whatever it has been given.  [applied] spells a
   membership as the application it is ([compound_membership]).  At the
   top, an application of an atom is read with the atom opaque, its
   arguments last first ([Rigid]), and as the membership it may spell
   ([Crossing], [rigid_arguments]). *)
datatype query_position =
    At of pterm * int * bool
  | Spine of KernelSig.kernelname * pterm list * int * bool
  | Rigid of pterm list * int
  | Crossing of pterm * pterm list * int

fun query_view checkpoint position =
  let
    fun strip term =
      let
        fun collect (left $ right, args) =
              (checkpoint (); collect (left, right :: args))
          | collect result = (checkpoint (); result)
      in
        collect (term, [])
      end
    fun spine (name, [], _, _) = clasetNet.Constant name
      | spine (name, last :: front, level, applied) =
          clasetNet.Application
            (Spine (name, front, level, applied),
             At (last, level - 1, applied))
  in
    checkpoint ();
    case position of
        Spine shape => spine shape
      | Rigid ([], _) => clasetNet.Opaque
      | Rigid (last :: front, level) =>
          clasetNet.Application
            (Rigid (front, level), At (last, level - 1, false))
      | Crossing (item, front, level) =>
          clasetNet.Application
            (Spine (membership_name, [item], level, false),
             Rigid (front, level - 1))
      | At (_, 0, _) => clasetNet.Schematic
      | At (term, level, applied) =>
          (case strip term of
               (Const (name, _), [item, set]) =>
                 if applied andalso name = membership_name then
                   clasetNet.Application
                     (At (set, level - 1, true), At (item, level - 1, true))
                 else spine (name, [set, item], level, applied)
             | (Const (name, _), args) =>
                 spine (name, List.rev args, level, applied)
             | (Fvar _, []) => clasetNet.Opaque
             | (Skolem _, []) => clasetNet.Opaque
             | _ => clasetNet.Schematic)
  end

fun pseudoRulesMeasured checkpoint cache formula =
  if not (isGoal formula) then []
  else
    let
      val _ = checkpoint ()
      val body = rand formula
    in
      case proto_imp body of
          SOME (premise, conclusion) =>
            [{origin = ImpIntro, pattern = formula,
              premises = [[mkGoal conclusion, premise]],
              hidden_assumptions = [NONE],
              provenance = Converted {instance = NONE, eigens = [[]]}}]
        | NONE =>
            (checkpoint ();
             case dest_forall_body body of
                 SOME (binder, predicate) =>
                   let
                     val skolem =
                       Skolem (freshName cache "S", template_vars, binder)
                     val _ = checkpoint ()
                     val applied =
                       apply_predicate_measured checkpoint predicate skolem
                   in
                     [{origin = AllIntro, pattern = formula,
                       premises = [[mkGoal applied]],
                       hidden_assumptions = [NONE],
                       provenance =
                         Converted {instance = NONE, eigens = [[skolem]]}}]
                   end
               | NONE => [])
    end

fun isVarForm (Var _) = true
  | isVarForm (Const (name, _) $ Var _) =
      name = {Thy = "bool", Name = "~"}
  | isVarForm _ = false

(* The declaration indices of the two safe partitions are disjoint. *)
fun merge_candidates [] right = right
  | merge_candidates left [] = left
  | merge_candidates (left as (first as (tag1, _)) :: rest1)
                     (right as (second as (tag2, _)) :: rest2) =
      if clasetRules.compare_tag (tag1, tag2) = GREATER then
        second :: merge_candidates left rest2
      else first :: merge_candidates rest1 right

(* Both lists are in declaration order; a rule both retrieve is kept once. *)
fun union_candidates [] right = right
  | union_candidates left [] = left
  | union_candidates (left as (first as (tag1, _)) :: rest1)
                     (right as (second as (tag2, _)) :: rest2) =
      case clasetRules.compare_tag (tag1, tag2) of
          LESS => first :: union_candidates rest1 right
        | GREATER => second :: union_candidates left rest2
        | EQUAL => first :: union_candidates rest1 rest2

(* The index is keyed on the rules as stated.  Blast holds a membership in
   a compound set, [p IN UNCURRY f], where the rules about the set are
   stated applied, [UNCURRY c p], and the crossing does not reach across a
   compound head; so such a literal is looked up applied as well, as the
   classical engine looks a goal up in each of its spellings
   ([clasetGoal.lookup_spellings]).  The unifier then meets the two.  A
   query is only a key, so the spelling is the view's, not proved. *)
fun membership_set ((Const (name, _) $ _) $ set) =
      if name = membership_name then SOME (head_of set) else NONE
  | membership_set _ = NONE

fun compound_membership body =
  case membership_set body of SOME (Const _) => true | _ => false

(* A membership in an unknown set, [x IN ?s], or its negation. *)
fun unknown_membership body =
  case body of
      Const ({Thy = "bool", Name = "~"}, _) $ negated =>
        (case membership_set negated of SOME (Var _) => true | _ => false)
    | _ => (case membership_set body of SOME (Var _) => true | _ => false)

(* The arguments, last first, of an application of a Skolem or free
   variable.  Read as schematic, it would retrieve every rule.  Isabelle's
   blast keys the atom as a constant or a free, and so retrieves only the
   rules with a variable there.  [unify] meets [h a1 ... an] as it stands,
   where only a variable or [h] itself heads a pattern that unifies, and as
   the membership [an IN h a1 ... a(n-1)] it may spell
   ([blastTerm.meeting]), where only a set with a variable or [h] at its
   head does; the index reads both.  The head is read before any
   argument is collected, since most bodies have none of these heads,
   and without polling: a body read otherwise costs the lookup what it
   did before, and [query_view] polls along the spine it walks. *)
fun rigid_arguments body =
  let
    fun rigid (left $ _) = rigid left
      | rigid (Skolem _) = true
      | rigid (Fvar _) = true
      | rigid _ = false
    fun last_first (left $ right) = right :: last_first left
      | last_first _ = []
  in
    case body of
        _ $ _ => if rigid body then SOME (last_first body) else NONE
      | _ => NONE
  end

(* The claset's candidates for [body] in [part], read at [position]. *)
fun select_candidates private checkpoint goal part position pair_query =
  if goal then
    clasetLib.unify_intro_candidates_measured checkpoint part
      (query_view checkpoint) position
  else
    (if private then clasetLib.unify_elim_candidates_fresh
     else clasetLib.unify_elim_candidates_with)
      {checkpoint = checkpoint, derive = listUtil.no_checkpoint}
      part (query_view checkpoint) position
      (if clasetLib.has_distinct_rules part then pair_query else NONE)

(* Static queries see the immutable spine of their argument, never the
   assignments (query_view). Check all answers, in order, and the number
   of polls made by each lookup. The generated pair index is
   deliberately excluded. *)
fun observed_select (cache as Cache {checks, ...}) checkpoint
                    goal part position claset pair_query =
  let
    fun select poll cs =
      select_candidates (isPrivate cache) poll goal (part cs) position
        pair_query
  in
    if not (isSome (!checks)) then select checkpoint claset
    else
      let
        (* The unmetered lookup takes a different sorting path. *)
        val plain = Portable.pointer_eq (checkpoint, listUtil.no_checkpoint)
        val cost = ref 0
        fun count () = (checkpoint (); cost := !cost + 1)
        fun read poll = select (if plain then listUtil.no_checkpoint else poll)
        val result = read count claset
        fun same ((tag, (elim, th)), (tag', (elim', th'))) =
          tag = tag' andalso elim = elim' andalso Portable.pointer_eq (th, th')
        exception Longer
        fun matches cs =
          let
            val left = ref (!cost)
            fun poll () =
              if !left = 0 then raise Longer else left := !left - 1
            val items = read poll cs
          in !left = 0 andalso ListPair.allEq same (result, items) end
          handle Longer => false
      in
        recordCheck cache result matches; result
      end
  end

fun candidatesMeasured ({checkpoint, ...} : monitor) measured
      cache claset safe formula =
  if not (isGoal formula) andalso isVarForm formula then []
  else
    let
      val first =
        if safe then clasetLib.safe0_part else clasetLib.unsafe_part
      val distinct = clasetLib.has_distinct_rules (first claset)
      val goal = isGoal formula
      val body = if goal then rand formula else formula
      val depth = if goal then 2 else 3
      (* Only the safe zero-premise partition can hold constructor
         clashes, and only an equation can be one. *)
      val pair_query =
        if goal orelse not distinct then NONE
        else
          let
            val normal =
              if measured then blastTerm.normMeasured checkpoint body
              else blastTerm.norm body
          in
            if equation_measured checkpoint normal then
              (forget cache;
               SOME (pair_query_measured checkpoint measured normal))
            else NONE
          end
      val _ = if goal then () else remember cache
        (fn cs => clasetLib.has_distinct_rules (first cs) = distinct)
      fun select_at position part =
        observed_select cache checkpoint goal part position
          claset pair_query
      val select =
        case rigid_arguments body of
            SOME (arguments as last :: front) =>
              (fn part =>
                 union_candidates (select_at (Rigid (arguments, depth)) part)
                   (select_at (Crossing (last, front, depth)) part))
          | _ =>
              if compound_membership body then
                fn part =>
                  union_candidates (select_at (At (body, depth, false)) part)
                    (select_at (At (body, depth, true)) part)
              else select_at (At (body, depth, false))
      val initial = select first
      val order = clasetRules.candidate_order_measured checkpoint
    in
      (* Each partition is already ordered, so merging suffices.  A
         measured lookup sorts instead, polling at each comparison. *)
      if safe then
        let val later = select clasetLib.safep_part
        in
          if measured then order (appendMeasured checkpoint initial later)
          else merge_candidates initial later
        end
      else if measured then order initial
      else initial
    end

(* A membership in an unknown set is the application [?s x], as
   Isabelle's blast holds [?P x], and a rule about any application meets
   it: [kB c0] proves the goal [c0 IN ?P], and closes [~(c0 IN ?P)]
   swapped.  Isabelle's [x : ?s] has a constant at its head and meets
   none of them, and in HOL4 every set goal's [x NOTIN ?s] is such a
   membership: taken apart by those rules, or kept among the unsafe
   formulas for them, it multiplies the search (set_theory_L44 and L48
   by 1.6 in time).  So the reading only closes the formula, and only
   one that no unsafe rule takes apart as stated: those its applied
   reading retrieves and its stated one does not, with no premises, are
   its unsafe rules ([acquireWith]), as Isabelle's [?P x] has every rule
   that closes it. *)
fun closingCandidatesMeasured ({checkpoint, ...} : monitor) measured
      claset formula =
  let
    val goal = isGoal formula
    val body = if goal then rand formula else formula
  in
    if not (unknown_membership body) then []
    else
      let
        val depth = if goal then 2 else 3
        (* Only a rule with no premises closes, and none in [safep]
           has none. *)
        val parts =
          [clasetLib.safe0_part claset, clasetLib.unsafe_part claset]
        fun read applied =
          List.foldl
            (fn (part, sofar) =>
               union_candidates sofar
                 (select_candidates false checkpoint goal part
                    (At (body, depth, applied)) NONE))
            [] parts
        val stated = read false
        fun known (tag, _) =
          List.exists
            (fn (other, _) => clasetRules.compare_tag (tag, other) = EQUAL)
            stated
        val extra = List.filter (not o known) (read true)
      in
        if measured then clasetRules.candidate_order_measured checkpoint extra
        else extra
      end
  end

(* Rule variables are assigned destructively and off-trail by unify.
   Templates stay pristine ([ruleTemplate]), and every acquisition gets
   fresh rule variables and fresh rule-local Skolems: the Skolems a
   template's conversion made, which depend on [template_vars] and get
   the branch's unknowns.  Every other Skolem in a template is the goal's
   or the formula's, met by a rule carrying hypotheses or by a
   pseudo-rule, and stays shared with the branch, as do the branch's
   variables. *)
datatype 'a skolem_names =
    NameList of (string * 'a) list
  | NameTable of (string, 'a) Redblackmap.dict

fun rule_copier checkpoint measured cache vars =
  let
    val variable_copies = ref ([] : (var * var) list)
    val skolem_copies = ref (NameList [])
    (* A template holds one object for each type ([leave_types_out]), and
       a copy copies each once. *)
    val type_copies = ref ([] : (pterm * pterm) list)
    val instantiation_copies = ref ([] : (pterm list * pterm list) list)

    fun copy_of key ((known, copy) :: rest) =
          if Portable.pointer_eq (known, key) then SOME copy
          else copy_of key rest
      | copy_of _ [] = NONE

    fun variable_member value =
      existsMeasured checkpoint (fn other => value = other)

    fun find_variable variable entries =
      Option.map #2
        (findMeasured checkpoint
           (fn (source, _) => source = variable) entries)

    fun lookup name names =
      case names of
          NameList entries =>
            Option.map #2
              (findMeasured checkpoint
                 (fn (source, _) => source = name) entries)
        | NameTable entries => Redblackmap.peek (entries, name)

    (* Small collections stay association lists.  A measured copy always
       uses the list, polling at each visited entry. *)
    fun insert (entry as (name, value)) names =
      case names of
          NameTable entries =>
            NameTable (Redblackmap.insert (entries, name, value))
        | NameList entries =>
            if measured orelse length entries < 8 then
              NameList (entry :: entries)
            else
              NameTable
                (Redblackmap.insertList
                   (Redblackmap.mkDict String.compare, entry :: entries))

    (* A variable copied before is not one of [vars]: look there first. *)
    fun copy_variable variable =
      (checkpoint ();
       case find_variable variable (!variable_copies) of
           SOME copy => copy
         | NONE =>
             if variable_member variable vars then variable
             else
               let
                 val copy = ref NONE
                 val _ =
                   variable_copies :=
                     (variable, copy) :: !variable_copies
                 val _ =
                   case !variable of
                       NONE => ()
                     | SOME term => copy := SOME (copy_term term)
               in
                 copy
               end)

    and copy_skolem name =
      (checkpoint ();
       case lookup name (!skolem_copies) of
           SOME copy => copy
         | NONE =>
             let
               val copy = freshName cache "S"
             in
               skolem_copies := insert (name, copy) (!skolem_copies);
               copy
             end)

    (* A type is copied only where it holds a cell to copy, and is
       shared elsewhere.  An unknown the branch keeps keeps its type, and
       so does a Skolem the template shares with the branch. *)
    and copy_term term =
      (checkpoint ();
       case term of
           Const (name, args) =>
             let val args' = copy_instantiation args
             in
               if Portable.pointer_eq (args, args') then term
               else Const (name, args')
             end
         | Skolem (name, arguments, ty) =>
             if Portable.pointer_eq (arguments, template_vars) then
               Skolem (copy_skolem name, vars, copy_type ty)
             else Skolem (name, copy_variables arguments, ty)
         | Fvar (name, ty) =>
             let val ty' = copy_type ty
             in
               if Portable.pointer_eq (ty, ty') then term
               else Fvar (name, ty')
             end
         | Goal => Goal
         | False => False
         | Var (variable, ty) =>
             let val copy = copy_variable variable
             in
               if copy = variable then term
               else Var (copy, copy_type ty)
             end
         | Bound index => Bound index
         | Abs (name, body) => Abs (name, copy_term body)
         | left $ right => copy_term left $ copy_term right)

    and copy_type (ty as Goal) = ty
      | copy_type ty =
          case copy_of ty (!type_copies) of
              SOME copy => copy
            | NONE =>
                let val copy = copy_type_walk ty
                in type_copies := (ty, copy) :: !type_copies; copy end

    and copy_type_walk ty =
          (checkpoint ();
           case ty of
               Var (variable, _) =>
                 let val copy = copy_variable variable
                 in if copy = variable then ty else Var (copy, untyped) end
             | left $ right =>
                 let
                   val left' = copy_type_walk left
                   val right' = copy_type_walk right
                 in
                   if Portable.pointer_eq (left, left') andalso
                      Portable.pointer_eq (right, right') then ty
                   else left' $ right'
                 end
             | _ => ty)

    and copy_instantiation [] = []
      | copy_instantiation args =
          case copy_of args (!instantiation_copies) of
              SOME copy => copy
            | NONE =>
                let val copy = copy_types args
                in
                  instantiation_copies :=
                    (args, copy) :: !instantiation_copies;
                  copy
                end

    and copy_types [] = []
      | copy_types (types as ty :: rest) =
          let
            val _ = checkpoint ()
            val ty' = copy_type ty
            val rest' = copy_types rest
          in
            if Portable.pointer_eq (ty, ty') andalso
               Portable.pointer_eq (rest, rest') then types
            else ty' :: rest'
          end

    and copy_variables variables =
      mapMeasured checkpoint copy_variable variables

    fun copy_premise terms = mapMeasured checkpoint copy_term terms

    fun copy_premises premises =
      mapMeasured checkpoint copy_premise premises

    (* A template's own cells are copied; the branch's are kept. *)
  in
    fn ({origin, pattern, premises, hidden_assumptions, provenance}
          : tableau_rule) =>
      (checkpoint ();
       variable_copies := [];
       type_copies := [];
       instantiation_copies := [];
       {origin = origin,
        pattern = copy_term pattern,
        premises = copy_premises premises,
        hidden_assumptions = hidden_assumptions,
        provenance =
          Copied
            {pattern = pattern, premises = premises,
             source = provenance}})
  end

(* A rule with neither variable cells nor Skolem names can be used
   directly.  A template is classified on its first ordinary cache hit. *)
fun shareable_rule ({pattern, premises, ...} : tableau_rule) =
  let
    fun shareable (Var _) = false
      | shareable (Skolem _) = false
      | shareable (Const (_, args)) = List.all shareable args
      | shareable (Abs (_, body)) = shareable body
      | shareable (left $ right) = shareable left andalso shareable right
      | shareable _ = true
  in
    shareable pattern andalso List.all (List.all shareable) premises
  end

fun template rule : template =
  (rule, Portable.HOLSusp.delay (fn () => shareable_rule rule))

fun introductions checkpoint cache vars formula : offer =
  {rules = seq.fromList
     (map template (pseudoRulesMeasured checkpoint cache formula)),
   copy = rule_copier checkpoint true cache vars o #1}

(* A rule's conversion is a function of the rule alone: its Skolems
   depend on [template_vars], which each copy replaces with the branch's
   unknowns.  So a rule is converted once, and every search, at every
   depth and on every branch, copies that one template, which no search
   assigns.  Templates are found by the rule's claset tag, and are the
   rule's while it is the same theorem.  A rule carrying hypotheses is
   converted in its own search's goal ([canonical_dataMeasured]), afresh
   for every acquisition, and is not kept here.

   A claset numbers its declarations down from ~1, so the templates are
   kept in a table read at the tag's index ([template_slot]) and grown as
   indices appear.  A slot holds the templates of every weight and kind
   of rule under its index. *)
type template_entry =
  {weight : int, is_elim : bool, known : (thm * template conversion) list}

val rule_templates =
  memoUtil.per_thread (fn () =>
    ref (Array.array (0, []) : template_entry list Array.array))

fun template_slot index =
  if index < 0 then ~2 * index - 1 else 2 * index

fun slot_templates slot =
  let val table = !(rule_templates ())
  in
    if slot < Array.length table then Array.sub (table, slot) else []
  end

fun store_templates slot entries =
  let
    val table = !(rule_templates ())
    val table =
      if slot < Array.length table then table
      else
        let
          val grown =
            Array.array (Int.max (slot + 1, 2 * Array.length table), [])
        in
          Array.copy {src = table, dst = grown, di = 0};
          rule_templates () := grown;
          grown
        end
  in
    Array.update (table, slot, entries)
  end

(* Clasets built apart can give one tag to different theorems; the
   newest few are kept. *)
val templates_per_tag = 4

(* A minor premise [!xs. ... ==> t = x ==> ... ==> P] of an elimination,
   with [x] one of [xs] and not free in [t], hands the branch a parameter
   [x] and an equation the search substitutes away at once, [x] by [t]:
   Isabelle's blast substitutes such a hypothesis as it meets it
   (blast.ML:692--790), and so does [blastSearch]'s [HypSubst].  The
   premise is taken with the substitution made, [!xs'. ... ==> P[t/x]],
   so the branch gets the substituted formulas directly, with no
   parameter, equation or substitution step.  [vimageE] is one such rule:
   its [f a = x] leaves [f a IN B]. *)
fun parameter_equation parameters hypothesis =
  let
    fun parameter (side, other) =
      boolSyntax.tmem side parameters andalso
      not (Term.free_in side other)
  in
    (* The left side first, as [HypSubst] orients. *)
    case total boolSyntax.dest_eq hypothesis of
        SOME (left, right) =>
          if parameter (left, right) then
            SOME (left, Thm.SYM (Thm.ASSUME hypothesis))
          else if parameter (right, left) then
            SOME (right, Thm.ASSUME hypothesis)
          else NONE
      | NONE => NONE
  end

(* The minor premise with one parameter equation substituted, and a
   proof of the premise from it. *)
fun substitute_parameter minor =
  let
    val (parameters, body) = boolSyntax.strip_forall minor
    val (hypotheses, conclusion) = boolSyntax.strip_imp body
    fun split _ [] = NONE
      | split earlier (hypothesis :: later) =
          case parameter_equation parameters hypothesis of
              SOME (parameter, equation) =>
                SOME (parameter, equation, rev earlier, later)
            | NONE => split (hypothesis :: earlier) later
  in
    case split [] hypotheses of
        NONE => NONE
      | SOME (parameter, equation, earlier, later) =>
          let
            (* [equation] proves [t = x]. *)
            val value = boolSyntax.lhs (Thm.concl equation)
            val instantiate = Term.subst [parameter |-> value]
            val kept = earlier @ later
            val remaining =
              List.filter (not o Term.aconv parameter) parameters
            val substituted =
              boolSyntax.list_mk_forall
                (remaining,
                 boolSyntax.list_mk_imp
                   (map instantiate kept, instantiate conclusion))
            val template = boolSyntax.list_mk_imp (kept, conclusion)
            val restated =
              Thm.SUBST [parameter |-> equation] template
                (Drule.SPECL remaining (Thm.ASSUME substituted))
            val undischarged =
              Lib.funpow (length kept) Drule.UNDISCH restated
          in
            SOME
              (substituted,
               Thm.GENL parameters
                 (List.foldr (Lib.uncurry Thm.DISCH) undischarged
                    hypotheses))
          end
  end

(* All of a minor premise's parameter equations substituted, with a
   proof of the premise from the result. *)
fun substitute_parameters minor =
  case substitute_parameter minor of
      NONE => NONE
    | SOME (substituted, proof) =>
        case substitute_parameters substituted of
            NONE => SOME (substituted, proof)
          | SOME (further, further_proof) =>
              SOME (further, Drule.PROVE_HYP further_proof proof)

(* An elimination with its minor premises' parameter equations
   substituted; the theorem itself where it has none, or where a
   hypothesis shares a name with one of its outer variables. *)
fun elim_with_parameters_substituted theorem =
  let
    val (outer, body) = boolSyntax.strip_forall (Thm.concl theorem)
    val premises = #1 (boolSyntax.strip_imp body)
    val minors = case premises of _ :: minors => minors | [] => []
    val changes = map substitute_parameters minors
    fun in_hypotheses variable =
      List.exists (Term.free_in variable) (Thm.hyp theorem)
  in
    if not (List.exists Option.isSome changes) orelse
       List.exists in_hypotheses outer
    then theorem
    else
      let
        val undischarged =
          Lib.funpow (length premises) Drule.UNDISCH
            (Drule.SPECL outer theorem)
        val restated =
          ListPair.foldl
            (fn (SOME (_, proof), _, theorem) =>
                  Drule.PROVE_HYP proof theorem
              | (NONE, _, theorem) => theorem)
            undischarged (changes, minors)
        val minors' =
          ListPair.map
            (fn (SOME (substituted, _), _) => substituted
              | (NONE, minor) => minor)
            (changes, minors)
      in
        Thm.GENL outer
          (List.foldr (Lib.uncurry Thm.DISCH) restated
             (hd premises :: minors'))
      end
  end

(* The unifier compares an unknown's type only where the unknown heads
   an application ([blastTerm.unify]).  An unknown of a rule that heads
   none of the rule's applications, nor stands for a set a membership
   unfolds into one, meets no head through the rule, so its template
   leaves its type out, and no copy carries one.  An unknown of a
   function type keeps it: the branch can apply it later, as [allI]
   applies the predicate of [!x. ?Q x], read [$! ?Q]. *)
fun heading_unknowns ({pattern, premises, ...} : tableau_rule) =
  let
    fun add (Var (variable, _)) heads =
          if List.exists (fn head => head = variable) heads then heads
          else variable :: heads
      | add _ heads = heads
    fun walk term heads =
      case term of
          (Const (name, _) $ item) $ set =>
            if name = membership_name then
              walk item (walk set (add (head_of set) heads))
            else walk_application term heads
        | _ $ _ => walk_application term heads
        | Abs (_, body) => walk body heads
        | _ => heads
    and walk_application term heads =
      let
        fun spine (function $ argument) heads =
              spine function (walk argument heads)
          | spine head heads = walk head (add head heads)
      in
        spine term heads
      end
  in
    List.foldl
      (fn (premise, heads) =>
         List.foldl (fn (term, heads) => walk term heads) heads premise)
      (walk pattern []) premises
  end

fun function_type ((Const ({Thy = "min", Name = "fun"}, _) $ _) $ _) = true
  | function_type _ = false

(* Every copy of a template copies the types it holds ([rule_copier]),
   once for each distinct type object, so the template holds one object
   for each type: a constant's instantiation, or an atom's type. *)
fun leave_types_out (rule as {origin, pattern, premises, hidden_assumptions,
                              provenance} : tableau_rule) =
  let
    val heads = heading_unknowns rule
    val types = ref ([] : pterm list)
    val instantiations = ref ([] : pterm list list)
    fun share ty =
      if Portable.pointer_eq (ty, untyped) then ty
      else
        case List.find (fn known => aconv (known, ty)) (!types) of
            SOME known => known
          | NONE => (types := ty :: !types; ty)
    fun share_all args =
      case List.find (fn known => ListPair.allEq aconv (known, args))
             (!instantiations) of
          SOME known => known
        | NONE =>
            let val args' = map share args
            in instantiations := args' :: !instantiations; args' end
    fun strip term =
      case term of
          Var (variable, ty) =>
            if Portable.pointer_eq (ty, untyped) then term
            else if function_type ty orelse
                    List.exists (fn head => head = variable) heads
            then Var (variable, share ty)
            else Var (variable, untyped)
        | Const (name, args as _ :: _) => Const (name, share_all args)
        | Fvar (name, ty) =>
            if Portable.pointer_eq (ty, untyped) then term
            else Fvar (name, share ty)
        | Skolem (name, arguments, ty) =>
            if Portable.pointer_eq (ty, untyped) then term
            else Skolem (name, arguments, share ty)
        | left $ right =>
            let
              val left' = strip left
              val right' = strip right
            in
              if Portable.pointer_eq (left, left') andalso
                 Portable.pointer_eq (right, right')
              then term
              else left' $ right'
            end
        | Abs (name, body) =>
            let val body' = strip body
            in
              if Portable.pointer_eq (body, body') then term
              else Abs (name, body')
            end
        | _ => term
  in
    {origin = origin, pattern = strip pattern,
     premises = map (map strip) premises,
     hidden_assumptions = hidden_assumptions, provenance = provenance}
  end

fun convertTemplate checkpoint cache is_elim theorem =
  if is_elim then
    case elimConversionMeasured checkpoint cache template_vars
           (elim_with_parameters_substituted theorem) of
        Rule rule => Rule (template (leave_types_out rule))
      | Fault fault => Fault fault
  else
    Rule (template
            (leave_types_out
               (convertIntroMeasured checkpoint cache template_vars
                  theorem)))

(* A rule that cannot be used is reported to every search that takes it,
   once, whether its conversion was made for that search or kept. *)
fun report_once (cache as Cache {reported, ...}) theorem fault =
  if List.exists (fn seen => Portable.pointer_eq (seen, theorem))
       (!reported)
  then ()
  else (reported := theorem :: !reported;
        report_fault cache theorem fault)

(* [taken] counts the templates a cache's acquisitions take, made or
   found.  A template is made of the rule with its premises in the order
   its declaration states them ([clasetLib.stated_rule]): the claset
   postpones an equation premise that reflexivity closes for the
   classical search, which also attempts it in place, and the tableau
   attempts it where stated, against the branch before reflexivity, as
   Isabelle's blast does. *)
fun ruleTemplate checkpoint cache claset
      ({weight, index, ...} : clasetRules.tag, (is_elim, theorem)) =
  let
    val _ = countTaken cache
    fun convert () =
      (forget cache;
       convertTemplate checkpoint cache is_elim
         (clasetLib.stated_rule claset theorem))
    fun this ({weight = weight', is_elim = is_elim', ...} : template_entry) =
      weight' = weight andalso is_elim' = is_elim
    fun known_in [] = []
      | known_in ((entry as {known, ...}) :: entries) =
          if this entry then known else known_in entries
    fun same [] = NONE
      | same ((stated, converted) :: rest) =
          if Portable.pointer_eq (stated, theorem) then SOME converted
          else same rest
    val converted =
      if isPrivate cache then convert ()
      else if not (List.null (Thm.hyp theorem)) then
        let
          (* These conversions never warm a template. A conversion that
             actually consults the goal's variables or the canonical
             memo disqualifies the cut in canonical_dataMeasured. *)
          val stated = clasetLib.stated_rule claset theorem
          fun same_rule cs =
            Portable.pointer_eq (stated, clasetLib.stated_rule cs theorem)
        in
          remember cache same_rule;
          convertTemplate checkpoint cache is_elim stated
        end
      else
        let
          val slot = template_slot index
          val known = known_in (slot_templates slot)
        in
          case same known of
              SOME converted =>
                (remember cache (fn _ =>
                   case same (known_in (slot_templates slot)) of
                       SOME current => Portable.pointer_eq (converted, current)
                     | NONE => false);
                 converted)
            | NONE =>
                let
                  val converted = convert ()
                  val entry =
                    {weight = weight, is_elim = is_elim,
                     known =
                       (theorem, converted)
                         :: take_at_most (templates_per_tag - 1) known}
                in
                  store_templates slot
                    (entry ::
                     List.filter (not o this) (slot_templates slot));
                  converted
                end
        end
  in
    case converted of
        Rule template => SOME template
      | Fault fault => (forget cache; report_once cache theorem fault; NONE)
  end

(* An ordinary acquisition looks a candidate's template up only when the
   search reaches it: a formula's first rule usually closes or splits it,
   and the rest are never tried.  A measured acquisition looks them all
   up at once, polling as it goes.  Either way the search copies a rule
   when it tries it ([acquireRulesWith]), so a template holds nothing of a
   branch alive. *)
fun convertCandidate ({checkpoint, conversion, ...} : monitor) cache claset
      item =
  (checkpoint (); conversion (); ruleTemplate checkpoint cache claset item)

fun streamWith _ [] tail = tail
  | streamWith convert (item :: rest) tail =
      seq.delay
        (fn () =>
           case convert item of
               SOME rule => seq.cons rule (streamWith convert rest tail)
             | NONE => streamWith convert rest tail)

(* The rules that close a membership in an unknown set read as an
   application ([closingCandidatesMeasured]), and how many candidates
   they come from. *)
fun closingTemplates (monitor as {candidate, checkpoint, ...} : monitor)
      measured cache claset formula =
  case closingCandidatesMeasured monitor measured claset formula of
      [] => (seq.empty, 0)
    | tagged =>
        let
          val convert = convertCandidate monitor cache claset
          fun closing item =
            case convert item of
                SOME (template as ({premises = [], ...} : tableau_rule, _)) =>
                  SOME template
              | _ => NONE
        in
          (if measured then
             (appMeasured checkpoint (fn _ => candidate ()) tagged;
              seq.fromList (mapPartialMeasured checkpoint closing tagged))
           else streamWith closing tagged seq.empty,
           length tagged)
        end

(* Whether two rules open a formula alike: their premises are the same
   up to order and the names of their variables and Skolems, apart from
   the goal [F], which closes nothing that a branch does not close
   without it. *)
fun same_step ({pattern = pattern1, premises = premises1, ...} : tableau_rule)
      ({pattern = pattern2, premises = premises2, ...} : tableau_rule) =
  let
    fun paired eq pairs (x, y) =
      case List.find (fn (x', y') => eq (x, x') orelse eq (y, y')) pairs of
          NONE => SOME ((x, y) :: pairs)
        | SOME (x', y') =>
            if eq (x, x') andalso eq (y, y') then SOME pairs else NONE
    fun terms ([], []) names = SOME names
      | terms (left :: lefts, right :: rights) names =
          Option.mapPartial (terms (lefts, rights)) (term (left, right) names)
      | terms _ _ = NONE
    and term (left, right) (names as (vars, skolems)) =
      case (left, right) of
          (Var (v, _), Var (w, _)) =>
            Option.map (fn vars => (vars, skolems))
              (paired (op =) vars (v, w))
        | (Skolem (a, vs, _), Skolem (b, ws, _)) =>
            if length vs <> length ws then NONE
            else
              Option.map (fn skolems => (vars, skolems))
                (paired (op =) skolems (a, b))
        | (Const (a, types1), Const (b, types2)) =>
            if a = b then terms (types1, types2) names else NONE
        | (Fvar (a, _), Fvar (b, _)) => if a = b then SOME names else NONE
        | (Goal, Goal) => SOME names
        | (False, False) => SOME names
        | (Bound i, Bound j) => if i = j then SOME names else NONE
        | (Abs (_, body1), Abs (_, body2)) => term (body1, body2) names
        | (f $ x, g $ y) =>
            Option.mapPartial (term (x, y)) (term (f, g) names)
        | _ => NONE
    (* Each item of one list against a different one of the other. *)
    fun matched _ ([], []) found = found ()
      | matched item (x :: xs, ys) found =
          let
            fun choose _ [] = false
              | choose seen (y :: later) =
                  item (x, y)
                    (fn () => matched item (xs, List.revAppend (seen, later))
                                found)
                  orelse choose (y :: seen) later
          in
            length ys = length xs + 1 andalso choose [] ys
          end
      | matched _ _ _ = false
    val names = ref ([], [])
    fun formula pair found =
      let val before_it = !names
      in
        case term pair before_it of
            NONE => false
          | SOME after =>
              (names := after;
               found () orelse (names := before_it; false))
      end
    fun trivial (Goal $ Const ({Thy = "bool", Name = "F"}, _)) = true
      | trivial _ = false
    val told = List.map (List.filter (not o trivial))
  in
    length premises1 = length premises2 andalso
    formula (pattern1, pattern2)
      (fn () =>
         matched (matched formula) (told premises1, told premises2)
           (fn () => true))
  end

(* An introduction of [P] is also an elimination of [~P], and the claset
   may have that step as a rule of its own: [~P <=> Q] declared [iff]
   gives both.  The classical search needs the two, for a goal [P] and an
   assumption [~P]; here they are one formula, and trying the step again
   where it has failed doubles the search at every depth.  The rule with
   fewer formulas is kept, which is the one without a goal [F]. *)
fun distinct_steps convert items =
  let
    fun size rule = List.foldl (fn (premise, n) => length premise + n) 0
                      (#premises (rule : tableau_rule))
    fun insert (item, rule) [] = [(item, rule)]
      | insert (item, rule) ((entry as (_, other)) :: kept) =
          if not (same_step rule other) then
            entry :: insert (item, rule) kept
          else if size rule < size other then kept @ [(item, rule)]
          else entry :: kept
    fun add (item, kept) =
      case convert item of
          NONE => kept
        | SOME ((rule, _) : template) => insert (item, rule) kept
  in
    List.map #1 (List.foldl add [] items)
  end

fun acquireWith (monitor as {candidate, checkpoint, ...}) measured
      cache claset safe vars formula use_templates =
  case cachedWith measured checkpoint cache safe vars formula of
      Cached templates => use_templates templates
    | Uncached {key, unknown} =>
        let
          val convert = convertCandidate monitor cache claset
          val tagged =
            case (safe, formula,
                  candidatesMeasured monitor measured cache claset safe
                    formula) of
                (false, Const ({Name = "~", Thy = "bool"}, _) $ _,
                 several as _ :: _ :: _) =>
                  distinct_steps (ruleTemplate checkpoint cache claset)
                    several
              | (_, _, tagged) => tagged
          val _ =
            if measured then
              appMeasured checkpoint (fn _ => candidate ()) tagged
            else ()
          fun converted items =
            if measured then
              seq.fromList (mapPartialMeasured checkpoint convert items)
            else streamWith convert items seq.empty
          (* Candidates are sorted by weight, and the pseudo-rules go
             between the weight classes. *)
          fun around_pseudo () =
            let
              fun weight_at_most_one ({weight, ...} : clasetRules.tag, _) =
                weight <= 1
              val (early, late) =
                partitionMeasured checkpoint weight_at_most_one tagged
              val early = converted early
              val late = converted late
            in
              fn checkpoint => fn formula =>
                seq.append early
                  (seq.delay
                     (fn () =>
                        seq.append
                          (seq.fromList
                             (map template
                                (pseudoRulesMeasured checkpoint cache
                                   formula)))
                          late))
            end
          val remake =
            if has_pseudo_rules safe formula then SOME (around_pseudo ())
            else NONE
          val templates =
            case remake of
                NONE => converted tagged
              | SOME remake => remake checkpoint formula
          val (templates, size) =
            if safe orelse not (seq.null templates) then
              (templates, length tagged)
            else
              (if unknown_membership
                    (if isGoal formula then rand formula else formula)
               then forget cache else ();
               closingTemplates monitor measured cache claset formula)
          val acquired = {rules = templates, size = size}
          val shape =
            if unknown then freeze_shape measured checkpoint formula
            else formula
          val _ =
            if seq.null templates then
              remember_absent cache key (safe, shape)
            else
              insert_entry cache key
                {safe = safe, shape = shape, size = size,
                 last =
                   ref {formula = formula, vars = vars, rules = templates},
                 remake = remake}
        in
          use_templates acquired
        end

fun acquireRulesWith (monitor as {checkpoint, ...} : monitor) measured
      cache claset safe vars formula =
  acquireWith monitor measured cache claset safe vars formula
    (fn {rules, ...} =>
      let
        val copy = rule_copier checkpoint measured cache vars
        fun acquired (template, shareable) =
          if not measured andalso Portable.HOLSusp.force shareable then
            template
          else copy template
      in
        {rules = rules, copy = acquired}
      end)

(* Candidate lookup recognizes the shared no-op as the unmetered query. *)
val plain_monitor =
  {candidate = fn () => (), conversion = fn () => (),
   checkpoint = listUtil.no_checkpoint}

fun acquire cache claset safe vars formula =
  acquireRulesWith plain_monitor false cache claset safe vars formula

fun safeRules cache claset vars formula =
  acquire cache claset true vars formula

fun unsafeRules cache claset vars formula =
  acquire cache claset false vars formula

(* Deferring a formula needs only the presence of rules.  A cache miss
   populates the same templates as an ordinary acquisition. *)
fun hasUnsafeRulesWith monitor measured cache claset vars formula =
  acquireWith monitor measured cache claset false vars formula
    (fn ({rules, ...} : templates) => not (seq.null rules))

fun hasUnsafeRules cache claset vars formula =
  hasUnsafeRulesWith plain_monitor false cache claset vars formula

fun hasUnsafeRulesMeasured monitor cache claset vars formula =
  hasUnsafeRulesWith monitor true cache claset vars formula

fun safeRulesMeasured monitor cache claset vars formula =
  acquireRulesWith monitor true cache claset true vars formula

fun unsafeRulesMeasured monitor cache claset vars formula =
  acquireRulesWith monitor true cache claset false vars formula

(* The tableau premises are the stored rule's minor premises: conversion
   takes the major premise of an elimination out of the list and leaves it
   as the rule's pattern.  A rotation of the premises therefore fixes the
   elimination's major premise and permutes the rest. *)
fun rotate index items =
  List.drop (items, index) @ List.take (items, index)

fun rotatePremises index
      (rule as {origin, pattern, premises, hidden_assumptions, provenance}
         : tableau_rule) =
  if index = 0 then SOME rule
  else
    case origin of
        Stored {is_elim, theorem} =>
          let
            val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
            val minors = List.length premises
            val offset = if is_elim then 1 else 0
            val order =
              List.tabulate (offset, fn position => position) @
              map (fn position => position + offset)
                (rotate index (List.tabulate (minors, fn p => p)))
          in
            SOME
              {origin =
                 Stored
                   {is_elim = is_elim,
                    theorem =
                      clasetRules.PERMUTE_PREMISES_RULE kind order theorem},
               pattern = pattern,
               premises = rotate index premises,
               hidden_assumptions = rotate index hidden_assumptions,
               provenance =
                 Rotated {index = index, source = provenance}}
          end
      | _ => NONE

(* Reconstruction states each step in the kernel, so it needs the HOL
   values of a rule's variables, and those sit in the cells of the copy
   the search applied.  Copying keeps a term's shape and puts a new cell
   wherever the source had one, so walking a copy beside its source pairs
   each source cell with its copy, and each Skolem name with its rename.
   The pairing is made only for the rules of a found proof, so the search
   pays for a copy's provenance with one record and nothing else. *)
fun pair_copies (source, copy) (cells, names) =
  case (source, copy) of
      (Var (from, source_type), Var (to, copy_type)) =>
        if from = to then (cells, names)
        else
          pair_copies (source_type, copy_type) ((from, to) :: cells, names)
    | (Skolem (from, sources, source_type),
       Skolem (to, copies, copy_type)) =>
        pair_copies (source_type, copy_type)
          (pair_cell_lists (sources, copies) cells,
           if from = to then names else (from, to) :: names)
    | (Fvar (_, source_type), Fvar (_, copy_type)) =>
        pair_copies (source_type, copy_type) (cells, names)
    | (Const (_, sources), Const (_, copies)) =>
        pair_copy_lists (sources, copies) (cells, names)
    | (Abs (_, source_body), Abs (_, copy_body)) =>
        pair_copies (source_body, copy_body) (cells, names)
    | (source_rator $ source_rand, copy_rator $ copy_rand) =>
        pair_copies (source_rand, copy_rand)
          (pair_copies (source_rator, copy_rator) (cells, names))
    | _ => (cells, names)

and pair_copy_lists (source :: sources, copy :: copies) accumulated =
      pair_copy_lists (sources, copies)
        (pair_copies (source, copy) accumulated)
  | pair_copy_lists _ accumulated = accumulated

and pair_cell_lists (from :: sources, to :: copies) cells =
      pair_cell_lists (sources, copies)
        (if from = to then cells else (from, to) :: cells)
  | pair_cell_lists _ cells = cells

fun copied_cell cells (term as Var (from, ty)) =
      (case List.find (fn (source, _) => source = from) cells of
           SOME (_, to) => Var (to, ty)
         | NONE => term)
  | copied_cell _ term = term

fun copied_skolem names (term as Skolem (from, arguments, ty)) =
      (case List.find (fn (source, _) => source = from) names of
           SOME (_, to) => Skolem (to, arguments, ty)
         | NONE => term)
  | copied_skolem _ term = term

fun resolve pattern premises provenance =
  case provenance of
      Converted resolved => resolved
    | Copied {pattern = source_pattern, premises = source_premises, source} =>
        let
          val {instance, eigens} =
            resolve source_pattern source_premises source
          val (cells, names) =
            pair_copy_lists
              (source_pattern :: List.concat source_premises,
               pattern :: List.concat premises) ([], [])
          fun copy_cells source_cells () =
            let val {terms, types} = Portable.HOLSusp.force source_cells
            in
              {terms = map (copied_cell cells) terms,
               types =
                 map (fn (ty, cell) => (ty, copied_cell cells cell)) types}
            end
          fun copy_instance
                ({outer, cells = source_cells, conclusion} : instance) =
            {outer = outer,
             cells = Portable.HOLSusp.delay (copy_cells source_cells),
             conclusion = conclusion}
        in
          {instance = Option.map copy_instance instance,
           eigens = map (map (copied_skolem names)) eigens}
        end
    | Rotated {index, source} =>
        let
          val {instance, eigens} =
            resolve pattern
              (rotate (List.length premises - index) premises) source
        in
          {instance = instance, eigens = rotate index eigens}
        end

fun resolveProvenance ({pattern, premises, provenance, ...} : tableau_rule) =
  resolve pattern premises provenance

(* A proof may leave a cell unassigned: a witness the search never had
   to fix, or the type of a constant it met only through such a witness.
   Any value does then, but one value per cell for the whole replay, at
   a type every step that meets the cell agrees on.  A replay keeps the
   cells' types here, inferred by HOL's type unification from where each
   cell occurs; a type nothing constrains is bool. *)
type unassigned =
  {env : Pretype.Env.t ref, cells : (var * Pretype.pretype) list ref}

fun newUnassigned () : unassigned =
  {env = ref Pretype.Env.empty, cells = ref []}

fun resolved ({env, ...} : unassigned) pretype =
  let
    fun hol (Pretype.Vartype name) = decode_vartype name
      | hol (Pretype.Tyop {Thy, Tyop, Args}) =
          Type.mk_thy_type {Thy = Thy, Tyop = Tyop, Args = map hol Args}
      | hol (Pretype.UVar _) = Type.bool
  in
    hol (Pretype.apply_subst (!env) pretype)
  end

fun in_env ({env, ...} : unassigned) action =
  case action (!env) of
      errormonad.Some (env', result) => (env := env'; result)
    | errormonad.Error _ =>
        raise mk_HOL_ERR "blastRule" "inferUnassigned"
          "the unassigned cells have no consistent types"

fun cell_pretype (unassigned as {cells, ...} : unassigned) cell =
  case List.find (fn (known, _) => known = cell) (!cells) of
      SOME (_, pretype) => pretype
    | NONE =>
        let val pretype = in_env unassigned Pretype.new_uvar
        in cells := (cell, pretype) :: !cells; pretype end

fun cell_type unassigned cell =
  resolved unassigned (cell_pretype unassigned cell)

(* [norm] stops at a binder, and what it returns is normal in every part
   outside one: no assigned unknown and no redex is left there.  So the
   walks below normalize a value once and an abstraction's body as they
   enter it.  Normalizing each part they reach would read a subterm again
   for every application around it. *)
fun has_unassigned term = unassigned_in (norm term)

and unassigned_in normal =
  case normal of
      Var _ => true
    | Const (_, arguments) => List.exists unassigned_in arguments
    | Abs (_, body) => has_unassigned body
    | left $ right => unassigned_in left orelse unassigned_in right
    | _ => false

(* The HOL type a type prototerm encodes. *)
fun holType unassigned term =
  case norm term of
      Var (cell, _) => cell_type unassigned cell
    | Fvar (name, _) => decode_vartype name
    | normal =>
        (case strip_comb normal of
             (Const ({Thy, Name}, _), arguments) =>
               Type.mk_thy_type
                 {Thy = Thy, Tyop = Name,
                  Args = map (holType unassigned) arguments}
           | _ =>
               raise mk_HOL_ERR "blastRule" "holType"
                 "the prototerm encodes no type")

fun constant_pretype argument_pretype {Thy, Name} arguments =
  let
    val (generic, variables) = generic_info {Thy = Thy, Name = Name}
    val instantiation = ListPair.zip (variables, arguments)
    fun convert ty =
      if Type.is_vartype ty then
        case List.find (fn (variable, _) => variable = ty) instantiation of
            SOME (_, argument) => argument_pretype argument
          | NONE => Pretype.fromType ty
      else
        let val {Thy, Tyop, Args} = Type.dest_thy_type ty
        in Pretype.Tyop {Thy = Thy, Tyop = Tyop, Args = map convert Args}
        end
  in
    convert generic
  end

(* Each value of the instance is met at its expected type, a stated type
   whose type variables are the cells [types] pairs them with.  Where an
   unassigned cell occurs, every cell's type is unified with what its
   occurrences demand, and the replay keeps the result. *)
fun inferUnassigned unassigned {skolem, fvar}
      {types : (hol_type * pterm) list, values : (hol_type * pterm) list} =
  if not (List.exists (has_unassigned o #2) types orelse
          List.exists (has_unassigned o #2) values)
  then ()
  else
    let
      fun type_pretype term =
        case norm term of
            Var (cell, _) => cell_pretype unassigned cell
          | Fvar (name, _) => Pretype.fromType (decode_vartype name)
          | normal =>
              (case strip_comb normal of
                   (Const ({Thy, Name}, _), arguments) =>
                     Pretype.Tyop
                       {Thy = Thy, Tyop = Name,
                        Args = map type_pretype arguments}
                 | _ =>
                     raise mk_HOL_ERR "blastRule" "inferUnassigned"
                       "the prototerm encodes no type")
      val stated = map (fn (ty, cell) => (ty, type_pretype cell)) types
      fun expected ty =
        if Type.is_vartype ty then
          case List.find (fn (variable, _) => variable = ty) stated of
              SOME (_, pretype) => pretype
            | NONE => Pretype.fromType ty
        else
          let val {Thy, Tyop, Args} = Type.dest_thy_type ty
          in Pretype.Tyop {Thy = Thy, Tyop = Tyop, Args = map expected Args}
          end
      fun unify (left, right) = in_env unassigned (Pretype.unify left right)
      fun infer bounds term = infer_normal bounds (norm term)
      and infer_normal bounds normal =
        case normal of
            Var (cell, _) => cell_pretype unassigned cell
          | Const (name, arguments) =>
              constant_pretype type_pretype name arguments
          | Skolem (name, _, _) =>
              Pretype.fromType (type_of (skolem name))
          | Fvar (name, _) => Pretype.fromType (type_of (fvar name))
          | Bound index => List.nth (bounds, index)
          | False => Pretype.fromType Type.bool
          | Abs (_, body) =>
              let
                val domain = in_env unassigned Pretype.new_uvar
                val range = infer (domain :: bounds) body
              in
                Pretype.mk_fun_ty (domain, range)
              end
          | function $ argument =>
              let
                val function_type = infer_normal bounds function
                val argument_type = infer_normal bounds argument
                val range = in_env unassigned Pretype.new_uvar
              in
                unify
                  (function_type,
                   Pretype.mk_fun_ty (argument_type, range));
                range
              end
          | Goal =>
              raise mk_HOL_ERR "blastRule" "inferUnassigned"
                "a value holds the goal marker"
    in
      List.app (fn (ty, value) => unify (expected ty, infer [] value)) values
    end

(* Only a constant carries its type; every other type follows from the
   expected one, read off the function an argument is applied to.  The
   term and each binder's body are normalized as they are reached, so
   no assigned cell and no redex is left: an application's head is then
   a constant, a Skolem, a free or bound variable, or an unassigned cell,
   whose type [inferUnassigned] has found.  A binder is made a fresh
   variable and renamed after abstraction, so it captures nothing. *)
fun holTerm unassigned {skolem, fvar} expected term =
  let
    fun constant ({Thy, Name}, arguments) =
      let
        val (generic, variables) = generic_info {Thy = Thy, Name = Name}
        val instantiation =
          ListPair.map (fn (variable, argument) =>
                          variable |-> holType unassigned argument)
            (variables, arguments)
      in
        Term.mk_thy_const
          {Thy = Thy, Name = Name,
           Ty = Type.type_subst instantiation generic}
      end

    fun build environment expected normal =
      case normal of
          Abs (name, body) =>
            let
              val (domain, range) = Type.dom_rng expected
              val bound = genvar domain
            in
              Term.rename_bvar name
                (mk_abs
                   (bound, build (bound :: environment) range (norm body)))
            end
        | _ =>
            let val (head, arguments) = strip_comb normal
            in
              List.foldl
                (fn (argument, function) =>
                   mk_comb
                     (function,
                      build environment
                        (#1 (Type.dom_rng (type_of function))) argument))
                (atom environment head) arguments
            end

    and atom environment head =
      case head of
          Const constant_term => constant constant_term
        | Skolem (name, _, _) => skolem name
        | Fvar (name, _) => fvar name
        | Bound index => List.nth (environment, index)
        | False => boolSyntax.F
        | Var (cell, _) => mk_arb (cell_type unassigned cell)
        | _ =>
            raise mk_HOL_ERR "blastRule" "holTerm"
              "the prototerm has no HOL head"
  in
    build [] expected (norm term)
  end

fun goalFrees (Cache {goal_terms, ...}) =
  Redblackmap.foldl
    (fn (free, Skolem (name, [], _), names) =>
          Redblackmap.insert (names, name, free)
      | (free, Fvar (name, _), names) =>
          Redblackmap.insert (names, name, free)
      | (_, _, names) => names)
    (Redblackmap.mkDict String.compare) (!goal_terms)

end
