structure linarithReplay :> linarithReplay =
struct

open Abbrev HolKernel Conv Drule
open linarithSolve

val ERR = mk_HOL_ERR "linarithReplay"

val same_type = linarithData.same_type

type config = linarithData.linarith_config

val dest_binary = linarithDecomp.binary_parts

fun relation_body tm =
  case Lib.total boolSyntax.dest_neg tm of
      SOME body => body
    | NONE => tm

fun relation_carrier tm =
  let
    val (_, left, _) = dest_binary (relation_body tm)
  in
    Term.type_of left
  end

fun instance_of_term tm =
  let val carrier = relation_carrier tm in
    case linarithData.instance_for carrier of
        SOME instance => instance
      | NONE =>
          raise ERR "mkthm"
            ("no linarith instance for " ^
             Parse.type_to_string carrier)
  end

fun instance_of_thm theorem = instance_of_term (Thm.concl theorem)

(* The first application of f that does not raise. *)
fun first_result f items = Lib.total (Lib.tryfind f) items

(* The first of a rule set's implications that matches.  Every set
   replay uses arrives derived from the registry, in the order the
   rules were given, so taking the first match over the flattened set
   is taking the first rule that matches. *)
fun match_implications implications theorem =
  first_result (fn implication => MATCH_MP implication theorem)
    implications

fun required_match operation implications theorem =
  case match_implications implications theorem of
      SOME result => result
    | NONE =>
        raise ERR "mkthm"
          ("Linear arithmetic: failed to " ^ operation ^ " theorem\n" ^
           Parse.thm_to_string theorem)

(* The conversions come from the registry already built; an injection
   with no usable homomorphism reports that by raising UNCHANGED, which
   is the same answer as a term the rewrites do not touch. *)
fun rewrite_injections conversion theorem =
  CONV_RULE conversion theorem handle UNCHANGED => theorem

(* Decomposition strips an injection from an argument built out of the
   operators it distributes over, counting the source carrier's
   successor as the sum that carrier's own normalizer turns it into.
   Normalizing an injected argument with its carrier's norm_conv is what
   puts replay in step with that: it is the step that makes &(SUC n) the
   &(n + 1) the add homomorphism can then split.  It fails, rather than
   raising UNCHANGED, on a term that is not an injection, because
   ONCE_DEPTH_CONV descends past a failure and not past UNCHANGED. *)
fun injected_argument_conv tm =
  let
    val (operator, _) = Term.dest_comb tm
    val injection =
      case linarithData.injection_by_const operator of
          SOME injection => injection
        | NONE => raise ERR "injected_argument_conv" "not an injection"
  in
    case linarithData.instance_for (#from_ty injection) of
        SOME source => RAND_CONV (#norm_conv source) tm
      | NONE => raise ERR "injected_argument_conv" "no source instance"
  end

fun with_injected_arguments conversion =
  ONCE_DEPTH_CONV injected_argument_conv THENC conversion

fun normalize_lift conversion theorem =
  rewrite_injections (with_injected_arguments conversion) theorem

fun normalize_injections theorem =
  rewrite_injections
    (with_injected_arguments
       (linarithData.all_injection_rewrite_conv ()))
    theorem

(* Where an instance's norm_conv meets a conclusion: at the two sides of
   its relation, or at the conclusion entire -- which is how norm_conv
   gets to report that the relation reduces to T or F. *)
datatype depth = Sides | Whole

fun depth_conv depth (instance : linarithData.linarith_instance) =
  case depth of
      Sides => BINOP_CONV (#norm_conv instance)
    | Whole => #norm_conv instance

(* Apply an instance's norm_conv at the depth the conclusion needs.  A
   negated conclusion carries its relation one level deeper, so a caller
   that is handed one reaches it through normalize_under_negation; the
   callers that only ever see a plain relation stay with normalize_at,
   which leaves a negation alone rather than descending into it. *)
fun normalize_at depth instance theorem =
  CONV_RULE (depth_conv depth instance) theorem

fun normalize_under_negation depth instance theorem =
  CONV_RULE (RAND_CONV (depth_conv depth instance)) theorem

(* Normalizing is opportunistic at some call sites: a conclusion whose
   carrier has no instance, or one norm_conv declines, is answered with
   the theorem we already had.  CONV_RULE absorbs UNCHANGED itself, so
   the second handler is for a conv that raises it before CONV_RULE is
   reached. *)
fun absorb normalize theorem =
  normalize theorem
  handle HOL_ERR _ => theorem
       | UNCHANGED => theorem

fun normalize_relation_sides theorem =
  absorb (fn thm => normalize_at Sides (instance_of_thm thm) thm) theorem

(* One lift per registered injection whose order homomorphisms the
   relation matches, pushed inwards again by the rewrite conversion the
   registry built for that injection. *)
fun lift_by (entry : linarithData.derived_injection) theorem =
  Option.map (normalize_lift (#rewrite_conv entry))
    (match_implications (#relation_imps entry) theorem)

fun lifts visited theorem = seq.delay (fn () =>
  let
    val normalized = normalize_relation_sides theorem
    fun unseen_lift entry =
      case lift_by entry normalized of
          NONE => NONE
        | SOME lifted =>
            let val carrier = relation_carrier (Thm.concl lifted) in
              if List.exists (same_type carrier) visited then NONE
              else SOME (lifted, carrier :: visited)
            end
  in
    seq.mapPartial unseen_lift
      (seq.fromList (linarithData.derived_injections ()))
  end)

(* List lifts breadth-first, because replay takes the first pair that
   adds: first the direct lifts, then their lifts. Each queued theorem
   also carries the carriers visited on its path. An injection cycle
   may return to an earlier
   carrier with a newly nested conclusion, so conclusion equality alone
   cannot close it.  The carrier-simple paths retain conversions between
   sibling carriers through their common source and are bounded by the
   finite registry.

   The queue keeps batches of children in a front list and a reversed
   back list. Each batch is lazy, so finding an addable pair leaves
   its remaining siblings and descendants unforced. *)
fun conversion_lifts theorem =
  let
    fun explore ([], []) _ = seq.empty
      | explore ([], back) seen = explore (List.rev back, []) seen
      | explore (batch :: front, back) seen =
          (case seq.cases batch of
               NONE => explore (front, back) seen
             | SOME ((current, visited), rest) =>
                 let val conclusion = Thm.concl current
                 in
                   if Termtab.defined seen conclusion then
                     explore (rest :: front, back) seen
                   else
                     seq.cons current (seq.delay (fn () =>
                       explore (rest :: front, lifts visited current :: back)
                         (Termtab.insert_set conclusion seen)))
                 end)
    val conclusion = Thm.concl theorem
  in
    seq.delay (fn () =>
      explore ([lifts [relation_carrier conclusion] theorem], [])
        (Termtab.insert_set conclusion Termtab.empty))
  end

(* The relation's operator constant, read off the first subterm of the
   rule that the instance's destructor accepts. *)
fun relation_operator destructor theorem =
  Option.map (#1 o dest_binary)
    (Lib.total (find_term (Lib.can destructor)) (Thm.concl theorem))

fun operator_in_rules destructor rules =
  Lib.get_first (relation_operator destructor) rules

fun required_operator function what destructor rules =
  case operator_in_rules destructor rules of
      SOME operator => operator
    | NONE =>
        raise ERR function
          ("no " ^ what ^ " operator occurs in the instance kit")

fun equality_as_le (instance : linarithData.linarith_instance) theorem =
  if not (boolSyntax.is_eq (relation_body (Thm.concl theorem))) then
    theorem
  else
    let
      val dest = #dest instance
      val operator =
        required_operator "equality_as_le" "leq" (#dest_leq dest)
          (#add_mono (#kit instance))
      val (left, _) = boolSyntax.dest_eq (Thm.concl theorem)
      val variable = genvar (#ty instance)
      fun leq l r = Term.list_mk_comb (operator, [l, r])
      val relation = leq left left
      val reflexive = EQT_ELIM (#norm_conv instance relation)
      val function = Term.mk_abs (variable, leq left variable)
      val congruence =
        CONV_RULE (BINOP_CONV BETA_CONV) (AP_TERM function theorem)
    in
      EQ_MP congruence reflexive
    end

fun add_equalities (instance : linarithData.linarith_instance)
    theorem1 theorem2 =
  let
    val operator =
      required_operator "add_equalities" "plus"
        (#dest_plus (#dest instance)) (#add_mono (#kit instance))
  in
    MK_COMB (MK_COMB (REFL operator, theorem1), theorem2)
  end

fun add_direct_raw instance theorem1 theorem2 =
  match_implications
    (#add_mono (linarithData.instance_implications instance))
    (CONJ theorem1 theorem2)

fun add_direct theorem1 theorem2 =
  let
    val instance = instance_of_thm theorem1
    fun is_equality theorem =
      boolSyntax.is_eq (relation_body (Thm.concl theorem))
  in
    case add_direct_raw instance theorem1 theorem2 of
        SOME theorem => SOME theorem
      | NONE =>
          (case (is_equality theorem1, is_equality theorem2) of
               (true, true) => SOME (add_equalities instance theorem1 theorem2)
             | (false, false) => NONE
             | _ =>
                 add_direct_raw instance
                   (equality_as_le instance theorem1)
                   (equality_as_le instance theorem2))
  end
  handle HOL_ERR _ => NONE

fun first_in f alternatives =
  case seq.cases alternatives of
      NONE => NONE
    | SOME (value, rest) =>
        (case f value of NONE => first_in f rest | result => result)

fun try_add theorem others = first_in (add_direct theorem) others

fun try_add_pairs theorems others =
  first_in (fn theorem => try_add theorem others) theorems

fun add_failure level theorem1 theorem2 =
  let
    val _ = linarithData.trace_thm level 1 "failed add, left:" theorem1
    val _ =
      linarithData.trace_thm level 1 "failed add, right:" theorem2
  in
    raise ERR "mkthm" "Linear arithmetic: failed to add thms"
  end

fun add_thms level theorem1 theorem2 =
  case add_direct theorem1 theorem2 of
      SOME theorem => theorem
    | NONE =>
        let
          val right = conversion_lifts theorem2
        in
          (* The original pair has already failed. *)
          case try_add theorem1 right of
              SOME theorem => theorem
            | NONE =>
                (case try_add_pairs (conversion_lifts theorem1)
                        (seq.cons theorem2 right) of
                     SOME theorem => theorem
                   | NONE => add_failure level theorem1 theorem2)
        end

(* The multiplier is a Fourier--Motzkin coefficient -- a product of lcms
   -- so it is unbounded, and n - 1 additions is too many.  Double
   instead, adding one copy back on a set bit: O(log n) additions.  The
   intermediate sums come out balanced rather than right-nested, but
   normalize_sides is what the caller reads, and that is unchanged. *)
fun mult_by_add level n theorem =
  if Arbint.< (n, Arbint.one) then
    raise ERR "mult_by_add" "non-positive inequality multiplier"
  else
    let
      (* i copies of theorem summed, for i >= 1. *)
      fun multiple i =
        if i = Arbint.one then theorem
        else
          let
            val (half, bit) = Arbint.divmod (i, Arbint.two)
            val halved = multiple half
            val doubled = add_thms level halved halved
          in
            if bit = Arbint.zero then doubled
            else add_thms level theorem doubled
          end
    in
      multiple n
    end

(* The n-fold sum v + ... + v, for an instance whose mult_mono mentions
   no multiplication (a supported registration, not a malformed one).
   Linear rather than doubled like mult_by_add: this builds a term, not
   a chain of inferences, and beta-reducing apply_to_product's
   abstraction copies every shared path back out, so the term that
   reaches norm_conv has n summands whichever shape it was built in. *)
fun additive_scale (instance : linarithData.linarith_instance) n variable =
  let
    val dest = #dest instance
    val zero = #mk_lit dest Arbrat.zero
    val operator =
      required_operator "additive_scale" "addition" (#dest_plus dest)
        (#add_mono (#kit instance))
    fun add left right =
      Term.list_mk_comb (operator, [left, right])
    fun sum i =
      if i = Arbint.zero then zero
      else if i = Arbint.one then variable
      else add variable (sum (Arbint.- (i, Arbint.one)))
  in
    sum n
  end

(* Beta-reduced before it leaves, as the congruence equality_as_le
   builds is: an instance's expression conversion normalizes
   polynomials, not redexes, so a scaled side left as (\v. v * 3) x
   reaches cancellation as an atom distinct from the 3 * x it has to
   meet, and the certificate replays to a true relation instead of to
   falsity. *)
fun apply_to_product (instance : linarithData.linarith_instance)
    n literal theorem =
  let
    val dest = #dest instance
    val variable = genvar (#ty instance)
    val body =
      case operator_in_rules (#dest_mult dest)
             (#mult_mono (#kit instance)) of
          SOME operator =>
            Term.list_mk_comb (operator, [variable, literal])
        | NONE => additive_scale instance n variable
    val function = Term.mk_abs (variable, body)
  in
    CONV_RULE (BINOP_CONV BETA_CONV) (AP_TERM function theorem)
  end

fun specialize_literal literal theorem =
  let
    fun loop result =
      case Lib.total boolSyntax.dest_forall (Thm.concl result) of
          NONE => result
        | SOME _ => loop (SPEC literal result)
  in
    loop theorem
  end

fun prove_positive (instance : linarithData.linarith_instance) tm =
  EQT_ELIM (#norm_conv instance tm)

(* One rule's implications, both passes over them made before the next
   rule is tried: a rule that matches only with a positive premise
   still wins over a later rule that matches directly. *)
fun apply_mult_rule (instance : linarithData.linarith_instance)
    literal theorem implications =
  let
    fun direct implication =
      specialize_literal literal (MATCH_MP implication theorem)

    fun with_positive implication =
      let
        val opened = SPEC_ALL implication
        val variables =
          List.filter
            (fn variable =>
              same_type (Term.type_of variable) (#ty instance))
            (Term.free_vars (Thm.concl opened))
        fun try_variable variable =
          let
            val specialized = INST [variable |-> literal] opened
            val (antecedent, _) =
              boolSyntax.dest_imp (Thm.concl specialized)
            val (left, right) = boolSyntax.dest_conj antecedent
            fun positive_first () =
              MATCH_MP specialized
                (CONJ (prove_positive instance left) theorem)
            fun positive_second () =
              MATCH_MP specialized
                (CONJ theorem (prove_positive instance right))
          in
            case Lib.total positive_first () of
                SOME result => result
              | NONE => positive_second ()
          end
      in
        case first_result try_variable variables of
            SOME result => result
          | NONE => raise ERR "apply_mult_rule" "positive premise failed"
      end
  in
    case first_result direct implications of
        SOME result => result
      | NONE =>
          (case first_result with_positive implications of
               SOME result => result
             | NONE => raise ERR "apply_mult_rule" "rule does not match")
  end

fun mult_positive level (instance : linarithData.linarith_instance) n theorem =
  let
    val literal = #mk_lit (#dest instance) (Arbrat.fromAInt n)
  in
    case first_result
           (apply_mult_rule instance literal theorem)
           (#mult_mono (linarithData.instance_implications instance)) of
        SOME result => result
      | NONE => mult_by_add level n theorem
  end

(* Renormalize the two sides of a relation, which sit one level deeper
   when the conclusion is a negated one.  Scaling produces both kinds,
   so this is the one caller that descends. *)
fun normalize_sides instance theorem =
  (if boolSyntax.is_neg (Thm.concl theorem) then normalize_under_negation
   else normalize_at) Sides instance theorem

(* Scaling renormalizes whatever it built, for both kinds of relation:
   a row scaled again on the way to a refutation would otherwise keep
   the shape t * 2 * 3, which cancellation cannot match against the
   t * 6 on the other side, and replay would end at a true relation
   instead of at falsity. *)
fun mult_thm level n theorem =
  let
    val instance = instance_of_thm theorem
    val equality = boolSyntax.is_eq (relation_body (Thm.concl theorem))
    val negative = Arbint.< (n, Arbint.zero)
    val magnitude = if negative then Arbint.~ n else n
    val scaled =
      if n = Arbint.~ Arbint.one then SYM theorem
      else if equality then
        let
          val literal =
            #mk_lit (#dest instance) (Arbrat.fromAInt magnitude)
          val product =
            apply_to_product instance magnitude literal theorem
        in
          if negative then SYM product else product
        end
      else if negative then
        raise ERR "mult_thm" "negative multiplier on an inequality"
      else mult_positive level instance n theorem
  in
    normalize_sides instance scaled
  end

exception FalseReached of thm

(* Whole, not Sides: norm_conv normalizes both sides of a relation
   itself, so a BINOP_CONV pass before it would only run the carrier's
   polynomial conversion -- the most expensive step of the replay loop --
   a second time for no change. *)
fun normalize_added theorem =
  let
    val expanded = normalize_injections theorem
    val theorem' = normalize_at Whole (instance_of_thm expanded) expanded
  in
    if Term.aconv (Thm.concl theorem') boolSyntax.F then
      raise FalseReached theorem'
    else if Term.aconv (Thm.concl theorem') boolSyntax.T then expanded
    else theorem'
  end

fun normalize_final theorem =
  if Term.aconv (Thm.concl theorem) boolSyntax.F then theorem
  else
    let
      val expanded = normalize_injections theorem
    in
      normalize_at Whole (instance_of_thm expanded) expanded
    end

fun implications_of theorem =
  linarithData.instance_implications (instance_of_thm theorem)

(* A linear order on justifications, by which equal ones are found. *)
fun compare_justs (Asm i, Asm j) = Int.compare (i, j)
  | compare_justs (Nonneg a, Nonneg b) = Term.compare (a, b)
  | compare_justs (LessD a, LessD b) = compare_justs (a, b)
  | compare_justs (NotLessD a, NotLessD b) = compare_justs (a, b)
  | compare_justs (NotLeD a, NotLeD b) = compare_justs (a, b)
  | compare_justs (NotLeDD a, NotLeDD b) = compare_justs (a, b)
  | compare_justs (Multiplied a, Multiplied b) =
      Lib.pair_compare (Arbint.compare, compare_justs) (a, b)
  | compare_justs (Added a, Added b) =
      Lib.pair_compare (compare_justs, compare_justs) (a, b)
  | compare_justs (a, b) =
      let
        fun rank (Asm _) = 0
          | rank (Nonneg _) = 1
          | rank (LessD _) = 2
          | rank (NotLessD _) = 3
          | rank (NotLeD _) = 4
          | rank (NotLeDD _) = 5
          | rank (Multiplied _) = 6
          | rank (Added _) = 7
      in
        Int.compare (rank a, rank b)
      end

(* The certificate without the summands that cancel.  Elimination adds an
   equation to every row its variable occurs in, so a sum of such rows can
   add the equation and take it away again.  It is then no part of the
   refutation, and left in it would be a hypothesis the search takes the
   refutation to need.  A certificate in which nothing cancels is
   answered as it is, with the rows it shares, and so is one in which
   everything does, which refutes nothing.  Rows are shared, so sums are
   remembered by their node. *)
fun cancel_summands justification =
  let
    fun merge ([], right) = right
      | merge (left, []) = left
      | merge (left as (why1, n1) :: rest1, right as (why2, n2) :: rest2) =
          case compare_justs (why1, why2) of
              LESS => (why1, n1) :: merge (rest1, right)
            | GREATER => (why2, n2) :: merge (left, rest2)
            | EQUAL => (why1, Arbint.+ (n1, n2)) :: merge (rest1, rest2)
    val sums = memoUtil.bounded_memo 64
      (fn left => fn right => Portable.pointer_eq (left, right))
      (fn _ => ref NONE)
    fun summands (Multiplied (n, why)) =
          map (fn (why, m) => (why, Arbint.* (n, m))) (summands why)
      | summands (why as Added (left, right)) =
          let val result = sums why
          in
            case !result of
                SOME sum => sum
              | NONE =>
                  let val sum = merge (summands left, summands right)
                  in result := SOME sum; sum end
          end
      | summands why = [(why, Arbint.one)]
    fun summand (why, n) =
      if n = Arbint.one then why else Multiplied (n, why)
    val sum = summands justification
    val kept = List.filter (fn (_, n) => n <> Arbint.zero) sum
    val shorter =
      if null kept orelse length kept = length sum then justification
      else Lib.end_itlist (Lib.curry Added) (map summand kept)
  in
    (shorter, sum)
  end

fun refutes theorem = Term.aconv (Thm.concl theorem) boolSyntax.F

(* A trial relying on a particular set of registered instances must
   stop if, for example, a trace listener changes those registrations.
   Other clients keep consulting the current instances as before. *)
datatype replay_mode = Final | Supporting | Registered of int

fun check_registry (Registered stamp) =
      if linarithData.generation () = stamp then ()
      else raise ERR "mkthm" "registry changed during replay"
  | check_registry _ = ()

(* Distributing a literal across a sum can leave a new multiplication
   of a sum below the two summands. In a natural witness certificate
   such a product can still stand between two cancelling expressions.
   Distribute all the way before retrying normalization. *)
fun distribute_products charge th =
  let
    val distribute = Conv.REWR_CONV arithmeticTheory.LEFT_ADD_DISTRIB
            ORELSEC Conv.REWR_CONV arithmeticTheory.RIGHT_ADD_DISTRIB
    (* Both factors have already been visited. After distributing,
       check just the two new products, not their factors again. *)
    fun expand t =
      (charge (); Conv.TRY_CONV (distribute THENC Conv.BINOP_CONV expand) t)
    fun visit t =
      (charge ();
       if is_comb t andalso same_const (rator t) numSyntax.numeral_tm then
         raise Conv.UNCHANGED
       else if numSyntax.is_mult t then
         (Conv.BINOP_CONV visit THENC expand) t
       else Conv.SUB_CONV visit t)
    val _ = charge ()
  in Conv.CONV_RULE visit th end

fun reconstruct mode checkpoint level leaf assumption shorter justification =
  let
    val charge = Option.getOpt (checkpoint, fn () => ())
    (* Elimination reuses rows, so a certificate can refer to the same
       subproof more than once. Keep only a bounded set of physical nodes
       for this replay. Metered and traced replay visit the original tree. *)
    val memo =
      if Option.isSome checkpoint orelse traceUtil.enabled level 1 then NONE
      else SOME (memoUtil.bounded_memo 64
        (fn left => fn right => Portable.pointer_eq (left, right))
        (fn _ => ref (NONE : thm option)))
    fun one why = (charge (); replay why before check_registry mode)
    and replay (why as Asm _) = decode why
      | replay (why as Nonneg _) = decode why
      | replay why =
          case memo of
              NONE => decode why
            | SOME lookup =>
                let val result = lookup why
                in
                  case !result of
                      SOME theorem => theorem
                    | NONE =>
                        let val theorem = decode why
                        in result := SOME theorem; theorem end
                end
    and decode (Asm index) =
          leaf (assumption index
                handle Subscript =>
                  raise ERR "mkthm"
                    ("assumption index " ^ Int.toString index ^
                     " is out of range"))
      | decode (Nonneg atom) =
          (case linarithData.instance_for (Term.type_of atom) of
               NONE =>
                 raise ERR "mkthm"
                   ("no linarith instance for nonnegative atom " ^
                    Parse.term_to_string atom)
             | SOME instance =>
                 (case #nonneg (#kit instance) atom of
                      SOME theorem => leaf theorem
                    | NONE =>
                        raise ERR "mkthm"
                          ("instance declined nonnegative atom " ^
                           Parse.term_to_string atom)))
      | decode (LessD why) = from_instance "LessD" #lessD why
      | decode (NotLessD why) = from_instance "NotLessD" #not_less why
      | decode (NotLeD why) = from_instance "NotLeD" #not_le why
      | decode (NotLeDD why) =
          let
            val theorem = one why
            val imps = implications_of theorem
            val less =
              required_match "apply NotLeDD to" (#not_le imps) theorem
          in
            required_match "finish NotLeDD on" (#lessD imps) less
          end
      | decode (Multiplied (n, why)) = mult_thm level n (one why)
      | decode (Added (left, right)) =
          normalize_added (add_thms level (one left) (one right))
    (* Apply the rules the justification's own carrier supplies.  Only
       a discrete carrier supplies the lessD LessD and NotLeDD ask for,
       and those justifications never arise for a dense one, whose
       lessD implications are empty. *)
    and from_instance name
          (select : linarithData.instance_implications -> thm list) why =
          let
            val theorem = one why
          in
            required_match ("apply " ^ name ^ " to")
              (select (implications_of theorem)) theorem
          end

    fun derive certificate =
      let
        val _ = charge ()
        val _ = check_registry mode
        val proof = normalize_final (one certificate)
          handle FalseReached theorem => theorem
        val _ = check_registry mode
      in
        case mode of
            Registered _ =>
              if refutes proof then proof
              else normalize_final (distribute_products charge proof)
          | _ => proof
      end
    (* What cancels for the search need not cancel here: a carrier's
       norm_conv can know the value of a term its dest_lit does not read,
       and evaluate it in one row and not in another.  Then a premise
       left out can be the one that gave the term its value. *)
  in
    if Portable.pointer_eq (shorter, justification) then
      derive justification
    else
      case SOME (derive shorter) handle HOL_ERR _ => NONE of
          NONE => derive justification
        | SOME theorem =>
            if refutes theorem then theorem else derive justification
  end

(* Two uses of the same atom can be normalized a different number of
   times in a certificate. If they fail to cancel, replay the linear
   argument with a fresh name for each compound atom, then specialize
   that proof back to the original premises. *)
fun schematic checkpoint assumption sum replay original =
  let
    val charge = Option.getOpt (checkpoint, fn () => ())
    (* Even a later premise may have a variable with the spelling of
       a generated name. Keep the original hypotheses out of the
       schematic proof until after specialization. *)
    (* Visit only the summands of the certificate, not the whole goal.
       Include cancelled terms since replay can need the original sum. *)
    fun reserve (Asm i) vars =
          (charge (); Term.FVL [Thm.concl (assumption i)] vars)
      | reserve (Nonneg t) vars = (charge (); Term.FVL [t] vars)
      | reserve (LessD j) vars = reserve j vars
      | reserve (NotLessD j) vars = reserve j vars
      | reserve (NotLeD j) vars = reserve j vars
      | reserve (NotLeDD j) vars = reserve j vars
      | reserve (Multiplied (_, j)) vars = reserve j vars
      | reserve (Added (l, r)) vars = reserve r (reserve l vars)
    val avoid = List.foldl (fn ((j, _), vars) => reserve j vars)
                           Term.empty_varset sum
    fun fresh ty =
      let val v = Term.genvar ty
      in if HOLset.member (avoid, v) then fresh ty else v end
    val names = ref Termtab.empty
    val premises = ref Termtab.empty
    fun name tm =
      case Termtab.lookup (!names) tm of
          SOME v => v
        | NONE =>
            let val v = fresh (Term.type_of tm)
            in names := Termtab.update (tm, v) (!names); v end
    (* When collecting factors or reassociating products, decomposition
       may manufacture an atom that is not a subterm. If no atom can
       be named, use the actual sides, leaving their injections in place
       so that a bound and its lift still meet at the same name. *)
    fun source t =
      case Lib.total Term.dest_comb t of
          SOME (f, x) => if isSome (linarithData.injection_by_const f)
                         then source x else t
        | NONE => t
    fun endpoints tm =
      case Lib.total dest_binary (relation_body tm) of
          NONE => []
        | SOME (_, l, r) =>
            let val a = source l and b = source r
            in if Term.aconv a b then [a] else [a, b] end
    fun atoms tm =
      case linarithDecomp.decomp tm of
          NONE => []
        | SOME row => atoms_of_decomps [row]
    val changed = ref false
    fun leaf terms th =
      let
        val tm = Thm.concl th
        val _ = charge ()
        fun entry t = if Term.is_var t then NONE else SOME (t |-> name t)
        val replacements = List.mapPartial entry (terms tm)
        val abstract = Term.subst replacements tm
      in
        if !changed orelse Term.aconv abstract tm then () else changed := true;
        premises := Termtab.update (abstract, th) (!premises);
        Thm.ASSUME abstract
      end
    val first = replay (leaf atoms)
    val proof =
      if refutes first orelse !changed orelse Termtab.is_empty (!names)
      then first
      else replay (leaf endpoints)
    (* Discharge only the abstract premises actually used. Specialize
       before applying the original theorems so their own hypotheses
       cannot be discharged in place of another premise. *)
    fun specialize [] rule used =
          let
            val subst = Termtab.fold (fn (tm, v) => fn acc =>
                          (v |-> tm) :: acc) (!names) []
            val _ = charge ()
          in Drule.LIST_MP used (Thm.INST subst rule) end
      | specialize (tm :: rest) rule used =
          (case Termtab.lookup (!premises) tm of
               NONE => original
             | SOME th =>
                 (charge ();
                  specialize rest (Thm.DISCH tm rule) (th :: used)))
  in
    if refutes proof then specialize (Thm.hyp proof) proof [] else original
  end

fun mkthm_with mode checkpoint level assumption trace_assumptions
               justification =
  let
    val (shorter, sum) = cancel_summands justification
    fun replay leaf =
      reconstruct mode checkpoint level leaf assumption shorter justification
    val first = replay Lib.I
    val theorem =
      if refutes first orelse mode <> Final then first
      else schematic checkpoint assumption sum replay first
    val _ =
      linarithData.trace_thm level 2 "replayed certificate:" theorem
  in
    if refutes theorem then theorem
    else
      let
        val _ = trace_assumptions ()
        val _ = linarithData.trace_thm level 1 "Proved:" theorem
        val message =
          "Linear arithmetic should have refuted the assumptions but " ^
          "failed to."
        val _ = HOL_WARNING "linarithReplay" "mkthm" message
      in
        raise ERR "mkthm" message
      end
  end

fun mkthm level assumptions justification =
  let
    val indexed = Vector.fromList assumptions
    fun assumption index = Vector.sub (indexed, index)
    fun trace_assumptions () =
      linarithData.trace_items level 1 "Assumptions:"
        Parse.thm_to_string assumptions
  in
    mkthm_with Final NONE level assumption trace_assumptions justification
  end

(* Both replay paths use this operation to select neqE from the instance
   belonging to the disequality's carrier.  REL_NEQ is the only encoding
   to test for: decomp canonicalises a negated equality into it (see
   linarithSolve.sig). *)
fun is_disequality tm =
  case linarithDecomp.for_refutation tm of
      SOME (Decomp {rel = REL_NEQ, ...}) => true
    | _ => false

datatype split = Split of thm * term * term

fun extract_split theorem =
  let
    val (left_imp, rest) = boolSyntax.dest_imp (Thm.concl theorem)
    val (left, left_result) = boolSyntax.dest_imp left_imp
    val (right_imp, result) = boolSyntax.dest_imp rest
    val (right, right_result) = boolSyntax.dest_imp right_imp
  in
    if Term.aconv left_result boolSyntax.F andalso
       Term.aconv right_result boolSyntax.F andalso
       Term.aconv result boolSyntax.F
    then Split (theorem, left, right)
    else raise ERR "extract_split" "neqE has an unexpected conclusion"
  end

(* Which assumptions are splittable is decided by exactly the test the
   search used -- the disequality-elimination step inside linarithSolve
   asks whether a row is a disequality and whether it is discrete, which
   are is_disequality and the instance's discreteness here -- because
   the search emits one justification per case it generated and replay
   has to produce the matching goal for each.  Answering NONE for an
   assumption the search split leaves refute_tac_with's THENL with more
   tactics than goals, and the arity mismatch is what the user then
   sees.  So neqE not applying to an assumption that passed the test is
   an ill-formed instance, and is reported as one here. *)
fun split_assumption discrete_only assumption =
  case Lib.total instance_of_term assumption of
      NONE => NONE
    | SOME instance =>
        if not (is_disequality assumption) then NONE
        else if discrete_only andalso
                not (Option.isSome (#discrete instance))
        then NONE
        else
          let
            val theorem = Thm.ASSUME assumption
          in
            case match_implications
                   (#neqE (linarithData.instance_implications instance))
                   theorem of
                SOME implication => SOME (extract_split implication)
              | NONE =>
                  raise ERR "split_assumption"
                    ("the neqE of the linarith instance for " ^
                     Parse.type_to_string (#ty instance) ^
                     " does not apply to\n" ^
                     Parse.thm_to_string theorem)
          end

fun finish_forward conclusion negated false_theorem =
  if boolSyntax.is_neg conclusion then
    Thm.NOT_INTRO (Thm.DISCH negated false_theorem)
  else Thm.CCONTR conclusion false_theorem

fun find_split split assumptions =
  let
    fun find _ [] = NONE
      | find prefix (assumption :: rest) =
          case split assumption of
              SOME split => SOME (List.revAppend (prefix, rest), split)
            | NONE => find (assumption :: prefix) rest
  in
    find [] assumptions
  end

fun neq_elim_step (common, Split (split, left, right)) =
  let
    val goals =
      [(common @ [left], boolSyntax.F),
       (common @ [right], boolSyntax.F)]
    fun justify [left_false, right_false] =
          Thm.MP
            (Thm.MP split (Thm.DISCH left left_false))
            (Thm.DISCH right right_false)
      | justify _ =
          raise ERR "neq_elim_tac" "invalid justification"
  in
    (goals, justify)
  end

(* Tactical.REPEAT ends its loop on any HOL_ERR, so it cannot tell the
   "nothing left to split" that legitimately ends this one from the
   diagnostic split_assumption raises where replay and search disagree,
   and would leave the user with the arity mismatch that diagnostic
   exists to replace.  Hence the loop written out: it ends exactly where
   find_split reports no splittable disequality. *)
fun neq_elim_tac discrete_only =
  let
    val splits = ref Termtab.empty
    fun split assumption =
      (* Decomposition produces REL_NEQ only for a negated equality. *)
      if not (boolSyntax.is_neg assumption andalso
              boolSyntax.is_eq (boolSyntax.dest_neg assumption)) then NONE
      else
        case Termtab.lookup (!splits) assumption of
            SOME result => result
          | NONE =>
              let val result = split_assumption discrete_only assumption
              in
                splits := Termtab.update (assumption, result) (!splits);
                result
              end
    fun eliminate (goal as (assumptions, conclusion)) ctxt =
      if not (Term.aconv conclusion boolSyntax.F) then
        Tactical.ALL_TAC goal ctxt
      else
        case find_split split assumptions of
            NONE => Tactical.ALL_TAC goal ctxt
          | SOME found =>
              let
                fun step (_ : goal) _ = neq_elim_step found
              in
                Tactical.THEN (step, eliminate) goal ctxt
              end
  in
    eliminate
  end

fun append_negated_tac (assumptions, conclusion) _ =
  let
    val negated = negate conclusion
    val goal = (assumptions @ [negated], boolSyntax.F)
    fun justify [false_theorem] =
          finish_forward conclusion negated false_theorem
      | justify _ =
          raise ERR "append_negated_tac" "invalid justification"
  in
    ([goal], justify)
  end

fun justification_tac_with mode checkpoint justification
      (assumptions, goal) ctxt =
  let
    val level = traceUtil.level_of linarithData.tracer ctxt
    (* Validate the whole context before charging replay. Use ASSUME
       for the kernel's diagnostic if a premise is malformed. *)
    val _ =
      List.app (fn tm =>
        if Term.type_of tm = Type.bool then () else ignore (Thm.ASSUME tm))
        assumptions
    val terms = Vector.fromList assumptions
    val proved = Array.array (Vector.length terms, NONE)
    fun assumption index =
      case Array.sub (proved, index) of
          SOME theorem => theorem
        | NONE =>
            let
              val theorem = Thm.ASSUME (Vector.sub (terms, index))
            in
              Array.update (proved, index, SOME theorem);
              theorem
            end
    fun trace_assumptions () =
      linarithData.trace_items level 1 "Assumptions:"
        (Parse.thm_to_string o Thm.ASSUME) assumptions
  in
    Tactic.ACCEPT_TAC
      (mkthm_with mode checkpoint level assumption trace_assumptions
         justification)
      (assumptions, goal) ctxt
  end

fun refute_tac_with mode checkpoint split_neq justifications =
  let
    fun split_tac goal ctxt =
      if split_neq then
        (* Branches share the same disequalities. Reuse their kernel
           split theorems across branches within this replay. Each pass
           has its own cache because the first omits dense carriers. *)
        Tactical.THEN (neq_elim_tac true, neq_elim_tac false) goal ctxt
      else Tactical.ALL_TAC goal ctxt
    val leaves =
      List.map (justification_tac_with mode checkpoint) justifications
  in
    Tactical.THEN
      (append_negated_tac, Tactical.THENL (split_tac, leaves))
  end

fun refutation_with mode limited level budget config assumptions conclusion =
  let
    fun replay (false, NONE) = (limited (); NONE)
      | replay (split_neq, result) =
          let
            fun charge b () = searchBudget.charge b searchBudget.Normalization
            fun prepare proof =
              let
                val tac = refute_tac_with mode (Option.map charge budget)
                            split_neq proof
                fun guarded goal ctxt =
                  (check_registry mode;
                   tac goal ctxt before check_registry mode)
              in
                case mode of Registered _ => guarded | _ => tac
              end
          in Option.map prepare result end
  in
    case prove_omitting level budget config linarithDecomp.vacuous
           linarithDecomp.decomp linarithDecomp.is_nonnegative
           assumptions conclusion of
        Immediate result => Immediate (replay result)
      | Deferred search => Deferred (fn () =>
          (check_registry mode; replay (search ())))
  end

val supporting_refutation = refutation_with Supporting
fun registered_refutation level budget assumptions target =
  refutation_with (Registered (linarithData.generation ())) (fn () => ())
    level (SOME budget) linarithData.default_config assumptions target
val refutation_noting = refutation_with Final
val refutation = refutation_noting (fn () => ())

fun refute level config assumptions conclusion =
  finish (refutation level NONE config assumptions conclusion)

datatype refutation_outcome =
    RefutationReady of tactic
  | RefutationExhausted
  | RefutationLimitReached of
      {kind : searchBudget.kind, usage : searchBudget.usage}

fun budgeted search level budget config assumptions conclusion =
  (case finish (search level (SOME budget) config assumptions conclusion)
   of
       SOME tactic => RefutationReady tactic
     | NONE => RefutationExhausted)
  handle searchBudget.LimitReached (kind, usage) =>
    RefutationLimitReached {kind = kind, usage = usage}

val refute_budgeted = budgeted refutation
val supporting = supporting_refutation (fn () => ())

(* The forward proof is the tactic replay run on a goal made of the
   premises' own conclusions.  Reproducing the disequality case split a
   second time as a tree of theorems would have to stay case-for-case in
   step with refute_tac_with, since both consume the one justification list
   in the order the search's disequality elimination generated it. *)
fun fwd_prove_in ctxt config theorems conclusion =
  let
    val level = traceUtil.level_of linarithData.tracer ctxt
    val hypotheses = List.map Thm.concl theorems
    val tactic =
      case finish (supporting level NONE config hypotheses conclusion) of
          SOME tactic => tactic
        | NONE =>
            raise ERR "fwd_prove_in" "linear arithmetic found no proof"
    val (goals, validation) = tactic (hypotheses, conclusion) ctxt
    val _ =
      if null goals then ()
      else raise ERR "fwd_prove_in" "replay left a subgoal open"
    val theorem = Lib.rev_itlist PROVE_HYP theorems (validation [])
    val _ = linarithData.trace_thm level 2 "forward proof:" theorem
  in
    theorem
  end

datatype budget_outcome =
    ReplayProved of thm
  | ReplayExhausted
  | ReplayLimitReached of
      {kind : searchBudget.kind, usage : searchBudget.usage}

fun fwd_prove_budgeted_in ctxt budget config theorems conclusion =
  let
    val hypotheses = List.map Thm.concl theorems
    fun charge () =
      searchBudget.charge budget searchBudget.Normalization
  in
    case budgeted supporting (traceUtil.level_of linarithData.tracer ctxt)
           budget config hypotheses conclusion of
        RefutationExhausted => ReplayExhausted
      | RefutationLimitReached {kind, usage} =>
          ReplayLimitReached {kind = kind, usage = usage}
      | RefutationReady tactic =>
          let
            val _ = charge ()
            val (goals, validation) = tactic (hypotheses, conclusion) ctxt
            val _ =
              if null goals then ()
              else raise ERR "fwd_prove_budgeted_in"
                "replay left a subgoal open"
            val _ = charge ()
            val proof = validation []
            fun discharge premise theorem =
              (charge (); PROVE_HYP premise theorem)
            val theorem =
              Lib.rev_itlist discharge theorems proof
          in
            ReplayProved theorem
          end
  end
  handle searchBudget.LimitReached (kind, usage) =>
    ReplayLimitReached {kind = kind, usage = usage}

end
