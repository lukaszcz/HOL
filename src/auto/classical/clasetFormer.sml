structure clasetFormer :> clasetFormer =
struct

open Abbrev HolKernel boolSyntax

val ERR = mk_HOL_ERR "clasetFormer"

fun left_side theorem = lhs (snd (strip_forall (concl theorem)))

fun head_constant theorem = #1 (strip_comb (left_side theorem))

(* A declaration that is not an equation whose left side has a constant
   head names no former the intake could look for.  It is dropped with a
   warning where it is applied, at the declaration and at each reload of
   the theory, as clasetLib drops an ill-formed persistent rule, so the
   table holds only equations with a head. *)
fun apply_former_delta (delta as ThmSetData.ADD (name, theorem)) table =
      if (is_const (head_constant theorem) handle HOL_ERR _ => false)
      then thmTable.apply_delta delta table
      else
        (HOL_WARNING "clasetFormer" "set_former"
           ("Dropping ill-formed set_former declaration " ^
            KernelSig.name_toString name ^
            ": not an equation whose left side has a constant head");
         table)
  | apply_former_delta delta table = thmTable.apply_delta delta table

val set_former_data =
  thmTable.register
    {settype = "set_former", initial_value = Symtab.empty,
     apply_delta = apply_former_delta,
     apply_to_global = apply_former_delta}

fun remove_set_former name =
  thmTable.remove
    {data = set_former_data, apply_to_global = apply_former_delta,
     error = ERR "remove_set_former"} name

(* An equation is more specific than another when the other rewrites its
   left side and it does not rewrite the other's: the plain former
   [{x | P x}] is the former [{f x | P x}] of the identity, and read
   through the latter it would come out as [?x. v = x /\ P x].  Matching
   is an instance preorder, so its strict part is acyclic and some
   equation always has none more specific than itself; the equations are
   taken in that order, ties in the table's. *)
fun specific_first [] = []
  | specific_first equations =
      let
        fun rewrites (_, rewrite) (left, _) = can rewrite left
        fun more_specific (equation, other) =
          rewrites other equation andalso not (rewrites equation other)
        fun covered equation =
          List.exists (fn other => more_specific (other, equation))
            equations
        val (first, rest) = Lib.pluck (not o covered) equations
      in
        first :: specific_first rest
      end

datatype scope = Everywhere | AtMemberships

(* Read Everywhere, a former a search would meet only once a rule is
   instantiated -- the [{y | P y}] of [x IN IMAGE f {y | P y}], which an
   image's elimination turns into a membership -- reaches it already
   read.  Read AtMemberships, only the set of a membership [x IN former],
   or the former applied as [former x], is read, and the membership is
   reduced where it stands, so the rest of the term stays as written --
   a former that is not read keeps the memberships inside it too.  A
   reading's own formers are read in turn, since a tupled former reads
   as a membership in another former.  Instantiation leaves beta
   redexes, and the memberships in a reading are too;
   [clasetNorm.goal_reduce_conv] is the reduction the engines give a goal
   anyway. *)
fun reading_conv theorems =
  let
    val heads = Lib.op_mk_set same_const (map head_constant theorems)
    val rewrite =
      Conv.FIRST_CONV
        (map #2
          (specific_first
            (map (fn theorem =>
                    (left_side theorem, Conv.HO_REWR_CONV theorem))
                 theorems)))
    fun registered tm = is_const tm andalso List.exists (same_const tm) heads
    fun former tm = registered (#1 (strip_comb tm))
    fun membership set_conv =
      SOME (Conv.THENC (set_conv rewrite, clasetNorm.goal_reduce_conv))
    fun site Everywhere tm = if former tm then SOME rewrite else NONE
      | site AtMemberships tm =
          if is_comb tm then
            let val (operator, set) = dest_comb tm
            in
              if is_comb operator andalso same_const (rator operator) IN_tm
                 andalso former set
              then membership Conv.RAND_CONV
              else if former operator andalso type_of tm = Type.bool then
                membership Conv.RATOR_CONV
              else NONE
            end
          else NONE
    fun walk scope tm =
      case Option.mapPartial (fn conv => Lib.total conv tm) (site scope tm)
      of
          SOME equation =>
            Thm.TRANS equation
              (Conv.QCONV (walk scope) (rhs (concl equation)))
        | NONE => descend scope tm
    and descend AtMemberships tm =
          if former tm then raise Conv.UNCHANGED
          else descend_into AtMemberships tm
      | descend Everywhere tm = descend_into Everywhere tm
    and descend_into scope tm =
      if is_comb tm then Conv.COMB_CONV (walk scope) tm
      else if is_abs tm then Conv.ABS_CONV (walk scope) tm
      else raise Conv.UNCHANGED
    fun mentions tm = can (find_term registered) tm
    fun everywhere tm =
      if mentions tm then
        let val equation = walk Everywhere tm
        in
          Thm.TRANS equation
            (clasetNorm.goal_reduce_conv (rhs (concl equation)))
        end
      else raise Conv.UNCHANGED
    fun at_memberships tm =
      if mentions tm then walk AtMemberships tm else raise Conv.UNCHANGED
  in
    {conversion = fn Everywhere => everywhere
                   | AtMemberships => at_memberships,
     mentions = mentions}
  end

(* The [set_former] table is an immutable value the context owns, so its
   identity keys its reading. *)
val reading_of =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 4 (Lib.curry Portable.pointer_eq)
      (fn table =>
         case Symtab.fold_rev (fn (_, theorem) => fn theorems =>
                                 theorem :: theorems)
                table []
         of
             [] => NONE
           | theorems => SOME (reading_conv theorems)))

(* Which of the facts mention a former, or NONE where none does.  An
   invocation's facts are mostly the same statements call after call,
   rebuilt or not, so the answer is kept for the few most recent lists;
   it depends on the statements alone. *)
val facts_mentioning =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 4
      (fn (mentions, facts) => fn (mentions', facts') =>
         Portable.pointer_eq (mentions, mentions') andalso
         memoUtil.same_statements facts facts')
      (fn (mentions, facts) =>
         let val flags = map (mentions o concl) facts
         in if List.exists Lib.I flags then SOME flags else NONE end))

(* The goal in its reading, with the step back: the conclusion read
   backwards, each assumption read forwards where the proof uses it. *)
fun read_goal conversion (assumptions, conclusion) =
  let
    fun reading tm = SOME (conversion tm) handle Conv.UNCHANGED => NONE
    fun read (SOME equation) _ = rhs (concl equation)
      | read NONE tm = tm
    val conclusion_reading = reading conclusion
    val assumption_readings = map reading assumptions
    fun discharge (SOME equation, assumption) theorem =
          Drule.PROVE_HYP (EQ_MP equation (ASSUME assumption)) theorem
      | discharge (NONE, _) theorem = theorem
    fun justify theorem =
      List.foldl (fn (pair, theorem) => discharge pair theorem)
        (case conclusion_reading of
             SOME equation => EQ_MP (Thm.SYM equation) theorem
           | NONE => theorem)
        (ListPair.zip (assumption_readings, assumptions))
  in
    if Option.isSome conclusion_reading orelse
       List.exists Option.isSome assumption_readings
    then
      SOME
        ((ListPair.map (fn (r, tm) => read r tm)
            (assumption_readings, assumptions),
          read conclusion_reading conclusion),
         justify)
    else NONE
  end

(* The stored rules in the reading the goal is given: a rule stated
   about a former, such as the finiteness of [{n | n < k}], meets the
   goal's reading of the former only if it is read as well.  The context's
   claset changes rarely, so the restated one is kept for the few most
   recent clasets and readings. *)
val read_claset =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 4
      (fn (cs, conversion) => fn (cs', conversion') =>
         Portable.pointer_eq (cs, cs') andalso
         Portable.pointer_eq (conversion, conversion'))
      (fn (cs, conversion) =>
         clasetLib.restate_rules
           (fn theorem =>
              SOME (EQ_MP (conversion (concl theorem)) theorem)
              handle Conv.UNCHANGED => NONE)
           cs))

(* The one invocation the classical engines share with the tableau: the
   place where the goal, its assumptions, the facts the user supplies and
   the context's claset all arrive together with the context that holds
   the [set_former] table.  Read AtMemberships, the claset is left as
   stated: a rule about a former meets the former as the goal keeps it.
   The clasimp and aesop tactics have their own invocations, whose
   simpset reads memberships in formers already and whose rules meet the
   formers as the user wrote them.  The claset is the one given, which
   [with_context_claset] takes from the context, as [prepare] makes it
   ready for the facts once it is read; [prepare] also gives what the
   body is to know of the claset it made. *)
fun with_prepared_claset prepare scope consumer =
  let
    val options =
      {iff_prefix = "", extra_markers = clasetLib.no_extra_markers,
       consumer = consumer}
  in
    fn body => fn cs => fn theorems => fn goal => fn ctxt =>
      let
        fun invoke cs facts goal ctxt =
          let val (prepared, made) = prepare ctxt facts cs
          in
            clasetLib.with_invocation_fact_env options
              (fn invocation_cs => fn _ => fn _ => fn _ =>
                 body made invocation_cs)
              prepared
              (NONE : unit clasetLib.invocation_simpset option) facts goal
              ctxt
          end
      in
        case reading_of (#get_global_value_of set_former_data ctxt) of
            NONE => invoke cs theorems goal ctxt
          | SOME {conversion = by_scope, mentions} =>
              let
                val conversion = by_scope scope
                val read_cs =
                  case scope of
                      Everywhere => invoke (read_claset (cs, conversion))
                    | AtMemberships => invoke cs
                val facts =
                  case facts_mentioning (mentions, theorems) of
                      NONE => theorems
                    | SOME flags =>
                        ListPair.map
                          (fn (true, theorem) =>
                                Conv.CONV_RULE conversion theorem
                            | (false, theorem) => theorem)
                          (flags, theorems)
              in
                case read_goal conversion goal of
                    NONE => read_cs facts goal ctxt
                  | SOME (read, justify) =>
                      let val (goals, validation) = read_cs facts read ctxt
                      in (goals, justify o validation) end
              end
      end
  end

fun with_given_claset scope consumer =
  let
    val run =
      with_prepared_claset (fn _ => fn _ => fn cs => (cs, ())) scope consumer
  in
    fn body => run (fn () => body)
  end

fun with_context_claset scope consumer =
  let
    val given = with_given_claset scope consumer
  in
    fn body => fn theorems => fn goal => fn ctxt =>
      given body (clasetLib.the_claset_of ctxt) theorems goal ctxt
  end

end
