structure clasetUnify :> clasetUnify =
struct

open HolKernel

type meta = clasetMeta.meta
type tymeta = clasetMeta.tymeta
type store = clasetMeta.store

datatype mode = Match | Unify
type rule_metas = {terms : meta list, types : tymeta list}
datatype imitation = NoImitation | Constant | LastArguments
type config = {mode : mode, rule_metas : rule_metas, imitate : imitation}

val same_meta = clasetMeta.same_meta
val same_tymeta = clasetMeta.same_tymeta

fun term_is_rule ({terms, ...} : rule_metas) tm =
  List.exists (same_meta tm) terms

fun type_is_rule ({types, ...} : rule_metas) ty =
  List.exists (same_tymeta ty) types

fun flexible_term ({mode, rule_metas, ...} : config) tm =
  clasetMeta.is_meta tm andalso
  (case mode of
     Unify => true
   | Match => term_is_rule rule_metas tm)

fun flexible_type ({mode, rule_metas, ...} : config) ty =
  clasetMeta.is_tymeta ty andalso
  (case mode of
     Unify => true
   | Match => type_is_rule rule_metas ty)

fun norm_type store ty = clasetMeta.norm_type store ty

fun fold_pairs step store ([], []) = SOME store
  | fold_pairs step store (left :: lefts, right :: rights) =
      (case step store (left, right) of
         NONE => NONE
       | SOME store' => fold_pairs step store' (lefts, rights))
  | fold_pairs _ _ _ = NONE

fun unify_types store config pair =
  let
    fun recurse current (raw_left, raw_right) =
      let
        (* Rebuilding a stale type operator can fail even on shared input. *)
        val left = norm_type current raw_left
        val right =
          if Portable.pointer_eq (raw_left, raw_right) then left
          else norm_type current raw_right
      in
        if left = right then SOME current
        else if flexible_type config left then
          clasetMeta.bind_ty (left, right) current
        else if flexible_type config right then
          clasetMeta.bind_ty (right, left) current
        else if is_vartype left orelse is_vartype right then NONE
        else
          let
            val {Thy = left_thy, Tyop = left_op, Args = left_args} =
              dest_thy_type left
            val {Thy = right_thy, Tyop = right_op,
                 Args = right_args} = dest_thy_type right
          in
            if left_thy <> right_thy orelse left_op <> right_op orelse
               length left_args <> length right_args
            then NONE
            else fold_pairs recurse current (left_args, right_args)
          end
      end
  in
    recurse store pair
  end

fun distinct_terms [] = true
  | distinct_terms [_] = true
  | distinct_terms [left, right] = not (aconv left right)
  | distinct_terms terms =
      let
        fun distinct _ [] = true
          | distinct seen (term :: rest) =
              not (HOLset.member (seen, term)) andalso
              distinct (HOLset.add (seen, term)) rest
      in
        distinct Term.empty_tmset terms
      end

datatype pattern = NoPattern | Pattern of term

fun pattern_binding store config (head, args) target =
  if flexible_term config head andalso not (null args) andalso
     List.all (clasetMeta.is_eigen store) args andalso
     distinct_terms args
  then Pattern (Term.list_mk_abs (args, target))
  else NoPattern

fun membership_head head =
  case total dest_thy_const head of
      SOME {Thy = "bool", Name = "IN", ...} => true
    | _ => false

(* [IN] is a boolTheory constant, [IN = \x f. f x], so [x IN P] and [P x]
   are one proposition written two ways, and a rule stated with one has to
   meet a goal stated with the other.  The crossing is made here, by
   unfolding a membership that faces an application, rather than by
   rewriting the terms beforehand: what a metavariable binds to has to stay
   a subterm the other side actually contains, so that a residual goal
   comes back written the way it was posed. *)
fun uncross application =
  case application of
      (head, [item, set]) =>
        if membership_head head then
          let val applied = mk_comb (set, item)
          in SOME (if is_abs set then beta_conv applied else applied) end
        else NONE
    | _ => NONE

(* A membership can also meet the application crossing unfolds it to.
   A pair reader can expose another head altogether, even when the pair
   is already written out. Keep the application itself: it is not rigid
   for [rigid_apart]. *)
fun head_readings tm =
  let
    val application as (head, _) = strip_comb tm
  in
    if clasetNet.reads_pairs head then [tm]
    else
      head ::
      (case uncross application of
           SOME crossed => head_readings crossed
         | NONE => [])
  end

(* Don't unfold membership to decide whether to try closing: nested
   crossings can duplicate an argument at every level. For a tupled
   abstraction applied to an unknown pair we can avoid writing it out
   just to see a clash. A constant heading the body survives substitution
   for either component, unless it too reads a pair or a membership. *)
fun closing_heads tm =
  let
    val (head, args) = strip_comb tm
    fun under inner =
      if not (is_abs inner) then [tm]
      else
        let val (result, _) = strip_comb (Term.body inner)
        in
          if is_const result andalso not (membership_head result) andalso
             not (clasetNet.reads_pairs result)
          then [head, result]
          else [tm]
        end
    fun tuple [f, pair] =
          if same_const head pairSyntax.uncurry_tm andalso
             clasetMeta.is_meta pair andalso is_abs f
          then under (Term.body f)
          else [tm]
      | tuple _ = [tm]
  in
    if clasetNet.reads_pairs head then tuple args
    else if membership_head head then [tm]
    else [head]
  end

(* Two heads no binding brings together: constants apart, a constant and
   a variable that is no unknown, or two such variables of other names. *)
fun rigid_apart (left, right) =
  let
    fun rigid tm =
      is_const tm orelse (is_var tm andalso not (clasetMeta.is_meta tm))
  in
    rigid left andalso rigid right andalso
    (if is_const left andalso is_const right then
       not (same_const left right)
     else if is_var left andalso is_var right then
       fst (dest_var left) <> fst (dest_var right)
     else true)
  end

(* A term with every pair its head reads that is written out read. *)
fun read_out term =
  case clasetNet.pair_reader term of
      NONE => term
    | SOME {pair, at} =>
        let val pair' = read_out pair
        in
          if pairSyntax.is_pair pair' then read_out (at pair')
          else if Portable.pointer_eq (pair', pair) then term
          else at pair'
        end

fun write_pair_out unknown store =
  if not (clasetMeta.is_open_meta store unknown) then NONE else
  let
    val allow = clasetMeta.allowed store unknown
    val (first_type, second_type) = pairSyntax.dest_prod (type_of unknown)
    val (first, store) =
      clasetMeta.new_meta {allow = allow, ty = first_type} store
    val (second, store) =
      clasetMeta.new_meta {allow = allow, ty = second_type} store
  in
    Option.map (fn written => ([first, second], written))
      (clasetMeta.bind (unknown, pairSyntax.mk_pair (first, second)) store)
  end

fun unify store (config : config) pair =
  let
    (* Meeting FST p with FST q as written can commit to p = q, though
       a later argument needs only their first components to agree. If
       that happens, try the component reading from the original store. *)
    datatype reading = Written | MatchedReader | Components
    val reading = ref Written
    fun open_pair term = clasetMeta.is_meta (clasetNet.pair_unknown term)
    fun prefer_components (left, right) =
      !reading = Components andalso
      isSome (clasetNet.pair_reader left) andalso
      isSome (clasetNet.pair_reader right)

    fun bind_term current (left, right) =
      if flexible_term config left then
        clasetMeta.bind (left, right) current
      else if flexible_term config right then
        clasetMeta.bind (right, left) current
      else NONE

    fun recurse already_normal current (raw_left, raw_right) =
      if Portable.pointer_eq (raw_left, raw_right) then SOME current
      else
        case unify_types current config (type_of raw_left, type_of raw_right) of
            NONE => NONE
          | SOME typed_store =>
              let
                val (left, right) =
                  if already_normal andalso
                     Portable.pointer_eq (current, typed_store)
                  then (raw_left, raw_right)
                  else
                    (clasetMeta.norm typed_store raw_left,
                     clasetMeta.norm typed_store raw_right)
              in
                if aconv left right then SOME typed_store
                else if prefer_components (left, right) orelse
                        confines typed_store (left, right) orelse
                        confines typed_store (right, left)
                then
                  case either_written_out typed_store (left, right) of
                      NONE => compare_terms typed_store (left, right)
                    | success => success
                else
                  case compare_terms typed_store (left, right) of
                      NONE => either_written_out typed_store (left, right)
                    | success => success
              end

    and either_written_out current (left, right) =
      case written_out current (left, right) of
          NONE => written_out current (right, left)
        | success => success

    (* Whether an unknown meets a reader of a pair that holds, or may come
       to hold, a variable the unknown may not.  Bound to [FST ?p], or to
       [FST (?a, ?b)], it would keep the variable from the component not
       read too. *)
    and confines current (unknown, term) =
      flexible_term config unknown andalso
      isSome (clasetNet.pair_reader term) andalso
      clasetMeta.is_open_meta current unknown andalso
      let
        val admits = clasetMeta.admits current unknown
        fun kept variable =
          if clasetMeta.is_open_meta current variable then
            List.all admits (clasetMeta.allowed current variable)
          else admits variable
      in
        not (List.all kept (free_vars term))
      end

    (* Where nothing else meets them, a reader of a pair ([FST s], [SND s],
       [UNCURRY f s]) meets a term as what it reads: a pair written out is
       read, and an unknown one is written out first, as two new unknowns
       that may hold what it may.  Every pair is one, so no unifier is
       lost.  The first-order reading comes first, so [FST ?p] meets
       [FST q] as [?p] meets [q]; only where that would narrow the pair
       ([confines]) does it come last.  Where any formula would meet a
       rule's own so ([clasetNet.reads_any_formula]), the rule's stays as
       it is: a goal's is met by an assumption as [?P] is. *)
    and written_out current (term, other) =
      case clasetNet.pair_reader term of
          NONE => NONE
        | SOME _ =>
            let val read = read_out term
            in
              if clasetNet.reads_any_formula
                   (term_is_rule (#rule_metas config)) read
              then NONE
              else if not (Portable.pointer_eq (read, term)) then
                recurse false current (read, other)
              else
                let val unknown = clasetNet.pair_unknown term
                in
                  if #mode config = Unify andalso
                     flexible_term config unknown
                  then
                    Option.mapPartial
                      (fn (_, written) => recurse false written (term, other))
                      (write_pair_out unknown current)
                  else NONE
                end
            end

    and compare_terms typed_store (left, right) =
      let
        val left_application as (left_head, left_args) = strip_comb left
        val right_application as (right_head, right_args) = strip_comb right
        (* Components are normal under the store that produced them.
           A previous component can bind a metavariable or a type. *)
        fun descend current =
          recurse (Portable.pointer_eq (current, typed_store)) current
        fun paired () =
          if length left_args <> length right_args then NONE
          else if flexible_term config left_head orelse
                  flexible_term config right_head
          then
            (case descend typed_store (left_head, right_head) of
               NONE => NONE
             | SOME head_store =>
                 fold_pairs descend head_store
                   (left_args, right_args))
          else if aconv left_head right_head then
            fold_pairs descend typed_store (left_args, right_args)
          else NONE
        fun applied (head, args) =
          flexible_term config head andalso not (null args)
        (* [?P ?x] meets [T] as [\x. T]. *)
        fun constant (application as (head, args), other) =
          if applied application andalso null (free_vars other) then
            clasetMeta.bind
              (head, list_mk_abs (map (genvar o type_of) args, other))
              typed_store
          else NONE
        (* [?P ?x] meets [f a x] as [\x. f a x], and [f a b], where [b]
           is no bound name, with [f a] for [?P]. *)
        fun last_arguments (application as (head, args), other) =
          let
            val (other_head, other_args) = strip_comb other
            val kept = length other_args - length args
          in
            if applied application andalso kept > 0 then
              let val last = List.drop (other_args, kept)
              in
                case fold_pairs descend typed_store (args, last) of
                    NONE => NONE
                  | SOME store =>
                      case pattern_binding store config (head, last) other of
                          Pattern residue =>
                            clasetMeta.bind (head, residue) store
                        | NoPattern =>
                            descend store
                              (head,
                               list_mk_comb
                                 (other_head, List.take (other_args, kept)))
              end
            else NONE
          end
        fun imitated imitation =
          case imitation (left_application, right) of
              NONE => imitation (right_application, left)
            | success => success
        (* The pairing of heads and arguments comes first, imitation
           only where it fails. *)
        fun approximate () =
          case paired () of
              NONE =>
                (case #imitate config of
                     NoImitation => NONE
                   | Constant => imitated constant
                   | LastArguments => imitated last_arguments)
            | success => success

        fun structural () =
          case (dest_term left, dest_term right) of
            (VAR _, _) => bind_term typed_store (left, right)
          | (_, VAR _) => bind_term typed_store (right, left)
          | (CONST _, CONST _) => NONE
          | (COMB (left_fun, left_arg),
             COMB (right_fun, right_arg)) =>
              (case descend typed_store (left_fun, right_fun) of
                 NONE => NONE
               | SOME function_store =>
                   descend function_store (left_arg, right_arg))
          | (LAMB (left_var, left_body),
             LAMB (right_var, right_body)) =>
              let
                val fresh = genvar (type_of left_var)
                val left' =
                  subst [left_var |-> fresh] left_body
                val right' =
                  subst [right_var |-> fresh] right_body
              in
                case clasetMeta.register_eigen fresh typed_store of
                  NONE => NONE
                | SOME scoped_store =>
                    recurse false scoped_store (left', right')
              end
          | _ => NONE
        (* A bare flexible metavariable binds to the other side whole,
           an applied unknown such as [?P ?x] included. *)
        fun bare_flexible (head, args) =
          null args andalso flexible_term config head
        fun after_patterns () =
          if bare_flexible left_application orelse
             bare_flexible right_application
          then structural ()
          else if (clasetMeta.is_meta left_head andalso
                   not (null left_args)) orelse
                  (clasetMeta.is_meta right_head andalso
                   not (null right_args))
          then approximate ()
          else structural ()

        fun try_right_pattern () =
          case pattern_binding typed_store config
            (right_head, right_args) left
          of
            NoPattern => after_patterns ()
          | Pattern residue =>
              (case clasetMeta.bind
                (right_head, residue) typed_store
               of
                 NONE => after_patterns ()
               | success => success)

        fun try_patterns () =
          case pattern_binding typed_store config
            (left_head, left_args) right
          of
            NoPattern => try_right_pattern ()
          | Pattern residue =>
              (case clasetMeta.bind
                (left_head, residue) typed_store
               of
                 NONE => try_right_pattern ()
               | success => success)
        (* Only the membership side moves, so the other keeps the shape
           its author gave it. *)
        fun crossed () =
          case (uncross left_application, uncross right_application) of
              (SOME left', NONE) =>
                recurse false typed_store (left', right)
            | (NONE, SOME right') =>
                recurse false typed_store (left, right')
            | _ => NONE
        fun with_crossing attempt =
          case attempt () of
              NONE => crossed ()
            | success => success
        fun is_unknown term =
          flexible_term config term andalso
          not (term_is_rule (#rule_metas config) term)
        (* A sum with an unknown of the goal as a summand meets a
           successor as the sum that this is: [?n + t] meets
           [SUC (SUC t)] as [2 + t], and [SUC (m + t)] as [SUC m + t].
           The simplifier writes [t + 2] with successors.  Of two unknown
           summands the second takes the number, as it is there. *)
        fun summed (sum, successor) =
          let
            val (first, second) = numSyntax.dest_plus sum
            fun meets (first', second') =
              fold_pairs descend typed_store
                ([first, second], [first', second'])
            fun predecessor (count, term) =
              if numSyntax.is_suc term then
                predecessor (count + 1, numSyntax.dest_suc term)
              else (count, term)
            fun with_successors (count, term) =
              funpow count numSyntax.mk_suc term
            val (count, base) = predecessor (0, successor)
            fun as_offset () =
              let val offset = numSyntax.term_of_int count
              in
                if is_unknown second then meets (base, offset)
                else meets (offset, base)
              end
          in
            if not (is_unknown first orelse is_unknown second) then NONE
            else
              case as_offset () of
                  NONE =>
                    if numSyntax.is_plus base then
                      let val (left, right) = numSyntax.dest_plus base
                      in
                        if is_unknown first then
                          meets (with_successors (count, left), right)
                        else meets (left, with_successors (count, right))
                      end
                    else NONE
                | success => success
          end
        fun meets_successor (sum, successor) =
          numSyntax.is_suc successor andalso numSyntax.is_plus sum
      in
        (* Function prefixes keep their rigid heads. A disagreement can
           succeed only if membership unfolding changes one of them. *)
        if same_const left_head right_head then
          (case with_crossing structural of
               NONE => NONE
             | answer =>
                 (if !reading = Written andalso #mode config = Unify andalso
                     clasetNet.reads_pairs left_head andalso
                     (open_pair left orelse open_pair right)
                  then reading := MatchedReader else ();
                  answer))
        else if is_const left_head andalso is_const right_head andalso
                not (membership_head left_head orelse
                     membership_head right_head)
        then
          if meets_successor (left, right) then
            summed (left, right)
          else if meets_successor (right, left) then
            summed (right, left)
          else NONE
        else with_crossing try_patterns
      end
  in
    case recurse false store pair of
        NONE => if !reading = MatchedReader then
                  (reading := Components; recurse false store pair)
                else NONE
      | answer => answer
  end

end
