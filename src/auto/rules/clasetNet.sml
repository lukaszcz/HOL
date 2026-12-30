(* =====================================================================
 * Term-indexing net for the claset.
 *
 * The [match] direction (stored pattern variables act as wildcards, the
 * query is rigid) is exactly what src/1/Ho_Net provides.  This net is a
 * separate implementation because it must ALSO support [unify], where the
 * query's own variables act as wildcards and so may match any stored
 * subterm.  That reverse direction needs [skip_one_m] to step over a whole
 * stored subterm, which relies on the uniform one-node-per-application
 * labelling below (Cmb/Lam/Cnst/Fvar/V).  Ho_Net folds the argument count
 * into its labels (Cnet of ... * int), so it cannot skip a subterm without
 * knowing that arity, and extending it lives on a path shared with every
 * simpset.  Keep [match] here consistent with Ho_Net's semantics.
 *
 * Both sides are labelled eta-contracted.  Isabelle's [Pure/net.ML] states
 * the same requirement -- its operands must be beta-eta-normal -- and here
 * it is forced by the engines themselves: [blastTerm.wkNorm] contracts
 * under a binder, so an assumption [!xs. C a xs] reaches the search as
 * [$! (C a)], while the elimination that takes a universal apart is stored
 * under [!y. P y].  Labelling the stored abstraction structurally would hide
 * that rule from the one formula it exists to decompose, although the
 * unifier that follows contracts both sides and succeeds.  Contracting at
 * each labelled node is what keeps the index's notion of a term the same
 * as theirs; Isabelle goes further and keys every abstraction as a
 * wildcard, which also covers near-eta redexes such as [%x. ?P (?f x)],
 * but resolution there is higher-order where the matcher and the unifier
 * here are first-order, so nothing but eta can bridge the two spellings.
 * ===================================================================== *)

structure clasetNet :> clasetNet =
struct

open HolKernel KernelTypes listUtil

type term = Term.term

datatype label =
    V
  | Cmb
  | Lam
  | Cnst of KernelSig.kernelname
  | Fvar of string

datatype 'a node = NODE of 'a list * (label * 'a node) list

(* [twins] are the values entered under two label sequences ([insert]),
   which a lookup reports once. *)
type 'a net = {root : 'a node, twins : 'a list}

val empty_node = NODE ([], [])
val empty = {root = empty_node, twins = []}

fun const_label tm =
  let val {Name, Thy, ...} = dest_thy_const tm
  in Cnst {Name = Name, Thy = Thy}
  end

fun fvar_label tm =
  let val (Name, _) = dest_var tm
  in Fvar Name
  end

fun is_bound checkpoint bvars tm =
  (checkpoint (); op_mem aconv tm bvars)

(* With de Bruijn indices a binder's display name can coincide with
   a free variable in its body. Only resolve bound occurrences by name
   where the term representation uses names for them. *)
val named_occurrences =
  let val x = mk_var ("x", Type.bool) in
    raw_fold {atom = K (K true), bv = K (K false), comb = K (K I),
              abs = K (K I)} 0 (mk_abs (x,x))
  end

(* In [\p. f (\x. p x)] the operand too must be contracted to
   expose the redex. Recognize an expansion of the variable in one
   pass, without opening and copying the body at each binder. Each
   abstraction requires a trailing argument expanding its own binder.
   Number binders from the outside so the test works both with named
   occurrences and with de Bruijn indices. *)
fun expanded checkpoint variable operand =
  if not (is_abs operand) then aconv operand variable
  else if not (free_in variable operand) then false
  else
    let
      exception Mismatch
      fun atom _ t =
        (checkpoint ();
         if not (is_var t) then raise Mismatch else
         fn (_, names) => fn head => fn args =>
           null args andalso
           case List.find (fn (v,_) => aconv v t) names of
               SOME (_,i) => i = head
             | NONE => false)
      fun bv _ i =
        (checkpoint ();
         fn (depth,_) => fn head => fn args =>
           null args andalso depth - i = head)
      fun app _ f x =
        (checkpoint ();
         fn env => fn head => fn args =>
           case args of
               [] => false
             | i::rest => f env head rest andalso x env i [])
      fun abs _ v body (depth,names) head args =
        let val i = depth + 1 in
          body (i, if named_occurrences then (v,i)::names else names)
            head (i::args)
        end
    in
      raw_fold {atom=atom, bv=bv, comb=app, abs=abs} 0 operand
        (0,[(variable,0)]) 0 []
      handle Mismatch => false
    end

(* [\y. f y] and [f] are the same function and the engines' terms are
   carried in whichever spelling reduction left, so the index answers for
   both: a labelled node is contracted first, and the walk contracts each
   child as it reaches it. *)
fun eta_contract checkpoint tm =
  if not (is_abs tm) then tm
  else
    let
      val (bvar, body) = dest_abs tm
      val body' = eta_contract checkpoint body
      fun rebuild () = if aconv body' body then tm else mk_abs (bvar, body')
    in
      if is_comb body' then
        let val (rator, rand) = dest_comb body'
        in
          if expanded checkpoint bvar rand andalso not (free_in bvar rator)
          then eta_contract checkpoint rator
          else rebuild ()
        end
      else rebuild ()
    end

(* A pattern holding a membership in an abstraction is entered twice:
   as written, and as its reduct.  The unifiers meet the membership as
   its reduct ([clasetUnify]'s crossing, blast's [meeting]), so
   [x IN (\y. P (SUC y))] is [P (SUC x)] to them, and only the reduct
   reaches an application [h (SUC a)] of a rigid head.  A query that
   keeps a membership in an unknown set, [t IN ?S], reaches only the
   membership as written, as it does in Isabelle, where such a set is a
   [Collect] and the rule stays a membership. *)
fun abstraction_membership tm =
  is_comb tm andalso is_abs (rand tm) andalso is_comb (rator tm) andalso
  same_const (rator (rator tm)) boolSyntax.IN_tm

fun reduced_reading tm0 =
  let val tm = eta_contract no_checkpoint tm0
  in
    if abstraction_membership tm then
      reduced_reading (beta_conv (mk_comb (rand tm, rand (rator tm))))
    else tm
  end

fun stored_label patvars bvars tm =
  if is_var tm andalso
     (HOLset.member (patvars, tm) orelse
      is_bound no_checkpoint bvars tm) then V
  else if is_var tm then fvar_label tm
  else if is_abs tm then Lam
  else if is_comb tm then Cmb
  else const_label tm

fun edge checkpoint label edges =
  Option.map #2 (findMeasured checkpoint (fn (l, _) => l = label) edges)

fun update_edge label update [] = [(label, update empty_node)]
  | update_edge label update ((entry as (label', child)) :: rest) =
      if label = label' then (label, update child) :: rest
      else entry :: update_edge label update rest

fun stored_labels_with reading patvars pat =
  let
    fun labels bvars tm0 rest =
      let
        val tm = reading tm0
        val label = stored_label patvars bvars tm
      in
        case label of
            Lam =>
              let val (bvar, body) = dest_abs tm
              in label :: labels (bvar :: bvars) body rest
              end
          | Cmb =>
              let val (rator, rand) = dest_comb tm
              in label :: labels bvars rator (labels bvars rand rest)
              end
          | _ => label :: rest
      end
  in
    labels [] pat []
  end

(* The label sequences a pattern is entered under: as written, and, where
   it holds a membership in an abstraction, as its reduct. *)
fun stored_forms patvars pat =
  let
    val holds_membership = ref false
    fun literal tm0 =
      let val tm = eta_contract no_checkpoint tm0
      in
        if abstraction_membership tm then holds_membership := true else ();
        tm
      end
    val written = stored_labels_with literal patvars pat
  in
    if !holds_membership then
      [written, stored_labels_with reduced_reading patvars pat]
    else [written]
  end

fun insert ({pat, patvars}, value) {root, twins} =
  let
    fun enter [] (NODE (tips, edges)) = NODE (value :: tips, edges)
      | enter (label :: labels) (NODE (tips, edges)) =
          NODE (tips, update_edge label (enter labels) edges)
  in
    case stored_forms patvars pat of
        [labels] => {root = enter labels root, twins = twins}
      | forms =>
          {root = List.foldl (fn (labels, node) => enter labels node) root
                    forms,
           twins = value :: twins}
  end

fun is_empty (NODE (tips, edges)) = null tips andalso null edges

(* A value entered under both of a pattern's label sequences and filtered
   out there leaves [twins] once, as it entered it once. *)
fun filter_at {pat, patvars} keep {root, twins} =
  let
    (* The node with the values at [labels] filtered, and those dropped. *)
    fun filter [] (NODE (tips, edges)) =
          let val (kept, dropped) = List.partition keep tips
          in (NODE (kept, edges), dropped)
          end
      | filter (label :: labels) (NODE (tips, edges)) =
          let
            fun descend [] = ([], [])
              | descend ((entry as (key, child)) :: rest) =
                  if key = label then
                    let val (child', dropped) = filter labels child
                    in
                      (if is_empty child' then rest else (key, child') :: rest,
                       dropped)
                    end
                  else
                    let val (rest', dropped) = descend rest
                    in (entry :: rest', dropped)
                    end
            val (edges', dropped) = descend edges
          in
            (NODE (tips, edges'), dropped)
          end
    fun remove_one _ [] = []
      | remove_one x (y :: rest) =
          if Portable.pointer_eq (x, y) then rest else y :: remove_one x rest
  in
    case stored_forms patvars pat of
        [labels] => {root = #1 (filter labels root), twins = twins}
      | forms =>
          let
            val (root', dropped) =
              List.foldl
                (fn (labels, (node, _)) => filter labels node)
                (root, []) forms
          in
            {root = root',
             twins = List.foldl (fn (x, rest) => remove_one x rest) twins
                       dropped}
          end
  end

(* A lookup's values with a twin's second report dropped.  Only a net
   holding a twin pays, and it rebuilds the list only where one repeats. *)
fun reported ({twins = [], ...} : 'a net) found = found
  | reported {twins, ...} found =
      let
        fun member x = List.exists (fn y => Portable.pointer_eq (x, y))
        fun repeats _ [] = false
          | repeats seen (x :: rest) =
              if member x twins then
                member x seen orelse repeats (x :: seen) rest
              else repeats seen rest
        fun drop _ [] = []
          | drop seen (x :: rest) =
              if member x twins then
                if member x seen then drop seen rest
                else x :: drop (x :: seen) rest
              else x :: drop seen rest
      in
        if repeats [] found then drop [] found else found
      end

(* A query with only one successful tip list can return it directly. *)
fun join left [] = left
  | join left right = left @ right

(* What a query offers the walk at one of its positions.  A schematic
   position meets any stored subterm; an opaque one is a rigid term the
   query cannot name, such as a tableau's Skolem for a goal's free
   variable, and meets a pattern variable or any pattern free variable:
   the pattern's may be the very one it stands for.  A bound variable
   meets only a pattern variable.  The rest are labelled as stored
   patterns are, with the positions below them. *)
datatype 'a view =
    Schematic
  | Opaque
  | BoundVar
  | Constant of KernelSig.kernelname
  | Free of string
  | Abstraction of 'a
  | Application of 'a * 'a

fun labelled (Constant name) rest = (Cnst name, rest)
  | labelled (Free name) rest = (Fvar name, rest)
  | labelled (Abstraction body) rest = (Lam, body :: rest)
  | labelled (Application (rator, rand)) rest = (Cmb, rator :: rand :: rest)
  | labelled _ _ = raise Fail "clasetNet.labelled: no label"

fun follow_measured checkpoint walk shape rest (NODE (_, edges)) suffix =
  let
    val vbranch =
      case edge checkpoint V edges of
          NONE => suffix
        | SOME node => walk rest node suffix
  in
    case shape of
        BoundVar => vbranch
      | _ =>
          let val (label, more) = labelled shape rest
          in
            case edge checkpoint label edges of
                NONE => vbranch
              | SOME node =>
                  appendMeasured checkpoint (walk more node []) vbranch
          end
  end

fun follow_plain walk shape rest (NODE (_, edges)) suffix =
  let
    fun wildcard [] = suffix
      | wildcard ((V, node) :: _) = walk rest node suffix
      | wildcard (_ :: more) = wildcard more
    fun exact (label, tasks) =
      let
        fun seek_exact suffix [] = suffix
          | seek_exact suffix ((key, node) :: more) =
              if key = label then walk tasks node suffix
              else seek_exact suffix more
        (* Scan each edge at most once.  The wildcard subtree's answers
           become the exact subtree's suffix, so exact answers come
           first, as in [follow_measured]. *)
        fun seek_both [] = suffix
          | seek_both ((V, node) :: more) =
              seek_exact (walk rest node suffix) more
          | seek_both ((key, node) :: more) =
              if key = label then walk tasks node (wildcard more)
              else seek_both more
      in
        seek_both edges
      end
  in
    case shape of
        BoundVar => wildcard edges
      | _ => exact (labelled shape rest)
  end

fun reads_pairs operator =
  same_const operator pairSyntax.fst_tm orelse
  same_const operator pairSyntax.snd_tm orelse
  same_const operator pairSyntax.uncurry_tm

(* A term that reads a pair, [FST s], [SND s] or [UNCURRY f s], and may be
   applied to more: the pair, and the term with another in its place, read
   where that one is written out. *)
fun pair_reader tm =
  let
    fun reader (head, args) =
      let
        fun reading pair component more =
          SOME
            {pair = pair,
             at = fn pair' =>
               case total pairSyntax.dest_pair pair' of
                   SOME components => list_mk_comb (component components, more)
                 | NONE =>
                     list_mk_comb
                       (head,
                        map (fn arg =>
                               if Portable.pointer_eq (arg, pair) then pair'
                               else arg) args)}
      in
        if same_const head pairSyntax.fst_tm then
          (case args of
               pair :: more => reading pair #1 more
             | [] => NONE)
        else if same_const head pairSyntax.snd_tm then
          (case args of
               pair :: more => reading pair #2 more
             | [] => NONE)
        else if same_const head pairSyntax.uncurry_tm then
          (case args of
               function :: pair :: more =>
                 reading pair
                   (fn (first, second) =>
                      list_mk_comb (function, [first, second])) more
             | _ => NONE)
        else NONE
      end
    (* Most terms have another head, and are told by it alone. *)
    fun reads head =
      if is_comb head then reads (rator head) else reads_pairs head
  in
    if is_comb tm andalso reads tm then reader (strip_comb tm) else NONE
  end

fun read_pair tm =
  if is_comb tm then
    let val (operator, operand) = dest_comb tm
    in
      if same_const operator pairSyntax.fst_tm orelse
         same_const operator pairSyntax.snd_tm orelse
         (is_comb operator andalso
          same_const (rator operator) pairSyntax.uncurry_tm)
      then SOME operand
      else NONE
    end
  else NONE

fun pair_unknown tm =
  case pair_reader tm of
      SOME {pair, ...} => pair_unknown pair
    | NONE => tm

fun reads_any_formula schematic tm =
  let
    fun reads tm =
      let val (operator, operands) = strip_comb tm
      in
        if is_var operator then schematic operator
        else
          reads_pairs operator andalso not (null operands) andalso
          reads (hd operands)
      end
  in
    #2 (strip_fun (type_of tm)) = Type.bool andalso reads tm
  end

(* A term with its enclosing binders, as the walk reaches it, read
   eta-contracted.  The matcher's query is rigid, so its free variables are
   labelled. *)
fun termView checkpoint schematic opaque (tm0, bvars) =
  let
    val tm = eta_contract checkpoint tm0
    fun written_out_pair tm =
      case read_pair tm of
          SOME pair =>
            let val unknown = pair_unknown pair
            in
              is_var unknown andalso
              not (is_bound checkpoint bvars unknown) andalso
              schematic unknown
            end
        | NONE => false
  in
    if is_var tm then
      if is_bound checkpoint bvars tm then BoundVar
      else if schematic tm then Schematic
      else if opaque then Opaque
      else Free (#1 (dest_var tm))
    else if is_abs tm then
      let val (bvar, body) = dest_abs tm
      in Abstraction (body, bvar :: bvars)
      end
    else if is_comb tm then
      if written_out_pair tm then Schematic
      else
        let val (rator, rand) = dest_comb tm
        in Application ((rator, bvars), (rand, bvars))
        end
    else
      let val {Name, Thy, ...} = dest_thy_const tm
      in Constant {Name = Name, Thy = Thy}
      end
  end

fun match tm (net : 'a net) =
  let
    val view = termView no_checkpoint (K false) false
    fun walk [] (NODE (tips, _)) suffix = join tips suffix
      | walk (_ :: _) (NODE (_, [])) suffix = suffix
      (* The sole wildcard consumes the entire pending subterm. *)
      | walk (_ :: rest) (NODE (_, [(V, child)])) suffix =
          walk rest child suffix
      | walk ((task, bvars) :: rest) node suffix =
          follow_plain walk (view (task, bvars)) rest node suffix
  in
    reported net (walk [(tm, [])] (#root net) [])
  end

fun unify_view checkpoint measured view q (net : 'a net) =
  let
    fun concat_map f items = concatMapMeasured checkpoint f items

    fun skip_one_m (NODE (_, edges)) =
      let
        val _ = checkpoint ()
        fun skip_edge (V, child) = [child]
          | skip_edge (Cnst _, child) = [child]
          | skip_edge (Fvar _, child) = [child]
          | skip_edge (Lam, child) = skip_one_m child
          | skip_edge (Cmb, child) =
              concat_map skip_one_m (skip_one_m child)
      in
        concat_map skip_edge edges
      end

    (* Skipping an application adds one pending operand after consuming
       the application itself; an abstraction leaves its body pending.
       Prepend matches from completed subterms in edge order. *)
    fun skip_unmeasured visit pending (node as NODE (_, edges)) suffix =
      if pending = 0 then visit node suffix
      else
        List.foldr
          (fn ((label, child), sofar) =>
            skip_unmeasured visit
              (case label of Cmb => pending + 1
                           | Lam => pending
                           | _ => pending - 1)
              child sofar)
          suffix edges

    fun walk [] (NODE (tips, _)) suffix = (checkpoint (); join tips suffix)
      | walk (task :: rest) (node as NODE (_, edges)) suffix =
          if measured then walk_term task rest node suffix
          else
            case edges of
                [] => suffix
              | [(V, child)] => walk rest child suffix
              | _ => walk_term task rest node suffix
    and walk_term task rest node suffix =
      let
        val _ = checkpoint ()
      in
        case view task of
            Schematic =>
              if measured then
                concat_map (fn child => walk rest child []) (skip_one_m node)
              else skip_unmeasured (walk rest) 1 node suffix
          | Opaque =>
              List.foldr
                (fn ((label, child), sofar) =>
                  (checkpoint ();
                   case label of
                       V => walk rest child sofar
                     | Fvar _ => walk rest child sofar
                     | _ => sofar))
                suffix (case node of NODE (_, edges) => edges)
          | shape =>
              if measured then
                follow_measured checkpoint walk shape rest node suffix
              else follow_plain walk shape rest node suffix
      end
  in
    reported net (walk [q] (#root net) [])
  end

(* Eta contraction adds no free variables and the walk already excludes
   opened binders before testing whether a variable is schematic. *)
fun unify_with checkpoint measured schematic opaque q net =
  unify_view checkpoint measured
    (termView checkpoint schematic opaque) (q, []) net

fun unify {q, qvars} net =
  unify_with no_checkpoint false (fn v => HOLset.member (qvars, v)) false
    q net

fun unifyMeasured checkpoint schematic q net =
  unify_with checkpoint
    (not (Portable.pointer_eq (checkpoint, no_checkpoint))) schematic true
    q net

fun unifyViewMeasured checkpoint view q net =
  unify_view checkpoint
    (not (Portable.pointer_eq (checkpoint, no_checkpoint))) view q net

fun vfilter pred {root, twins} =
  let
    fun filt (NODE (tips, edges)) =
      let
        fun filt_edges [] = []
          | filt_edges ((label, node) :: rest) =
              let val node' = filt node
              in
                if is_empty node' then filt_edges rest
                else (label, node') :: filt_edges rest
              end
      in
        NODE (List.filter pred tips, filt_edges edges)
      end
  in
    {root = filt root, twins = List.filter pred twins}
  end

fun listItems (net : 'a net) =
  let
    fun items (NODE (tips, edges)) =
      tips @ List.concat (map (items o #2) edges)
  in
    reported net (items (#root net))
  end

end
