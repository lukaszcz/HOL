structure clasetLib :> clasetLib =
struct

open Abbrev HolKernel boolLib

type rulekind = clasetRules.rulekind
type rulespec = clasetRules.rulespec
type tag = clasetRules.tag
type brl = clasetRules.brl
type info = clasetRules.info

type prepared_form =
  {theorem : thm, types : hol_type list, variables : term list,
   body : term}
type prepared_rule = prepared_form Portable.HOLSusp.susp
type classical_entry = (tag * brl) * prepared_rule option

fun prepare_form th =
  let
    val (variables, body) = strip_forall (concl th)
  in
    {theorem = th,
     types =
       HOLset.listItems
         (HOLset.addList (hyp_tyvars th, type_vars_in_term (concl th))),
     variables = variables, body = body}
  end

local
  open clasetRules
in

type reader_entry = {pat : term, patvars : term HOLset.set} *
                    (thm * classical_entry)
type net_entry = classical_entry
type netpair = net_entry clasetNet.net * net_entry clasetNet.net
(* [opened] has the introduction rules that conclude a universal, opened,
   each with the number of the universal's variables. *)
type partition =
  {rules : netpair, opened : (int * net_entry) clasetNet.net,
   readers : (bool * reader_entry) Inttab.table}

type aesop_rule =
  {name : string, spec : rulespec, thm : thm, info : info}
type aentry = {tag : tag, rule : aesop_rule}
type aesop_index =
  {target : aentry clasetNet.net, hyp : aentry clasetNet.net}

(* Cache schemas built from the generic tyinfo, never from a query's type
   instance or constructor arguments.  Indices belong to the enclosing
   claset and are reassigned when entries are merged into another claset. *)
type distinct_source =
  {name : string, case_def : thm, case_const : term,
   constructors : term vector, cases : thm vector,
   constructor_positions :
     (KernelSig.kernelid, int list) Redblackmap.dict Portable.HOLSusp.susp,
   (* The pairs derived so far.  A search is charged for those it
      derives, so each thread keeps its own. *)
   cache : unit -> (int * int, aesop_rule) Redblackmap.dict ref}
type distinct_entry = {source : distinct_source, first : int}
type distinct_table = (string * string, distinct_entry) Redblackmap.dict

val empty_distinct : distinct_table =
  Redblackmap.mkDict (Lib.pair_compare (String.compare, String.compare))

(* The components a claset derives from its declarations; [add_decl] and
   [delete_decl] maintain them together. *)
type cs_index =
  {safe0 : partition, safep : partition, unsafe : partition,
   dup : partition,
   aesop_index : aesop_index, norm_decls : decl list}

type cs_wrappers =
  (string * (bool * NTactical.wrapper)) list *
  (string * (bool * NTactical.wrapper)) list

datatype claset =
  CS of {decls : decls, wrappers : cs_wrappers, index : cs_index,
         distinct : distinct_table}

type claset_part = partition * distinct_table

val empty_partition : partition =
  {rules = (clasetNet.empty, clasetNet.empty), opened = clasetNet.empty,
   readers = Inttab.empty}
val empty_aesop_index =
  {target = clasetNet.empty, hyp = clasetNet.empty}

val empty_index : cs_index =
  {safe0 = empty_partition, safep = empty_partition,
   unsafe = empty_partition, dup = empty_partition,
   aesop_index = empty_aesop_index, norm_decls = []}

val empty_cs =
  CS {decls = empty_decls, wrappers = ([], []), index = empty_index,
      distinct = empty_distinct}

fun rule_brl kind th = (is_elim kind, th)

fun rule_pattern kind (form : canonical) =
  {pat = rule_index_of kind form, patvars = #patvars form}

fun theorem_pattern kind th = rule_pattern kind (canonical_form_of kind th)

fun indexed_brl spec is_elim index th =
  let
    val kind = if is_elim then Elim else Intro
    val form = canonical_form_of kind th
    val subgoals = subgoals_of_form is_elim form
    val tag =
      {weight = order_weight spec subgoals, subgoals = subgoals,
       index = index}
    (* A changed canonical form can use binder names chosen against the
       current signature. Only share preparation for the original theorem. *)
    val prepared =
      if Portable.pointer_eq (th, #thm form) then
        SOME (Portable.HOLSusp.delay (fn () => prepare_form th))
      else NONE
  in
    (rule_pattern kind form, ((tag, (is_elim, th)), prepared))
  end

(* Keep references to the few main Dup rules whose index can read a
   pair of unknowns. Never change which keys reach a rule in the net. *)
fun remember_reader index original
      (main as ({pat, patvars}, entry as ((tag : tag, (elim, _)), _))) tab =
  let
    fun reads (bound, tm) =
      case clasetNet.read_pair tm of
          NONE => NONE
        | SOME p =>
            if is_var p andalso HOLset.member (patvars, p) andalso
               not (tmem p bound) andalso
               (not (is_comb (rator tm)) orelse is_const (rand (rator tm)))
            then SOME p else NONE
    (* Keep a registered witness introduction too, so no search over
       unrelated existential rules or their membership twins is needed. *)
    fun witness () =
      not elim andalso #subgoals tag = 1 andalso is_exists pat andalso
      let
        val (v, body) = dest_exists pat
        (* Only P x ==> ?y. P y. A different premise can apply the
           predicate to terms larger than the original body. *)
        val (xs, rule) = strip_forall (concl original)
        fun usual () =
          let
            val (premise, result) = dest_imp_only rule
            val (y, py) = dest_exists result
            val (p, x) = dest_comb premise
          in
            length xs = 2 andalso tmem p xs andalso tmem x xs andalso
            not (aconv p y) andalso aconv (mk_comb (p, y)) py
          end handle HOL_ERR _ => false
      in
        is_comb body andalso aconv v (rand body) andalso
        HOLset.member (patvars, rator body) andalso
        not (aconv v (rator body)) andalso usual ()
      end
    fun keep ex =
      Inttab.update (index, (ex, (fst main, (original, entry)))) tab
  in
    if #subgoals tag > 1 orelse not (is_const (fst (strip_comb pat)))
    then tab
    else if witness () then keep true
    else if null (gen_find_terms reads pat) then tab else keep false
  end

fun pair_readers (CS {index = {dup = {readers, ...}, ...}, ...}) =
  let
    fun add (_, (true, (_, entry))) (_, rules) = (SOME entry, rules)
      | add (_, (false, rule)) (ex, rules) = (ex, rule :: rules)
  in
    if Inttab.size readers > 64 then (NONE, [])
    else Inttab.fold add readers (NONE, [])
  end

fun filter_indexed by_pattern kind th keep net =
  if by_pattern then clasetNet.filter_at (theorem_pattern kind th) keep net
  else clasetNet.vfilter keep net

fun delete_brl by_pattern kind index th net =
  let
    fun keep (({index = index', ...} : tag, _), _) = index' <> index
  in
    filter_indexed by_pattern kind th keep net
  end

fun delete_rl by_pattern ({kind, ...} : rulespec) index
      ((th, swapped) : rl) (inet, enet) =
  let
    val swapped_index = 2 * index
    val main_index = swapped_index + 1
    val elim = is_elim kind
    val enet =
      case swapped of
          NONE => enet
        | SOME swapped_th =>
            delete_brl by_pattern Elim swapped_index swapped_th enet
  in
    if elim then (inet, delete_brl by_pattern Elim main_index th enet)
    else (delete_brl by_pattern Intro main_index th inet, enet)
  end

(* A rule's view for a partition, with that of its opened form. *)
type view = rl * (thm * int) option

fun plain_view ({rl, opened, ...} : info) : view =
  (rl, Option.map (fn {rule, variables, ...} => (rule, variables)) opened)
fun dup_view ({dup_rl, opened, ...} : info) : view =
  (dup_rl,
   Option.map (fn {dup_rule, variables, ...} => (dup_rule, variables))
     opened)

fun insert_view dup spec index (((th, swapped), form) : view)
      ({rules = (inet, enet), opened, readers} : partition) : partition =
  let
    val elim = is_elim (#kind spec)
    val main = indexed_brl spec elim (2 * index + 1) th
    val (inet, enet) =
      if elim then (inet, clasetNet.insert main enet)
      else (clasetNet.insert main inet, enet)
    val enet =
      case swapped of
          NONE => enet
        | SOME th' =>
            clasetNet.insert (indexed_brl spec true (2 * index) th') enet
  in
    {rules = (inet, enet),
     readers = case dup of
                   NONE => readers
                 | SOME orig => remember_reader index orig main readers,
     opened =
       case form of
           NONE => opened
         | SOME (th, variables) =>
             let val (pattern, entry) = indexed_brl spec false index th
             in clasetNet.insert (pattern, (variables, entry)) opened end}
  end

fun delete_view by_pattern dup spec index ((rl, form) : view)
      ({rules, opened, readers} : partition) : partition =
  {rules = delete_rl by_pattern spec index rl rules,
   readers = if isSome dup then Inttab.delete_safe index readers else readers,
   opened =
     case form of
         NONE => opened
       | SOME (th, _) =>
           let
             fun keep (_, (({index = index', ...} : tag, _), _)) =
               index' <> index
           in filter_indexed by_pattern Intro th keep opened end}

(* Norm rules are not indexed: the normalisation phase takes the whole list
   (see [norm_rules]), so an entry here would be retrieved, ordered and
   deduplicated on every goal expansion only to be filtered out again. *)
fun insert_aesop_decl (decl : decl)
  ({target, hyp} : aesop_index) =
  let
    val {name, spec, tag, orig, info} = decl
    val kind = #kind spec
    val indexed =
      (theorem_pattern kind orig,
       {tag = tag,
        rule = {name = name, spec = spec, thm = orig, info = info}})
  in
    if kind = Intro then
      {target = clasetNet.insert indexed target, hyp = hyp}
    else
      {target = target, hyp = clasetNet.insert indexed hyp}
  end

fun delete_aesop_decl by_pattern (decl : decl)
  ({target, hyp} : aesop_index) =
  let
    val {spec, tag = {index, ...}, orig, ...} = decl
    val kind = #kind spec
    fun keep ({tag = {index = index', ...}, ...} : aentry) =
      index <> index'
  in
    if kind = Intro then
      {target = filter_indexed by_pattern kind orig keep target, hyp = hyp}
    else
      {target = target, hyp = filter_indexed by_pattern kind orig keep hyp}
  end

(* Norm rules never enter the four classical netpairs, so the claset keeps
   them as an ordered list instead -- the aesop normalisation phase wants
   all of them, not the ones matching one goal.  Held in [dest_decls] order
   so that [norm_rules] agrees with filtering [rules_of], which is the
   tiebreak the penalty sort relies on. *)
val insert_norm_decl = insert_in_decl_order

fun delete_norm_decl (decl : decl) decls =
  let
    val index = #index (#tag decl)
  in
    List.filter (fn (other : decl) => #index (#tag other) <> index) decls
  end

(* Use the subgoal count recorded at declaration time for safe rule
   routing.  A rule that restates its goal enters no classical net: no
   proof needs it, and a search could apply it for ever. *)
fun update_decl update_view update_aesop update_norm (decl : decl)
  ({safe0, safep, unsafe, dup, aesop_index, norm_decls} : cs_index) =
  let
    val {spec, tag = {subgoals, index, ...}, info, ...} = decl
    val kind = #kind spec
  in
    if kind = Norm then
      {safe0 = safe0, safep = safep, unsafe = unsafe, dup = dup,
       aesop_index = aesop_index, norm_decls = update_norm decl norm_decls}
    else
      let
        val aesop_index = update_aesop decl aesop_index
      in
        if kind = Forward orelse restates_goal spec info then
          {safe0 = safe0, safep = safep, unsafe = unsafe, dup = dup,
           aesop_index = aesop_index, norm_decls = norm_decls}
        else if not (#safe spec) then
          {safe0 = safe0, safep = safep,
           unsafe = update_view NONE spec index (plain_view info) unsafe,
           dup = update_view (SOME (#orig decl)) spec index
                   (dup_view info) dup,
           aesop_index = aesop_index, norm_decls = norm_decls}
        else if subgoals = 0 then
          {safe0 = update_view NONE spec index (plain_view info) safe0,
           safep = safep, unsafe = unsafe, dup = dup,
           aesop_index = aesop_index, norm_decls = norm_decls}
        else
          {safe0 = safe0,
           safep = update_view NONE spec index (plain_view info) safep,
           unsafe = unsafe, dup = dup, aesop_index = aesop_index,
           norm_decls = norm_decls}
      end
  end

val add_decl = update_decl insert_view insert_aesop_decl insert_norm_decl
fun delete_decl by_pattern =
  update_decl (delete_view by_pattern) (delete_aesop_decl by_pattern)
    delete_norm_decl

fun make_rule_decl_with_info spec info (name, th) =
  let
    val subgoals = subgoals_of (rule_brl (#kind spec) (#1 (#rl info)))
  in
    make_decl {name = name, spec = spec, subgoals = subgoals,
               info = info, orig = th}
  end

fun add_decl_by extend decl
      (cs as CS {decls, wrappers, index, distinct}) =
  case extend decl decls of
      (NONE, _) => cs
    | (SOME new_decl, decls') =>
        CS {decls = decls', wrappers = wrappers, distinct = distinct,
            index = add_decl new_decl index}

(* The declaration is made when the rule is given, before any claset, so
   an ill-formed rule is refused by the call that names it even when the
   global claset defers the update to its first demand. *)
fun add_rule_by extend spec named_th =
  add_decl_by extend (make_rule_decl spec named_th)

val add_rule = add_rule_by extend_decl

val add_derived_rule = add_rule_by extend_derived_decl

val sintro_spec = {kind = Intro, safe = true, prio = NONE}
val intro_spec = {kind = Intro, safe = false, prio = NONE}
val selim_spec = {kind = Elim, safe = true, prio = NONE}
val elim_spec = {kind = Elim, safe = false, prio = NONE}
val sdest_spec = {kind = Dest, safe = true, prio = NONE}
val dest_spec = {kind = Dest, safe = false, prio = NONE}
val forward_spec = {kind = Forward, safe = false, prio = NONE}
val sforward_spec = {kind = Forward, safe = true, prio = NONE}
val norm_spec = {kind = Norm, safe = false, prio = NONE}

val tyinfo_prefix = "__claset_tyinfo_"

fun tyinfo_stem tyi =
  let val (thy, tyop) = TypeBasePure.ty_name_of tyi
  in tyinfo_prefix ^ thy ^ "_" ^ tyop end

fun add_distinct_source key case_def (make_source : unit -> distinct_source)
      (cs as CS {decls, wrappers, index, distinct}) =
  let
    fun unchanged {source, ...} =
      aconv (concl (#case_def source)) (concl case_def)
  in
    if Option.getOpt (Option.map unchanged
      (Redblackmap.peek (distinct, key)), false) then cs
    else
      let
        val source = make_source ()
        val n = Vector.length (#constructors source)
        val (first, decls') = reserve_decl_indices (n * n) decls
      in
        CS {decls = decls', wrappers = wrappers, index = index,
            distinct = Redblackmap.insert
              (distinct, key, {source = source, first = first})}
      end
  end

fun index_constructors constructors =
  let
    fun add (position, constructor, index) =
      if is_const constructor then
        Redblackmap.insertWith (fn (later, earlier) => earlier @ later)
          (index, #Name (dest_thy_constid constructor), [position])
      else index
  in
    Vector.foldri add (Redblackmap.mkDict KernelSig.id_compare) constructors
  end

fun reconcile_distinct tyi (cs as CS {decls, wrappers, index, distinct}) =
  let val key = TypeBasePure.ty_name_of tyi
  in
    case Lib.total TypeBasePure.constructors_of tyi of
        SOME (constructors as _ :: _ :: _) =>
          let
            val case_def = TypeBasePure.case_def_of tyi
            fun make_source () =
              let val constructors = Vector.fromList constructors
              in
                {name = tyinfo_stem tyi ^ "_distinct",
                 case_def = case_def,
                 case_const = TypeBasePure.case_const_of tyi,
                 constructors = constructors,
                 constructor_positions = Portable.HOLSusp.delay
                   (fn () => index_constructors constructors),
                 cases = Vector.fromList (CONJUNCTS case_def),
                 cache = memoUtil.per_thread_held (fn () =>
                   ref (Redblackmap.mkDict
                     (Lib.pair_compare (Int.compare, Int.compare))))}
              end
          in
            add_distinct_source key case_def make_source cs
          end
      | _ =>
          if Redblackmap.inDomain (distinct, key) then
            CS {decls = decls, wrappers = wrappers, index = index,
                distinct = #1 (Redblackmap.remove (distinct, key))}
          else cs
  end

(* elts: the TypeBase entries caught up against. *)
fun catch_up_distinct elts cs =
  List.foldl (fn (tyi, acc) => reconcile_distinct tyi acc) cs elts

(* A Boolean case discriminator proves a clash from the two case clauses.
   Unlike distinct_of, case_def_of is linear and exists for wide enums.
   [derive] runs once before each pair not yet in the cache. *)
fun distinct_pair shared {checkpoint, derive}
      ({source = {name, constructors, cases, case_const, cache, ...},
        first} : distinct_entry) (i, j) =
  let
    val _ = checkpoint ()
    val n = Vector.length constructors
    val derived = cache ()
    val rule =
      case (if shared then Redblackmap.peek (!derived, (i, j)) else NONE) of
          SOME rule => rule
        | NONE =>
            let
              val _ = derive ()
              fun arguments c =
                map genvar (#1 (boolSyntax.strip_fun (type_of c)))
              fun applied k =
                let val c = Vector.sub (constructors, k)
                in list_mk_comb (c, arguments c) end
              val left = applied i
              val right = applied j
              val equality = boolSyntax.mk_eq (left, right)
              val result_type =
                #2 (boolSyntax.strip_fun (type_of case_const))
              val case_bool = Term.inst [result_type |-> bool] case_const
              val branches = Vector.foldri
                (fn (k, c, rest) =>
                   (checkpoint ();
                    list_mk_abs
                      (arguments c, if k = i then boolSyntax.T
                                    else boolSyntax.F) :: rest))
                [] constructors
              val x = genvar (type_of left)
              val discriminator =
                mk_abs (x, list_mk_comb (case_bool, x :: branches))
              val equal = Conv.CONV_RULE (Conv.BINOP_CONV BETA_CONV)
                (AP_TERM discriminator (ASSUME equality))
              val (l, r) = boolSyntax.dest_eq (concl equal)
              fun reduce k tm =
                Conv.RIGHT_CONV_RULE (Conv.DEPTH_CONV BETA_CONV)
                  (Conv.REWR_CONV (Vector.sub (cases, k)) tm)
              val reduced = TRANS (SYM (reduce i l))
                (TRANS equal (reduce j r))
              val false_th = EQ_MP reduced boolTheory.TRUTH
              val result = genvar bool
              val theorem = GEN_ALL (DISCH equality
                (MP (SPEC result boolTheory.FALSITY) false_th))
              val pair_name = name ^ "_" ^ Int.toString i ^ "_" ^
                Int.toString j
              val decl = make_rule_decl selim_spec (pair_name, theorem)
              val rule =
                {name = pair_name, spec = selim_spec,
                 thm = #orig decl, info = #info decl}
            in
              if shared then
                derived := Redblackmap.insert (!derived, (i, j), rule)
              else ();
              rule
            end
  in
    ({tag = {weight = 0, subgoals = 0, index = first - i * n - j},
      rule = rule} : aentry)
  end

(* A query at a type variable enumerates every datatype only when that
   variable is schematic ([flexible_type]); a rigid one matches none. *)
fun distinct_candidates_using shared (meter as {checkpoint, ...}) distinct
      {q, qvars, flexible_type} =
  case Lib.total boolSyntax.dest_eq q of
      NONE => []
    | SOME (left, right) =>
      if aconv left right then []
      else
        let
          val ty = type_of left
          val entries =
            if Type.is_vartype ty then
              if flexible_type ty then Redblackmap.listItems distinct
              else []
            else
              let val {Thy, Tyop, ...} = Type.dest_thy_type ty
                  val key = (Thy, Tyop)
              in
                case Redblackmap.peek (distinct, key) of
                    NONE => []
                  | SOME entry => [(key, entry)]
              end
          fun collect [] = []
            | collect entries =
              let
                val left_head = fst (strip_comb left)
                val right_head = fst (strip_comb right)
                val measured =
                  not (Portable.pointer_eq (checkpoint, listUtil.no_checkpoint))
                val metas =
                  if is_var left_head orelse is_var right_head then qvars ()
                  else Term.empty_tmset
                fun candidates (_, entry as {source, ...} : distinct_entry) =
                  let
                    val constructors = #constructors source
                    val n = Vector.length constructors
                    fun positions head =
                      if is_var head andalso HOLset.member (metas, head) then
                        List.tabulate (n, Lib.I)
                      else if is_const head then
                        if measured then
                          Vector.foldri
                            (fn (k, c, rest) =>
                               (checkpoint ();
                                if same_const c head then k :: rest else rest))
                            [] constructors
                        else
                          Option.getOpt
                            (Redblackmap.peek
                              (Portable.HOLSusp.force
                                 (#constructor_positions source),
                               #Name (dest_thy_constid head)), [])
                      else []
                    val ls = positions left_head
                    val rs = positions right_head
                    fun pairs i =
                      List.mapPartial
                        (fn j => (checkpoint ();
                          if i = j then NONE
                          else SOME
                            (distinct_pair shared meter entry (i, j)))) rs
                  in
                    List.concat (map pairs ls)
                  end
              in
                List.concat (map candidates entries)
              end
        in
          collect entries
        end

val distinct_candidates_lazy = distinct_candidates_using true

fun distinct_candidates meter distinct {q, qvars, flexible_type} =
  distinct_candidates_lazy meter distinct
    {q = q, qvars = K qvars, flexible_type = flexible_type}

fun distinct_brl ({tag = {weight, subgoals, index}, rule, ...} : aentry) =
  ({weight = weight, subgoals = subgoals, index = 2 * index + 1},
   (true, #1 (#rl (#info rule))))

fun add_rules spec rules =
  let val additions = map (add_rule spec) rules
  in fn cs => List.foldl (fn (add, acc) => add acc) cs additions end

val add_selims = add_rules selim_spec

fun remove_rule name (CS {decls, wrappers, index, distinct}) =
  let
    val (old_decls, decls') = remove_decl name decls
    (* A small index is cheap to scan without reconstructing the rule's key.
       Use the key as the declaration table grows to limit traversal. *)
    fun delete (decl, index) = delete_decl (decl_count decls > 64) decl index
  in
    CS {decls = decls', wrappers = wrappers,
        distinct =
          if String.isPrefix tyinfo_prefix name then
            Redblackmap.filter (fn {source, ...} => #name source <> name)
              distinct
          else distinct,
        index = List.foldl delete index old_decls}
  end

(* Each restated rule is replaced where it stands: its declaration keeps
   its index, and the nets drop the old entry and take the new one. *)
fun restate_rules restate (stated as CS {decls = stated_decls, ...}) =
  let
    fun restate_in (old, cs as CS {decls, wrappers, index, distinct}) =
      case Option.mapPartial
             (fn theorem =>
                Lib.total (make_rule_decl (#spec old)) (#name old, theorem))
             (restate (#orig old))
      of
          NONE => cs
        | SOME new =>
            let val (stored, decls') = restate_decl old new decls
            in
              CS {decls = decls', wrappers = wrappers, distinct = distinct,
                  index =
                    add_decl stored
                      (delete_decl (decl_count decls > 64) old index)}
            end
  in
    List.foldl restate_in stated (dest_decls stated_decls)
  end

fun merge_alists left [] = left
  | merge_alists [] right = right
  | merge_alists left right =
      left @ List.filter
        (fn (name, _) =>
          not (List.exists (fn (name', _) => name = name') left))
        right

(* The left claset's derived components are the accumulator: only the
   declarations the merge newly admits are indexed again. *)
fun merge_cs
  (CS {decls, wrappers = (safe_wrappers, unsafe_wrappers), index, distinct},
   CS {decls = decls2, wrappers = (safe_wrappers2, unsafe_wrappers2),
       distinct = distinct2, ...}) =
  let
    val (new_decls, decls') = merge_decls (decls, decls2)
    val index' =
      List.foldl (fn (decl, index) => add_decl decl index) index new_decls
  in
    Redblackmap.foldl
      (fn (key, {source, ...}, cs) =>
        add_distinct_source key (#case_def source) (fn () => source) cs)
      (CS {decls = decls', distinct = distinct,
           wrappers =
             (merge_alists safe_wrappers safe_wrappers2,
              merge_alists unsafe_wrappers unsafe_wrappers2),
           index = index'}) distinct2
  end

(* [merge_cs] for a right claset of plain rules, with no wrappers and no
   distinctness table, numbered [gap] below the left's next free index
   ([clasetRules.merge_decls_below]). *)
fun merge_cs_below gap
  (CS {decls, wrappers, index, distinct}, CS {decls = decls2, ...}) =
  let
    val (new_decls, decls') = merge_decls_below gap (decls, decls2)
  in
    CS {decls = decls', wrappers = wrappers, distinct = distinct,
        index =
          List.foldl (fn (decl, index) => add_decl decl index) index
            new_decls}
  end

(* No rule of the left claset has the name or the statement of a rule of
   the right one. *)
fun merges_freely (CS {decls, ...}, CS {decls = decls2, ...}) =
  List.all
    (fn decl =>
       not (decl_name_member decls (#name decl)) andalso
       List.null (get_decls decls (#orig decl)))
    (dest_decls decls2)

(* Replace an existing entry in place; put a new entry at the front. *)
fun update_alist (entry as (key, _)) entries =
  let
    fun replace [] = NONE
      | replace ((old as (old_key, _)) :: rest) =
          if key = old_key then SOME (entry :: rest)
          else Option.map (fn rest' => old :: rest') (replace rest)
  in
    case replace entries of
        SOME entries' => entries'
      | NONE => entry :: entries
  end

fun map_wrappers f (CS {decls, wrappers, index, distinct}) =
  CS {decls = decls, wrappers = f wrappers, index = index,
      distinct = distinct}

fun map_safe_wrappers f =
  map_wrappers (fn (safe_wrappers, unsafe_wrappers) =>
                  (f safe_wrappers, unsafe_wrappers))

fun map_unsafe_wrappers f =
  map_wrappers (fn (safe_wrappers, unsafe_wrappers) =>
                  (safe_wrappers, f unsafe_wrappers))

fun add_safe_wrapper (name, f) =
  map_safe_wrappers (update_alist (name, (false, f)))
fun add_unsafe_wrapper (name, f) =
  map_unsafe_wrappers (update_alist (name, (false, f)))
fun add_safe_fallback (name, fallback) = map_safe_wrappers
  (update_alist (name, (true, fn step => NTactical.NORELSE (step, fallback))))
fun add_unsafe_alternatives (name, first, last) = map_unsafe_wrappers
  (update_alist (name, (true, fn step => NTactical.NAPPEND
      (first, NTactical.NORELSE (step, last)))))
fun has_opaque_wrappers (CS {wrappers = (s, u), ...}) =
  List.exists (not o #1 o #2) s orelse List.exists (not o #1 o #2) u

fun apply_wrappers wrappers tac =
  List.foldl (fn ((_, (_,wrapper)), acc) => wrapper acc) tac wrappers

fun app_safe_wrappers (CS {wrappers = (safe_wrappers, _), ...}) =
  apply_wrappers safe_wrappers

fun app_unsafe_wrappers (CS {wrappers = (_, unsafe_wrappers), ...}) =
  apply_wrappers unsafe_wrappers

fun has_wrappers (CS {wrappers = (safe_wrappers, unsafe_wrappers), ...}) =
  not (List.null safe_wrappers andalso List.null unsafe_wrappers)

fun rule_of_decl ({spec, name, orig, info, ...} : decl) : aesop_rule =
  {spec = spec, name = name, thm = orig, info = info}

fun rules_for_derived_concl (CS {decls, ...}) conclusion =
  map rule_of_decl (decls_for_derived_concl decls conclusion)

fun stated_rule cs theorem =
  let
    fun plain ({info = {rl, ...}, ...} : aesop_rule) =
      Portable.pointer_eq (#1 rl, theorem)
    fun swapped ({info = {rl, ...}, ...} : aesop_rule) =
      case #2 rl of
          SOME form => Portable.pointer_eq (form, theorem)
        | NONE => false
    val rules = rules_for_derived_concl cs (concl theorem)
    fun stated ({spec, thm, ...} : aesop_rule) =
      clasetRules.stated_rule spec thm
  in
    case List.find (fn rule => plain rule orelse swapped rule) rules of
        SOME (rule as {info = {postponed = _ :: _, ...}, ...}) =>
          if plain rule then stated rule
          else Option.getOpt (clasetRules.SWAP_INTRO_RULE (stated rule),
                              theorem)
      | _ => theorem
  end

fun rule_count (CS {decls, ...}) = decl_count decls

(* The name/theorem view of a retrieved declaration: what a caller that has
   no use for the canonicalisation sees, in the [rules_of] shape. *)
fun rules_of (CS {decls, ...}) =
  map (fn {spec, name, orig, ...} => (spec, (name, orig))) (dest_decls decls)

fun norm_rules (CS {index = {norm_decls, ...}, ...}) =
  map rule_of_decl norm_decls

fun pp_claset0
  (CS {decls, wrappers = (safe_wrappers, unsafe_wrappers), ...}) =
  let
    open Portable smpp

    fun has_kind kind (decl : decl) = #kind (#spec decl) = kind
    fun has_spec safe kind (decl : decl) =
      #safe (#spec decl) = safe andalso has_kind kind decl

    val ordered = dest_decls decls
    fun decls_of safe kind = List.filter (has_spec safe kind) ordered

    fun pp_decl ({name, orig, ...} : decl) =
      block CONSISTENT 0
        (add_string ("[" ^ name ^ "]") >> add_break (1, 2) >>
         lift Parse.pp_thm orig)

    fun pp_section (title, entries) =
      block CONSISTENT 0
        (add_string (title ^ ":") >> add_newline >>
         block CONSISTENT 2 (pr_list pp_decl add_newline entries))

    fun pp_wrappers (title, wrappers) =
      add_string (title ^ ":") >>
      add_break (1, 2) >>
      pr_list (fn (name, _) => add_string name) (add_break (1, 0)) wrappers

    val rule_sections =
      List.filter (fn (_, entries) => not (List.null entries))
        [("Safe introduction rules", decls_of true Intro),
         ("Safe elimination rules", decls_of true Elim),
         ("Safe destruction rules", decls_of true Dest),
         ("Safe forward rules", decls_of true Forward),
         ("Unsafe introduction rules", decls_of false Intro),
         ("Unsafe elimination rules", decls_of false Elim),
         ("Unsafe destruction rules", decls_of false Dest),
         ("Unsafe forward rules", decls_of false Forward),
         (* A normalisation rule is neither safe nor unsafe. *)
         ("Normalisation rules", List.filter (has_kind Norm) ordered)]
    val wrapper_sections =
      [("Safe wrappers", safe_wrappers),
       ("Unsafe wrappers", unsafe_wrappers)]
  in
    pr_list pp_section (add_newline >> add_newline) rule_sections >>
    (if List.null rule_sections then smpp.nothing else add_newline) >>
    pr_list pp_wrappers add_newline wrapper_sections
  end

val pp_claset = Parse.mlower o pp_claset0

fun safe0_part (CS {index = {safe0, ...}, distinct, ...}) =
  (safe0, distinct)
fun safep_part (CS {index = {safep, ...}, ...}) = (safep, empty_distinct)
fun unsafe_part (CS {index = {unsafe, ...}, ...}) = (unsafe, empty_distinct)
fun dup_part (CS {index = {dup, ...}, ...}) = (dup, empty_distinct)

fun has_distinct_rules ((_, distinct) : claset_part) =
  not (Redblackmap.isEmpty distinct)


(* A tableau query is read through its own view ([clasetNet.view]): it
   offers each unknown as schematic and each rigid atom -- a Skolem term,
   which is also what a goal's free variable becomes -- as opaque, as
   Isabelle's blast keys a Skolem as a constant and a Free as a Free.  Such
   an atom retrieves only the rules whose pattern has a variable there. *)
fun unify_intro_candidates_measured checkpoint
      (({rules = (inet, _), ...}, _) : claset_part) view q =
  candidate_order_measured checkpoint
    (map #1 (clasetNet.unifyViewMeasured checkpoint view q inet))

(* Only lazy pair generation distinguishes the query's genuine metas from
   its other unknowns. *)
fun unify_elim_using shared (meter as {checkpoint, ...})
      (({rules = (_, enet), ...}, distinct) : claset_part) view q
      pair_query =
  let
    val static =
      map #1 (clasetNet.unifyViewMeasured checkpoint view q enet)
    (* Declaration and constructor-pair indices are disjoint, so one sort
       suffices. Keep the first sort when comparisons are measured. *)
    val static =
      if Portable.pointer_eq (checkpoint, listUtil.no_checkpoint) then static
      else candidate_order_measured checkpoint static
    val pairs =
      case pair_query of
          NONE => []
        | SOME {q, qvars, flexible_type} =>
            map distinct_brl
              (distinct_candidates_using shared meter distinct
                 {q = q, qvars = K qvars, flexible_type = flexible_type})
  in
    candidate_order_measured checkpoint (static @ pairs)
  end

fun unify_elim_candidates_with meter = unify_elim_using true meter
fun unify_elim_candidates_fresh meter = unify_elim_using false meter

fun prepared_classical_candidates
      {unify, derive, query_metas, schematic, flexible_type}
      (part as ({rules = (inet, enet), ...}, distinct) : claset_part)
      {conclusion, assumptions} =
  let
    val checkpoint = listUtil.no_checkpoint
    (* Only a metavariable can be assigned, so another free variable
       retrieves only the rules with a variable at its position. *)
    val lookup =
      if unify then
        fn net => fn q => clasetNet.unifyMeasured checkpoint schematic q net
      else fn net => fn q => clasetNet.match q net
    val has_distinct = has_distinct_rules part
    val meter = {checkpoint = checkpoint,
                 derive = if unify then derive else checkpoint}
    val metas = if unify then query_metas else K Term.empty_tmset
    val flexible_type = if unify then flexible_type else K true
    fun lookup_elim q =
      let val static = lookup enet q
      in
        if not has_distinct then static
        else
          static @ map (fn candidate => (distinct_brl candidate, NONE))
            (distinct_candidates_lazy meter distinct
              {q = q, qvars = fn () => metas q, flexible_type = flexible_type})
      end
    val intros = List.concat (map (lookup inet) conclusion)
    val elims = List.concat (map (List.concat o map lookup_elim) assumptions)
  in
    (* Each tag identifies one indexed rule, even if several spellings
       retrieve it. A single sort gives the same rule order. *)
    Listsort.sort
      (fn (((left, _), _), ((right, _), _)) => compare_tag (left, right))
      (intros @ elims)
  end

(* The rules with no subgoals that a formula reaches when each unknown
   applied to arguments in it, [?P ?x], is read as the application it is:
   a position that meets any stored subterm, as Isabelle's net keys an
   applied unknown.  The query views of [clasetNet.termView] read it as an
   application of the unknown instead, which meets only an application of
   a pattern variable.  [schematic] says which free variables are unknowns;
   the formulas are given as [prepared_classical_candidates] takes them. *)
fun closing_classical_candidates schematic
      (({rules = (inet, enet), ...}, _) : claset_part)
      {conclusion, assumptions} =
  let
    val checkpoint = listUtil.no_checkpoint
    val term_view = clasetNet.termView checkpoint schematic true
    fun view (task as (tm, bvars)) =
      let val (head, args) = strip_comb tm
      in
        if not (null args) andalso is_var head andalso
           not (List.exists (aconv head) bvars) andalso schematic head
        then clasetNet.Schematic
        else term_view task
      end
    fun lookup net q = clasetNet.unifyViewMeasured checkpoint view (q, []) net
    fun closing ((tag : tag, _), _) = #subgoals tag = 0
    val intros = List.concat (map (lookup inet) conclusion)
    val elims = List.concat (map (List.concat o map (lookup enet)) assumptions)
  in
    Listsort.sort
      (fn (((left, _), _), ((right, _), _)) => compare_tag (left, right))
      (List.filter closing (intros @ elims))
  end

fun opened_candidates schematic (({opened, ...}, _) : claset_part)
      conclusion =
  let
    fun lookup q =
      clasetNet.unifyMeasured listUtil.no_checkpoint schematic q opened
    fun tag (_, ((tag : tag, _), _)) = tag
    fun same (left, right) = #index (tag left) = #index (tag right)
  in
    Listsort.sort (fn (left, right) => compare_tag (tag left, tag right))
      (Lib.op_mk_set (Lib.curry same)
         (List.concat (map lookup conclusion)))
  end

fun unsafe_percent ({prio, ...} : rulespec) =
  Option.getOpt (prio, 50)

(* The engine consumes phases in this order.  Within a phase, safe rules
   retain claset tag order, and unsafe rules use decreasing success
   percentage before the same tag order. *)
fun aesop_class ({safe = true, ...} : rulespec) = 0
  | aesop_class _ = 1

fun compare_aentry
  ({tag = tag1, rule = {spec = spec1, ...}} : aentry,
   {tag = tag2, rule = {spec = spec2, ...}} : aentry) =
  case Int.compare (aesop_class spec1, aesop_class spec2) of
      EQUAL =>
        if #safe spec1 andalso #safe spec2 then
          compare_tag (tag1, tag2)
        else
          (case Int.compare
                  (unsafe_percent spec2, unsafe_percent spec1) of
               EQUAL => compare_tag (tag1, tag2)
             | order => order)
    | order => order

fun aesop_rules select (CS {index = {aesop_index, ...}, ...}) query =
  map #rule
    (Listsort.sort compare_aentry
      (clasetNet.unify query (select aesop_index)))

val aesop_target_rules = aesop_rules #target
fun aesop_hyp_rules_measured checkpoint
      (CS {distinct, index = {aesop_index, ...}, ...})
      (query as {q, qvars, ...}) =
    map #rule (Listsort.sort compare_aentry
      (clasetNet.unify {q = q, qvars = qvars} (#hyp aesop_index) @
       distinct_candidates
         {checkpoint = checkpoint, derive = listUtil.no_checkpoint}
         distinct query))

type tyinfo_contribution =
  string * (TypeBasePure.tyinfo -> (rulespec * (string * thm)) list)

type tyinfo_rule =
  {provider : string, tyname : string * string,
   spec : rulespec, named_th : string * thm}

type owned_tyinfo_rule =
  {provider : string, tyname : string * string, decl : decl}

(* An unforced state defers updates until the first demand. *)
datatype pending =
    Modify of (claset -> claset)
  | CatchUpTypeBase of tyinfo_contribution list
  | UpdateTypeInfo of
      {contributions : tyinfo_contribution list,
       tyi : TypeBasePure.tyinfo}
datatype readiness = Ready | Pending of pending list
type cstate = claset * owned_tyinfo_rule list * readiness

val state0 : cstate = (empty_cs, [], Pending [])

fun decl_is_live (CS {decls, ...}) (wanted : decl) =
  case find_decl decls (#name wanted) of
      SOME current => #index (#tag current) = #index (#tag wanted)
    | NONE => false

fun live_owned cs owned =
  List.filter (fn {decl, ...} => decl_is_live cs decl) owned

fun persistent_name name = KernelSig.name_toString name

(* The theorem a user-written rule name denotes.  A name containing "$"
   is a "Thy$Name" key, split at its first "$" because theory names
   cannot contain "$"; a bare or "Thy.Name" source name is read by
   ThmSetData.toKName, which raises on any other spelling. *)
fun rule_kname s =
  let val (thy, rest) = Substring.position "$" (Substring.full s)
  in
    if Substring.isEmpty rest then ThmSetData.toKName s
    else
      {Thy = Substring.string thy,
       Name = Substring.string (Substring.triml 1 rest)}
  end

(* Every theorem-set table spells its keys the same way, so normalise a
   user-written name to that spelling, the "Thy$Name" key.  A name that
   can spell no key comes back unchanged, leaving each table to decide
   whether a name denoting nothing is a silent no-op (remove_named_rule,
   which tries the source spelling too) or an error worth telling the
   user about (thmTable.remove). *)
fun normalise_rule_name s =
    persistent_name (rule_kname s) handle HOL_ERR _ => s

(* Remove a user-named rule under both its key and its source spelling:
   claset-local names (markers, TypeBase handles, with_claset rules) are
   stored as written.  A [Del] repeated on one claset, as a tactic with
   a [del:] argument applied to many goals makes it, gets back the
   claset the first one made, so that what is computed per claset, the
   tableau's claset among it, is computed once.  The key spelling is
   part of the memo's key: a bare name is read in the current theory. *)
local
  val remove_spellings =
    memoUtil.per_thread_function (fn () =>
      memoUtil.bounded_memo 8
        (fn (cs, name, key) => fn (cs', name', key') =>
           Portable.pointer_eq (cs, cs') andalso name = name' andalso
           key = key')
        (fn (cs, name, key) => remove_rule name (remove_rule key cs)))
in
fun remove_named_rule name cs =
  remove_spellings (cs, name, normalise_rule_name name)
end

(* Reconstruction replays deltas recorded by ancestor theories.  A rule that
   is ill-formed for its declared kind makes add_rule/make_rule_decl raise, so
   guard it: warn and drop, as take_looked_up does for a stale theorem,
   rather than letting one bad delta abort every descendant theory's load. *)
fun drop_illformed fname name cs =
  (HOL_WARNING "clasetLib" fname
     ("Dropping ill-formed persistent rule " ^ name); cs)

fun apply_add_delta fname addition cs =
  case take_looked_up addition of
      NONE => cs
    | SOME (name', spec', th) =>
        let val pname = persistent_name name' in
          add_rule spec' (pname, th) cs
          handle HOL_ERR _ => drop_illformed fname pname cs
        end

fun apply_cdelta (ADD addition) cs =
      apply_add_delta "apply_cdelta" addition cs
  | apply_cdelta (RM name) cs = remove_rule name cs

(* Values reconstructed for an ancestry always contain their complete set of
   persistent declarations, so they need no delayed replay. *)
fun apply_delta delta (cs, owned, _) =
  let val cs' = apply_cdelta delta cs
  in (cs', live_owned cs' owned, Ready) end

(* Updates only the declaration table: for a delta batch containing a
   removal, [batch_apply] rebuilds the nets once after the whole batch. *)
fun update_decls (ADD addition) decls =
      (case take_looked_up addition of
           NONE => decls
         | SOME (name', spec', th) =>
             let val pname = persistent_name name' in
               #2 (extend_decl (make_rule_decl spec' (pname, th)) decls)
               handle HOL_ERR _ => drop_illformed "update_decls" pname decls
             end)
  | update_decls (RM name) decls = #2 (remove_decl name decls)

fun rebuild_claset decls wrappers distinct =
  CS {decls = decls, wrappers = wrappers, distinct = distinct,
      index =
        List.foldl (fn (decl, index) => add_decl decl index)
          empty_index (dest_decls decls)}

fun is_removal (RM _) = true
  | is_removal (ADD _) = false

fun apply_add_batch (ADD addition, cs) =
      apply_add_delta "update_decls" addition cs
  | apply_add_batch (RM _, _) =
      raise Fail "batch_apply: unexpected removal in ADD-only batch"

fun batch_apply deltas (cs as CS {decls, wrappers, distinct, ...}) =
  if List.exists is_removal deltas then
    let
      fun update (delta, (decls, removed)) =
        (update_decls delta decls,
         case delta of
             RM name => HOLset.add (removed, name)
           | ADD _ => removed)
      val (decls', removed) =
        List.foldl update (decls, HOLset.empty String.compare) deltas
      val distinct' = Redblackmap.filter
        (fn {source, ...} => not (HOLset.member (removed, #name source)))
        distinct
    in
      rebuild_claset decls' wrappers distinct'
    end
  else
    List.foldl apply_add_batch cs deltas

(* TypeBase facts are derived data: they are never ancestry deltas.  A
   contribution may decline a tyinfo by raising (as TypeBasePure's datatype
   accessors do for non-datatypes); [rules_for_tyinfo] treats that as no
   rules. *)
val tyinfo_contributions = ref ([] : tyinfo_contribution list)

fun same_spec
  ({kind = kind1, safe = safe1, prio = prio1} : rulespec,
   {kind = kind2, safe = safe2, prio = prio2} : rulespec) =
  kind1 = kind2 andalso safe1 = safe2 andalso prio1 = prio2

fun same_tyinfo_rule
  ({provider, tyname, decl} : owned_tyinfo_rule,
   {provider = provider', tyname = tyname', spec,
    named_th = (name, th)} : tyinfo_rule) =
  provider = provider' andalso tyname = tyname' andalso
  #name decl = name andalso same_spec (#spec decl, spec) andalso
  aconv (concl (#orig decl)) (concl (declared_rule_of spec th))

fun remove_owned ({decl, ...} : owned_tyinfo_rule) cs =
  if decl_is_live cs decl then remove_rule (#name decl) cs else cs

fun extract_matching _ [] = NONE
  | extract_matching owned (candidate :: rest) =
      if same_tyinfo_rule (owned, candidate) then SOME (candidate, rest)
      else
        Option.map
          (fn (found, rest') => (found, candidate :: rest'))
          (extract_matching owned rest)

fun reconcile_owned scope desired (cs, owned) =
  let
    fun reconcile [] remaining current rev_kept =
          ((current, List.rev rev_kept), remaining)
      | reconcile (entry :: rest) remaining current rev_kept =
          if not (scope entry) then
            reconcile rest remaining current (entry :: rev_kept)
          else
            (case extract_matching entry remaining of
                 SOME (_, remaining') =>
                   reconcile rest remaining' current (entry :: rev_kept)
               | NONE =>
                   reconcile rest remaining (remove_owned entry current)
                     rev_kept)
  in
    reconcile owned desired cs []
  end

fun add_tyinfo_rule
  ({provider, tyname, spec, named_th = (name, th)} : tyinfo_rule)
  (cs as CS {decls, wrappers, index, distinct}, owned) =
  let
    fun same_class (decl : decl) =
      #kind (#spec decl) = #kind spec andalso
      #safe (#spec decl) = #safe spec
  in
    if List.exists same_class (get_decls decls th) then (cs, owned)
    else
      let val candidate = make_rule_decl spec (name, th)
      in
        case extend_decl candidate decls of
            (NONE, _) => (cs, owned)
          | (SOME installed, decls') =>
              (CS {decls = decls', wrappers = wrappers, distinct = distinct,
                   index = add_decl installed index},
               {provider = provider, tyname = tyname,
                decl = installed} :: owned)
      end
  end

fun rules_for_tyinfo contributions (tyi : TypeBasePure.tyinfo) =
  let
    val tyname = TypeBasePure.ty_name_of tyi
    fun add_contribution
      ((provider, contribution) : tyinfo_contribution, rev_rules) =
      case Lib.total contribution tyi of
          NONE => rev_rules
        | SOME rules =>
            List.revAppend
              (map
                 (fn (spec, named_th) =>
                   {provider = provider, tyname = tyname,
                    spec = spec, named_th = named_th} : tyinfo_rule)
                 rules,
               rev_rules)
  in
    List.rev (List.foldl add_contribution [] contributions)
  end

fun apply_tyinfo_rules rules cs =
  List.foldl
    (fn (rule, acc) => add_tyinfo_rule rule acc)
    cs rules

fun collect_typebase_rules elts contributions =
  let
    fun collect (tyi, rev_rules) =
      List.revAppend (rules_for_tyinfo contributions tyi, rev_rules)
  in
    List.rev (List.foldl collect [] elts)
  end

fun reconcile_typebase elts contributions state =
  let
    val (state', remaining) =
      reconcile_owned (fn _ => true)
        (collect_typebase_rules elts contributions) state
  in
    let val (cs, owned) = apply_tyinfo_rules remaining state'
    in (catch_up_distinct elts cs, owned) end
  end

fun reconcile_tyinfo contributions tyi state =
  let
    val tyname = TypeBasePure.ty_name_of tyi
    val (state', remaining) =
      reconcile_owned
        (fn {tyname = owned_name, ...} => owned_name = tyname)
        (rules_for_tyinfo contributions tyi) state
  in
    let val (cs, owned) = apply_tyinfo_rules remaining state'
    in (reconcile_distinct tyi cs, owned) end
  end

(* A deferred update that raises when the queue is replayed is reported
   and dropped, so one failing update cannot keep the claset pending. *)
fun deferred_update f cs =
  SOME (f cs)
  handle Portable.Interrupt => raise Portable.Interrupt
       | error =>
           (HOL_WARNING "clasetLib" "the_claset"
              ("dropping a deferred claset update that raised: " ^
               Feedback.exn_to_string error);
            NONE)

fun replay_pending elts typebase_rules [] (cs, owned, caught_up) =
      if caught_up then (cs, owned)
      else
        let val (cs', owned') = apply_tyinfo_rules typebase_rules (cs, owned)
        in (catch_up_distinct elts cs', owned') end
  | replay_pending elts typebase_rules (update :: updates)
      (cs, owned, caught_up) =
      (case update of
           CatchUpTypeBase catchup =>
             let
               val (cs', owned') =
                 reconcile_typebase elts catchup (cs, owned)
             in
               replay_pending elts typebase_rules updates
                 (cs', owned', true)
             end
         | Modify f =>
             (case deferred_update f cs of
                  SOME cs' =>
                    replay_pending elts typebase_rules updates
                      (cs', live_owned cs' owned, false)
                | NONE =>
                    replay_pending elts typebase_rules updates
                      (cs, owned, caught_up))
         | UpdateTypeInfo {contributions, tyi} =>
             let
               val (cs', owned') =
                 reconcile_tyinfo contributions tyi (cs, owned)
             in
               replay_pending elts typebase_rules updates
                 (cs', owned', true)
             end)

fun init_state_of _ _ (state as (_, _, Ready)) = state
  | init_state_of elts contributions (cs, owned, Pending pending) =
    let
      val typebase_rules = collect_typebase_rules elts contributions
      val (cs', owned') =
        replay_pending elts typebase_rules (List.rev pending)
          (cs, owned, false)
    in
      (cs', owned', Ready)
    end

fun modify f (cs, owned, Ready) =
      let val cs' = f cs
      in (cs', live_owned cs' owned, Ready) end
  | modify f (cs, owned, Pending pending) =
      (cs, owned, Pending (Modify f :: pending))

fun apply_to_global delta = modify (apply_cdelta delta)

(* Loading invokes this once for all a theory's deltas.  In particular, an
   unforced global state retains the complete batch for one lazy replay. *)
fun batch_finaliser _ deltas = modify (batch_apply deltas)

val adresult : (cdelta, cstate) AncestryData.fullresult =
  AncestryData.fullmake {
    adinfo = {tag = "claset", initial_values = [("min", state0)],
              apply_delta = apply_delta},
    uptodate_delta = uptodate_delta,
    sexps = {dec = decode_delta, enc = encode_delta},
    globinfo = {apply_to_global = apply_to_global,
                thy_finaliser = SOME batch_finaliser,
                initial_value = state0}
  }

fun update_claset f = #update_global_value adresult (modify f)

(* A pending state caught up against a TypeBase.  The replay reads
   nothing but the state, the TypeBase's entries and the recorded
   contributions, all compared by identity, so a context whose own
   state stays pending -- a proof's snapshot -- replays it once rather
   than at every read. *)
val caught_up =
  memoUtil.per_thread_function (fn () =>
    memoUtil.keyed_memo
      (fn (state, elts, contributions) =>
       fn (state', elts', contributions') =>
         Portable.pointer_eq (state, state') andalso
         Portable.pointer_eq (contributions, contributions') andalso
         Lib.list_eq (Lib.curry Portable.pointer_eq) elts elts')
      (fn (state, elts, contributions) =>
         init_state_of elts contributions state))

(* The claset of the context given.  A state still pending is caught up
   in that context, reading its TypeBase (the theorems its deltas name
   were looked up when they were decoded or recorded).  The result is
   recorded, so that the replay is done once, unless the global state has
   moved on meanwhile, in which case the record is left to the state that
   moved it. *)
fun the_claset_of ctxt =
  case #get_global_value_of adresult ctxt of
      (cs, _, Ready) => cs
    | state =>
        let
          val state' =
            caught_up (state, TypeBase.elts_of ctxt, !tyinfo_contributions)
        in
          #update_global_value adresult
            (fn current =>
               if Portable.pointer_eq (current, state) then state'
               else current);
          #1 state'
        end

fun the_claset () = the_claset_of (Context.snapshot ())

fun temp_add_rule spec named_th = update_claset (add_rule spec named_th)

(* The global claset always carries the rules derived from TypeBase, so a
   global removal of one, under any spelling of its name, is refused rather
   than lasting only until the next TypeBase catch-up. *)
fun is_tyinfo_rule_name name =
  let
    val local_name =
      case String.fields (fn c => c = #"$" orelse c = #".") name of
          [_, local_name] => local_name
        | _ => name
  in
    String.isPrefix tyinfo_prefix local_name
  end

fun refuse_tyinfo_removal fname name =
  HOL_WARNING "clasetLib" fname
    ("Ignoring " ^ name ^ ": rules derived from TypeBase stay in the \
     \global claset; drop one with Del, or with remove_rule and with_claset")

fun temp_delrule name =
  if is_tyinfo_rule_name name then refuse_tyinfo_removal "temp_delrule" name
  else
    update_claset (remove_named_rule name)

val augment_claset = update_claset

fun request_typebase_catchup contributions
      (cs, owned, Ready) =
      let
        val (cs', owned') =
          reconcile_typebase (TypeBase.elts_of (Context.snapshot ()))
            contributions (cs, owned)
      in (cs', owned', Ready) end
  | request_typebase_catchup contributions
      (cs, owned, Pending pending) =
      (cs, owned, Pending (CatchUpTypeBase contributions :: pending))

fun register_tyinfo_contribution (entry as (key, _)) =
  let
    val contributions = update_alist entry (!tyinfo_contributions)
  in
    tyinfo_contributions := contributions;
    #update_global_value adresult (request_typebase_catchup contributions)
  end

fun typebase_update tyi =
  let
    fun update (cs, owned, Ready) =
          let
            val (cs', owned') =
              reconcile_tyinfo (!tyinfo_contributions) tyi (cs, owned)
          in
            (cs', owned', Ready)
          end
      | update (cs, owned, Pending pending) =
          (cs, owned,
           Pending
             (UpdateTypeInfo
                {contributions = !tyinfo_contributions, tyi = tyi} ::
              pending))
  in
    #update_global_value adresult update;
    tyi
  end

val _ = TypeBase.register_update_fn typebase_update

(* The rules [iff_rules stem] derives are named [stem] with their kind,
   and a conjunct's after [stem] with its position. *)
fun iff_rule_name stem kind =
  stem ^ (case kind of
              clasetRules.Intro => "_intro"
            | clasetRules.Dest => "_dest"
            | _ => "_elim")

(* [~P <=> Q] also gives the introduction of [P] from [Q ==> F]
   ([iff_contrary_name]).  Not where [P] is a variable, as in
   [~p <=> (p = F)], or a variable applied: that rule opens every goal, and
   gives it no assumption but its own refutation, so the search goes round
   in it for ever. *)
fun iff_contrary left =
  case total boolSyntax.dest_neg left of
      SOME positive =>
        if is_var (#1 (strip_comb positive)) then NONE else SOME positive
    | NONE => NONE

fun iff_contrary_name stem = stem ^ "_contrary"

fun iff_conjunct_stem stem index = stem ^ "_" ^ Int.toString index

(* What an [iff] declaration derives is fixed by the final conclusion of
   its statement, under its quantifiers and antecedents: [iff_rules]
   derives the rules and [iff_rule_names] reads their names off the
   statement alone. *)
datatype iff_final =
    IffConjunction of term * term
  | IffEquation of term * term
  | IffNegation of term
  | IffStatement

fun iff_final final =
  if boolSyntax.is_conj final then IffConjunction (boolSyntax.dest_conj final)
  else if boolSyntax.is_eq final andalso
          type_of (fst (boolSyntax.dest_eq final)) = Type.bool
  then IffEquation (boolSyntax.dest_eq final)
  else if boolSyntax.is_neg final then IffNegation (boolSyntax.dest_neg final)
  else IffStatement

fun iff_statement_names stem statement =
  let
    val (prems, final) =
      boolSyntax.strip_imp_only (#2 (strip_forall statement))
    fun conjunct_names index conjunct =
      iff_statement_names (iff_conjunct_stem stem index)
        (list_mk_imp (prems, conjunct))
  in
    case iff_final final of
        IffConjunction (left, right) =>
          conjunct_names 0 left @ conjunct_names 1 right
      | IffEquation (left, _) =>
          map (iff_rule_name stem) [clasetRules.Intro, clasetRules.Dest] @
          (if isSome (iff_contrary left) then [iff_contrary_name stem] else [])
      | IffNegation _ => [iff_rule_name stem clasetRules.Elim]
      | IffStatement => [iff_rule_name stem clasetRules.Intro]
  end

fun iff_rule_names stem theorem = iff_statement_names stem (concl theorem)

(* An [iff] declaration's rules live below the theorem's name. *)
fun iff_stem name = name ^ ".__clasimp_iff"

fun declaration_names name theorem =
  name :: iff_rule_names (iff_stem name) theorem

fun remove_declaration name theorem cs =
  List.foldl (fn (rule, cs) => remove_rule rule cs) cs
    (declaration_names name theorem)

fun declaration_entries name theorem (CS {decls, ...}) =
  List.mapPartial
    (fn rule =>
       Option.map (fn decl => (#spec decl, decl_key decl))
         (find_decl decls rule))
    (declaration_names name theorem)

fun iff_rules name theorem =
  let
    val (outer_vars, _) = strip_forall (concl theorem)
    val outer_vars' = fresh_forall_vars theorem outer_vars
    val th = Drule.SPECL outer_vars' theorem
    val (prems, final) = boolSyntax.strip_imp_only (concl th)
    val safe = null prems
    fun spec kind = {kind = kind, safe = safe, prio = NONE}

    (* GEN_ALL's set traversal may reverse source binders.  Generalise
       the source binders in their order, then the remaining free
       variables of the conclusion not free in a hypothesis, in
       Term.compare order. *)
    fun gen_all_ordered result =
      let
        val eligible =
          HOLset.difference
            (FVL [concl result] empty_tmset, hyp_frees result)
        val source =
          List.filter (fn variable => HOLset.member (eligible, variable))
            outer_vars'
        val remaining =
          List.foldl
            (fn (variable, variables) =>
              HOLset.delete (variables, variable))
            eligible source
      in
        GENL (source @ HOLset.listItems remaining) result
      end

    (* The derived iff/not rule initially has the source antecedents as
       hypotheses and its new major premise last.  Discharge the source
       antecedents first, then the major, to put the major premise at the
       front as Isabelle's rotate_prems n does. *)
    fun rotate_major major result =
      gen_all_ordered
        (DISCH major (Lib.itlist DISCH prems result))

    (* Move source antecedents into hypotheses so that rotate_major can
       discharge them behind the new major premise. *)
    fun undisch_prems () = Lib.funpow (length prems) Drule.UNDISCH th

    fun equality_rules (left, right) =
      let
        val core = undisch_prems ()
        val (forward, backward) = EQ_IMP_RULE core
        val intro = rotate_major right (MP backward (ASSUME right))
        val dest = rotate_major left (MP forward (ASSUME left))
        (* The other two rules read [~P] only as an assumption or a goal of
           its own.  This one opens a goal [P] as the assumption [~P] is
           opened, so that an unknown made afterwards may be one of the
           variables [Q] introduces.  It is unsafe because [P] may hold an
           unknown already, which reflexivity or an assumption settles. *)
        fun contrary positive =
          let val refuted = mk_imp (right, boolSyntax.F)
          in
            rotate_major refuted
              (CCONTR positive
                 (MP (ASSUME refuted) (MP forward (ASSUME left))))
          end
      in
        [(spec clasetRules.Intro,
          (iff_rule_name name clasetRules.Intro, intro)),
         (spec clasetRules.Dest,
          (iff_rule_name name clasetRules.Dest, dest))] @
        (case iff_contrary left of
             SOME positive =>
               [({kind = clasetRules.Intro, safe = false, prio = NONE},
                 (iff_contrary_name name, contrary positive))]
           | NONE => [])
      end

    fun not_rule major =
      let
        val core = undisch_prems ()
        val false_th = MP (NOT_ELIM core) (ASSUME major)
        val result_var =
          variant (free_varsl (concl core :: hyp core))
            (mk_var ("iff_result", Type.bool))
        val result = MP (SPEC result_var boolTheory.FALSITY) false_th
        val elim = rotate_major major result
      in
        [(spec clasetRules.Elim,
          (iff_rule_name name clasetRules.Elim, elim))]
      end

    (* Each conjunct under the source antecedents is a declaration of its
       own, numbered 0 and 1 after [name], as Isabelle's mksimps
       (simpdata.ML [mksimps_pairs]) splits a conjunction declared [iff]
       into one rewrite per conjunct.  The conjunction itself would give
       only an introduction of the whole, and no view of any conjunct. *)
    fun conjunct_rules () =
      let
        val core = undisch_prems ()
        fun conjunct_rules index conjunct =
          iff_rules (iff_conjunct_stem name index)
            (gen_all_ordered (Lib.itlist DISCH prems conjunct))
      in
        conjunct_rules 0 (CONJUNCT1 core) @ conjunct_rules 1 (CONJUNCT2 core)
      end
  in
    case iff_final final of
        IffConjunction _ => conjunct_rules ()
      | IffEquation sides => equality_rules sides
      | IffNegation major => not_rule major
      | IffStatement =>
          [(spec clasetRules.Intro,
            (iff_rule_name name clasetRules.Intro, gen_all_ordered th))]
  end

fun number_contribution make_rule ths =
  List.concat (Lib.mapi make_rule ths)

fun injectivity_contribution tyi =
  case Lib.total TypeBasePure.one_one_of tyi of
      SOME (SOME th) =>
        let
          val stem = tyinfo_stem tyi ^ "_inject_"
          fun make_rule index conjunct =
            iff_rules (stem ^ Int.toString index) conjunct
        in
          number_contribution make_rule (CONJUNCTS th)
        end
    | _ => []

val _ = register_tyinfo_contribution
  ("claset-injectivity", injectivity_contribution)

fun export_rule spec name =
  let
    val delta = ADD (look_up {name = rule_kname name, spec = spec})
  in
    #record_delta adresult delta;
    #update_global_value adresult (apply_to_global delta)
  end

fun delrule name =
  if is_tyinfo_rule_name name then refuse_tyinfo_removal "delrule" name
  else
    let val delta = RM (normalise_rule_name name)
    in
      #record_delta adresult delta;
      #update_global_value adresult (apply_to_global delta)
    end

fun with_claset cs =
  AncestryData.with_temp_value adresult (cs, [], Ready)

fun priority_error attrname =
  raise mk_HOL_ERR "clasetLib" "attribute"
    ("Invalid priority for attribute " ^ attrname ^
     "; expected one integer from 1 to 100")

fun weight_error attrname =
  raise mk_HOL_ERR "clasetLib" "attribute"
    ("Invalid weight for attribute " ^ attrname ^
     "; expected one natural number")

fun penalty_error attrname =
  raise mk_HOL_ERR "clasetLib" "attribute"
    ("Invalid penalty for attribute " ^ attrname ^
     "; expected one integer")

(* Int.fromString both accepts shapes an attribute argument may not take
   (leading whitespace, a "+" sign, trailing text) and raises Overflow
   rather than returning NONE for a numeral too large for a fixed-width
   Int.  The shape is therefore checked first and the conversion itself is
   guarded, so that every malformed argument yields the documented
   HOL_ERR. *)
fun decimal_int arg =
  if size arg > 0 andalso CharVector.all Char.isDigit arg then
    Option.join (Lib.total Int.fromString arg)
  else NONE

fun signed_decimal_int arg =
  if String.isPrefix "~" arg then
    Option.map Int.~ (decimal_int (String.extract (arg, 1, NONE)))
  else decimal_int arg

fun priority_spec attrname (spec : rulespec) args =
  case args of
      [] => spec
    | [arg] =>
        (case decimal_int arg of
             SOME priority =>
               if 1 <= priority andalso priority <= 100 then
                 {kind = #kind spec, safe = false, prio = SOME priority}
               else priority_error attrname
           | NONE => priority_error attrname)
    | _ => priority_error attrname

fun weight_spec attrname (spec : rulespec) args =
  case args of
      [] => spec
    | [arg] =>
        (case decimal_int arg of
             SOME weight =>
               {kind = #kind spec, safe = true, prio = SOME weight}
           | NONE => weight_error attrname)
    | _ => weight_error attrname

fun penalty_spec attrname (spec : rulespec) args =
  case args of
      [] => spec
    | [arg] =>
        (case signed_decimal_int arg of
             SOME penalty =>
               {kind = #kind spec, safe = #safe spec, prio = SOME penalty}
           | NONE => penalty_error attrname)
    | _ => penalty_error attrname

fun register_checked_rule_attribute (attrname, checked_spec) =
  let
    fun storedf {name, args, ...} =
      export_rule (checked_spec args) name
    fun localf {name, args, thm, ...} =
      temp_add_rule (checked_spec args) (name, thm)
  in
    ThmAttribute.register_attribute
      (attrname, {storedf = storedf, localf = localf})
  end

fun register_rule_attribute (attrname, spec) =
  register_checked_rule_attribute
    (attrname,
     fn args =>
       if #safe spec then weight_spec attrname spec args
       else priority_spec attrname spec args)

val _ = List.app register_rule_attribute
  [("intro", intro_spec), ("sintro", sintro_spec),
   ("elim", elim_spec), ("selim", selim_spec),
   ("dest", dest_spec), ("sdest", sdest_spec),
   ("forward", forward_spec), ("sforward", sforward_spec)]

val _ =
  register_checked_rule_attribute
    ("norm", penalty_spec "norm" norm_spec)

(* Structural node count used only to weight rules: each leaf counts 1, an
   application sums its parts, an abstraction adds 1 for the binder.  This is
   a deliberate local metric, not the kernel's Term.term_size. *)
fun default_term_size tm =
  case dest_term tm of
      COMB (rator, rand) =>
        default_term_size rator + default_term_size rand
    | LAMB (_, body) => 1 + default_term_size body
    | _ => 1

fun default_goal_size (asl, w) =
  List.foldl (fn (asm, size) => default_term_size asm + size)
    (default_term_size w) asl

(* VAR_EQ_TAC substitutes an assumption [Tactic.eliminable] accepts, so
   it fails on a goal without one; such a goal is turned away before the
   tactic takes each assumption out to find that.  The safe cascades try
   the substitution on most goals they meet, and most have no equation to
   substitute. *)
fun var_eq_tac (goal as (assumptions, _)) =
  if List.exists Tactic.eliminable assumptions then
    BasicProvers.VAR_EQ_TAC goal
  else Tactical.NO_TAC goal

val claset_config =
  {hyp_subst_tac = var_eq_tac,
   size_of = default_goal_size}

end

fun mk_marker_const name =
  prim_mk_const {Thy = "clasetMarker", Name = name}

val SIntro_t = mk_marker_const "SIntro"
val Intro_t = mk_marker_const "Intro"
val SElim_t = mk_marker_const "SElim"
val Elim_t = mk_marker_const "Elim"
val SDest_t = mk_marker_const "SDest"
val Dest_t = mk_marker_const "Dest"
val Simp_t = mk_marker_const "Simp"
val Iff_t = mk_marker_const "Iff"
val Norm_t = mk_marker_const "Norm"
val Forward_t = mk_marker_const "Forward"
val SForward_t = mk_marker_const "SForward"
val Del_t = mk_marker_const "Del"

(* A caller that hands a tactic the same rules at every call -- a
   scope's rows, a fixed list of arguments -- marks the same theorems
   each time, and the tactic takes each mark apart again.  Both are
   functions of the theorem, so each is derived once: kept under the
   statement, and reused for the very theorem it was derived from.  A
   rule the search never uses then costs a call nothing. *)
fun theorem_memo derive =
  let
    val memo =
      memoUtil.per_thread_function (fn () =>
        memoUtil.identity_memo clasetRules.rule_memo_size Term.compare)
  in
    fn theorem => memo (concl theorem) theorem derive
  end

fun memo_marker def = theorem_memo (markerLib.genCong def)

val SIntro = memo_marker clasetMarkerTheory.SIntro_def
val Intro = memo_marker clasetMarkerTheory.Intro_def
val SElim = memo_marker clasetMarkerTheory.SElim_def
val Elim = memo_marker clasetMarkerTheory.Elim_def
val SDest = memo_marker clasetMarkerTheory.SDest_def
val Dest = memo_marker clasetMarkerTheory.Dest_def
val Simp = memo_marker clasetMarkerTheory.Simp_def
val Iff = memo_marker clasetMarkerTheory.Iff_def
val Norm = memo_marker clasetMarkerTheory.Norm_def
val Forward = memo_marker clasetMarkerTheory.Forward_def
val SForward = memo_marker clasetMarkerTheory.SForward_def

val destSIntro =
  markerLib.genUnCong SIntro_t clasetMarkerTheory.SIntro_def
val destIntro = markerLib.genUnCong Intro_t clasetMarkerTheory.Intro_def
val destSElim = markerLib.genUnCong SElim_t clasetMarkerTheory.SElim_def
val destElim = markerLib.genUnCong Elim_t clasetMarkerTheory.Elim_def
val destSDest = markerLib.genUnCong SDest_t clasetMarkerTheory.SDest_def
val destDest = markerLib.genUnCong Dest_t clasetMarkerTheory.Dest_def
val destSimp = markerLib.genUnCong Simp_t clasetMarkerTheory.Simp_def
val destIff = markerLib.genUnCong Iff_t clasetMarkerTheory.Iff_def
val destNorm = markerLib.genUnCong Norm_t clasetMarkerTheory.Norm_def
val destForward =
  markerLib.genUnCong Forward_t clasetMarkerTheory.Forward_def
val destSForward =
  markerLib.genUnCong SForward_t clasetMarkerTheory.SForward_def

val Del = markerLib.genmktagged clasetMarkerTheory.Del_def
val destDel = markerLib.gendest_tagged Del_t

datatype marker_payload = Theorem of thm | DeleteName of string
type marker_info =
  {name : string, spec : rulespec option, payload : marker_payload}

type marker_registration =
  {spec : rulespec option, dest : thm -> marker_payload option}

fun theorem_marker name spec dest : string * marker_registration =
  (name, {spec = spec, dest = theorem_memo (Option.map Theorem o dest)})

val marker_registry = Symtab.make
  [theorem_marker "SIntro" (SOME sintro_spec) destSIntro,
   theorem_marker "Intro" (SOME intro_spec) destIntro,
   theorem_marker "SElim" (SOME selim_spec) destSElim,
   theorem_marker "Elim" (SOME elim_spec) destElim,
   theorem_marker "SDest" (SOME sdest_spec) destSDest,
   theorem_marker "Dest" (SOME dest_spec) destDest,
   theorem_marker "Simp" NONE destSimp,
   theorem_marker "Iff" NONE destIff,
   theorem_marker "Norm" (SOME norm_spec) destNorm,
   theorem_marker "Forward" (SOME forward_spec) destForward,
   theorem_marker "SForward" (SOME sforward_spec) destSForward,
   ("Del", {spec = NONE, dest = Option.map DeleteName o destDel})]

fun marker_of theorem =
  let val conclusion = concl theorem
  in
    if not (is_comb conclusion) then NONE
    else
      let val head = rator conclusion
      in
        if not (is_const head) then NONE
        else
          case dest_thy_const head of
              {Thy = "clasetMarker", Name = name, ...} =>
                (case Symtab.lookup marker_registry name of
                     NONE => NONE
                   | SOME {spec, dest} =>
                       Option.map
                         (fn payload =>
                           {name = name, spec = spec, payload = payload})
                         (dest theorem))
            | _ => NONE
      end
  end

val marker_prefix = "__claset_marker_"

local
  open clasetRules
in

fun marker_decl (decl : decl) = String.isPrefix marker_prefix (#name decl)

type transport_rule = decl

fun transport_rules {safe_only}
      (CS {decls = base, ...}) (CS {decls = effective, ...}) =
  let
    fun eligible (decl : decl) = not safe_only orelse #safe (#spec decl)
    (* A marker may reuse a deleted name.  Take marker slots only from
       the effective inventory below, never twice. *)
    fun kept (decl : decl) =
      not (marker_decl decl) andalso
      decl_name_member effective (#name decl) andalso eligible decl
  in
    List.filter kept (dest_decls base) @
    List.filter (fn decl => marker_decl decl andalso eligible decl)
      (dest_decls effective)
  end

fun transport_rule_theorem (decl : transport_rule) = #orig decl

fun stored_rule_exemption ({spec, ...} : transport_rule) =
  clasetRules.exemption_of (#kind spec)

fun transport_rule_exemption (rule : transport_rule) =
  if #safe (#spec rule) then stored_rule_exemption rule
  else clasetRules.ExemptNone

(* Admission canonicalizes the original against the signature at the
   time the returned function is called. *)
fun prepare_transported_rule ({spec, info, ...} : transport_rule) theorem =
  let
    val derived_info = ext_info spec theorem
  in
    if safe_class_of spec info = safe_class_of spec derived_info then
      SOME (fn name => fn cs => add_decl_by extend_derived_decl
        (make_rule_decl_with_info spec derived_info (name, theorem)) cs)
    else NONE
  end

end

fun fresh_rule_name_indexed {prefix, from} (CS {decls, ...}) =
  let
    fun find index =
      let val name = prefix ^ Int.toString index
      in
        if clasetRules.decl_name_member decls name then find (index + 1)
        else (name, index)
      end
  in
    find from
  end

fun fresh_rule_name options cs = #1 (fresh_rule_name_indexed options cs)

fun classical_rule ({kind=clasetRules.Intro,...} : rulespec) = true
  | classical_rule {kind=clasetRules.Elim,...} = true
  | classical_rule {kind=clasetRules.Dest,...} = true
  | classical_rule _ = false

fun process_claset_tags thms cs =
  let
    fun process (cs, rest, _) [] = (cs, List.rev rest)
      | process (cs, rest, from) (th :: ths) =
          case marker_of th of
              SOME {spec=SOME spec,payload=Theorem rule,...} =>
                if classical_rule spec then
                  let
                    val (name, index) = fresh_rule_name_indexed
                      {prefix = marker_prefix, from = from} cs
                  in
                    process (add_rule spec (name, rule) cs, rest, index) ths
                  end
                else
                  process (cs, th :: rest, from) ths
            | SOME {payload=DeleteName name,...} =>
                let
                  val next =
                    if String.isPrefix marker_prefix name then 0 else from
                in
                  process (remove_named_rule name cs, rest, next) ths
                end
            | _ => process (cs, th :: rest, from) ths
  in
    process (cs, [], 0) thms
  end

type simp_arg_split =
  {simp_rules : thm list,
   iff_rules : thm list,
   simp_controls : thm list,
   rest : thm list}

datatype simp_arg_bucket = SimpRule | IffRule | SimpControl | Plain

fun simp_arg_bucket theorem =
  case marker_of theorem of
      SOME {name="Simp",payload=Theorem rule,...} => (SimpRule,rule)
    | SOME {name="Iff",payload=Theorem rule,...} => (IffRule,rule)
    | _ =>
        if markerLib.is_directive theorem
        then (SimpControl, theorem)
        else (Plain, theorem)

(* Each bucket keeps the arguments in the order they were given. *)
fun classify_simp_args theorems =
  let
    val tagged = map simp_arg_bucket theorems
    fun bucket wanted =
      List.mapPartial
        (fn (tag, theorem) => if tag = wanted then SOME theorem else NONE)
        tagged
  in
    {simp_rules = bucket SimpRule,
     iff_rules = bucket IffRule,
     simp_controls = bucket SimpControl,
     rest = bucket Plain}
  end

(* Markers naming a rule class only the aesop front end installs (see its
   own marker pass).  They survive process_claset_tags and mean nothing to
   a plain classical tactic, so they are reported rather than assumed. *)
fun aesop_marker_name theorem =
  case marker_of theorem of
      SOME {name="Norm",...} => SOME "Norm"
    | SOME {name="Forward",...} => SOME "Forward"
    | SOME {name="SForward",...} => SOME "SForward"
    | _ => NONE

(* Checked wherever arguments become assumptions, not only where the
   classical engines collect them: assuming a marker would leave a
   nonsense hypothesis on the goal with no diagnostic. *)
fun check_aesop_markers function theorems =
  case List.mapPartial aesop_marker_name theorems of
      [] => ()
    | name :: _ =>
        raise mk_HOL_ERR "clasetLib" function
          (name ^ " marker requires an Aesop-aware tactic")

(* process_claset_tags consumes the classical marker vocabulary.  Plain
   leftovers become inserted facts; generic simplifier controls are either
   unwrapped to their theorem payload or discarded as inert here. *)
fun invocation_facts theorems =
  let
    val {simp_rules, iff_rules, rest, ...} =
      classify_simp_args (map markerLib.strip_wrappers theorems)
  in
    if not (null simp_rules) then
      raise mk_HOL_ERR "clasetLib" "invocation_facts"
        "Simp marker requires a tactic with a simpset"
    else if not (null iff_rules) then
      raise mk_HOL_ERR "clasetLib" "invocation_facts"
        "Iff marker requires a tactic with a simpset"
    else (check_aesop_markers "invocation_facts" rest; rest)
  end

(* Matching uses applications with a constant head, and abstractions,
   which matching takes apart with their bound variables in scope: the
   pair map [\p. (f (FST p), SND p)] says what its pair's second
   component is when no constant-headed term of a fact does, and a
   quantifier's operand [\x. x IN t] says what type [x] has.  After
   crossing an abstraction on the fact's side, check that the site's
   variables also occur free in the whole fact. *)
val abstraction_key = ""

fun matchable_subterms_with checkpoint under_abstraction term =
  let
    fun head_name sub =
      if is_comb sub then head_name (rator sub)
      else if is_const sub then SOME (fst (dest_const sub))
      else NONE

    fun eligible under_binder sub =
      not under_binder orelse under_abstraction sub

    (* Visit in [find_terms] order, returning the sites in reverse.  Every
       operator in an application spine has the same head. *)
    fun visit head under_binder sub sites =
      let val _ = checkpoint ()
      in
        if is_comb sub then
          let
            val (operator, operand) = dest_comb sub
            val name =
              case head of
                  NONE => head_name operator
                | SOME known => known
            val sites' =
              case name of
                  SOME key =>
                    if eligible under_binder sub
                    then (key, sub) :: sites else sites
                | NONE => sites
          in
            visit NONE under_binder operand
              (visit (SOME name) under_binder operator sites')
          end
        else if is_abs sub then
          visit NONE true (body sub)
            (if eligible under_binder sub
             then (abstraction_key, sub) :: sites else sites)
        else sites
      end
  in
    visit NONE false term []
  end

fun goal_match_sites checkpoint goal_terms =
  List.concat
    (map (matchable_subterms_with checkpoint (fn _ => true)) goal_terms)

fun match_indexed_sites get_sites =
  let
    (* Prepend from the right to preserve the original order within a head. *)
    val sites =
      Portable.HOLSusp.delay
        (fn () =>
          List.foldr
            (fn ((head, site), index) =>
              Redblackmap.insertWith
                (fn (later, earlier) => earlier @ later)
                (index, head, [site]))
            (Redblackmap.mkDict String.compare)
            (get_sites ()))
  in
    fn match =>
      fn [] => []
       | patterns =>
           let val index = Portable.HOLSusp.force sites
           in
             List.concat
               (map
                 (fn (head, pattern) =>
                   List.mapPartial (fn site => match (pattern, site))
                     (Option.getOpt (Redblackmap.peek (index, head), [])))
                 patterns)
           end
  end

fun match_measured_sites budget goal_terms =
  let
    val charge_many = searchBudget.charge_many budget searchBudget.Candidate
    val cached = ref NONE
    fun get_sites () =
      case !cached of
          SOME (matched, count, visits) =>
            (charge_many visits; (matched, count))
        | NONE =>
            let
              val visits = ref 0
              fun checkpoint () =
                (searchBudget.charge budget searchBudget.Candidate;
                 visits := !visits + 1)
              val sites = goal_match_sites checkpoint goal_terms
              val count = length sites
              val matched = match_indexed_sites (fn () => sites)
            in
              cached := SOME (matched, count, !visits);
              (matched, count)
            end
  in
    fn match => fn patterns =>
      let
        (* Each fact pays for the original traversal and all head checks
           before any type match, including when there are no patterns. *)
        val (matched, count) = get_sites ()
        val _ = List.app (fn _ => charge_many count) patterns
      in
        matched match patterns
      end
  end

fun compare_type_binding ({redex, residue}, {redex = other, residue = value}) =
  Lib.pair_compare (Type.compare, Type.compare)
    ((redex, residue), (other, value))

val compare_type_substitution = List.collate compare_type_binding

(* The inputs are ordered by redex, with each variable bound once. *)
fun sorted_types_compatible
      ((left as {redex, residue} :: ls) : (hol_type, hol_type) Lib.subst)
      (right as {redex = other, residue = value} :: rs) =
      (case Type.compare (redex, other) of
           LESS => sorted_types_compatible ls right
         | GREATER => sorted_types_compatible left rs
         | EQUAL =>
             Type.compare (residue, value) = EQUAL andalso
             sorted_types_compatible ls rs)
  | sorted_types_compatible _ _ = true

(* If every binding agrees, the compatibility graph is complete and its
   sole maximal clique is the full input. Preserve the first occurrence
   of each binding, as in the general clique union. *)
fun complete_type_join substitutions =
  let
    exception Conflict
    fun add (binding as {redex, residue}, state as (seen, reversed)) =
      case Redblackmap.peek (seen, redex) of
          NONE => (Redblackmap.insert (seen, redex, residue),
                   binding :: reversed)
        | SOME earlier =>
            if Type.compare (earlier, residue) = EQUAL then state
            else raise Conflict
    val (_, reversed) = List.foldl
      (fn (types, state) => List.foldl add state types)
      (Redblackmap.mkDict Type.compare, []) substitutions
  in SOME (List.rev reversed) end
  handle Conflict => NONE

(* Maximal compatible unions avoid enumerating every compatible subset. *)
fun maximal_type_joins_with budgeted charge ordered substitutions =
  case substitutions of
      [] => []
    | [_] => []
    | _ =>
        let
          fun compatible
                (left : (hol_type, hol_type) Lib.subst) right =
            (charge searchBudget.Candidate;
             List.all
               (fn {redex, residue} =>
                 case List.find
                        (fn {redex = other, residue = _} =>
                          Type.compare (redex, other) = EQUAL) right of
                     NONE => true
                   | SOME {redex = _, residue = other} =>
                       Type.compare (residue, other) = EQUAL)
               left)
          fun same_types left right =
            length left = length right andalso
            (charge searchBudget.Candidate;
             List.all
               (fn {redex, residue} =>
                 List.exists
                   (fn {redex = other, residue = value} =>
                     Type.compare (redex, other) = EQUAL andalso
                     Type.compare (residue, value) = EQUAL)
                   right)
               left)
          val unique =
            if budgeted then
              List.foldl
                (fn (types, kept) =>
                  if List.exists (same_types types) kept then kept
                  else kept @ [types]) [] substitutions
            else substitutions
          val direct =
            case unique of
                [] => SOME []
              | [_] => SOME []
              | _ =>
                  if budgeted then NONE
                  else Option.map (fn joined => [joined])
                         (complete_type_join unique)
        in
          case direct of
              SOME joins => joins
            | NONE =>
                let
                  val parts = Vector.fromList unique
                  val count = Vector.length parts
                  val neighbors = Array.array (count, [])
                  fun connect i =
                    let
                      val matches =
                        case ordered of
                            NONE =>
                              let val left = Vector.sub (parts, i)
                              in fn j => compatible left (Vector.sub (parts, j))
                              end
                          | SOME keyed =>
                              let val left = Vector.sub (keyed, i)
                              in fn j => sorted_types_compatible left
                                           (Vector.sub (keyed, j))
                              end
                      fun visit j =
                        if j = count then ()
                        else
                          (if matches j then
                             (Array.update (neighbors, i,
                                j :: Array.sub (neighbors, i));
                              Array.update (neighbors, j,
                                i :: Array.sub (neighbors, j)))
                           else ();
                           visit (j + 1))
                    in
                      visit (i + 1)
                    end
                  val _ = List.app connect (List.tabulate (count, I))
                  (* The connection loop visits each vertex's neighbors in
                     increasing order, so each list is already descending.
                     Store only edges, with binary search within each row. *)
                  val rows = Vector.tabulate (count,
                    fn i => Vector.fromList (Array.sub (neighbors, i)))
                  fun adjacent i j =
                    let
                      val _ = charge searchBudget.Candidate
                      val row = Vector.sub (rows, i)
                      fun find low high =
                        if low >= high then false
                        else
                          let val mid = low + (high - low) div 2 in
                            case Int.compare (j, Vector.sub (row, mid)) of
                                LESS => find (mid + 1) high
                              | EQUAL => true
                              | GREATER => find low mid
                          end
                    in find 0 (Vector.length row) end
                  fun intersect i candidates =
                    List.filter (adjacent i) candidates
                  fun score i pending =
                    List.foldl
                      (fn (j, size) => if adjacent i j then size + 1
                                      else size)
                      0 pending
                  fun pivot pending first rest excluded =
                    let
                      fun consider (i, (best, best_score)) =
                        let val size = score i pending
                        in
                          if size > best_score then (i, size)
                          else (best, best_score)
                        end
                    in
                      #1 (List.foldl consider
                        (List.foldl consider
                          (first, score first pending) rest)
                        excluded)
                    end
                  val found = ref []
                  fun visit chosen [] [] =
                        (charge searchBudget.Candidate;
                         found := Listsort.sort Int.compare chosen :: !found)
                    | visit _ [] _ = ()
                    | visit chosen (pending as first :: rest) excluded =
                      let
                        val selected = pivot pending first rest excluded
                        val candidates =
                          List.filter (fn j => not (adjacent selected j))
                            pending
                        fun branches [] _ _ = ()
                          | branches (i :: rest) available seen =
                              (visit (i :: chosen)
                                 (intersect i available) (intersect i seen);
                               branches rest
                                 (List.filter (fn j => i <> j) available)
                                 (i :: seen))
                      in
                        branches candidates pending excluded
                      end
                  val _ = visit [] (List.tabulate (count, fn i => i)) []
                  val cliques =
                    Listsort.sort (List.collate Int.compare) (!found)
                  fun union_measured indices =
                    List.foldl
                      (fn (i, joined) =>
                        List.foldl
                          (fn ({redex, residue}, kept) =>
                            if List.exists
                                 (fn {redex = other, residue = _} =>
                                   (charge searchBudget.Candidate;
                                    Type.compare (redex, other) = EQUAL))
                                 kept then kept
                            else kept @ [{redex = redex, residue = residue}])
                          joined (Vector.sub (parts, i))) [] indices
                in
                  List.mapPartial
                    (fn indices =>
                      case indices of
                          [] => NONE
                        | [_] => NONE
                        | _ =>
                            if budgeted then SOME (union_measured indices)
                            else
                              (* The clique's substitutions agree pairwise. *)
                              complete_type_join
                                (map (fn i => Vector.sub (parts, i)) indices))
                    cliques
                end
        end

(* A substitution that leaves some of [loose] open gives a copy that is
   more general than the goal can use.  Binding the variables [target]
   binds, wherever they are open, turns a proof from the copies into one
   from their images: the goal has none of these variables.  Where every
   image is a copy already, the images alone are enough, and a search is
   spared the general copies, which match next to nothing and are taken
   apart all the same. *)
fun without_general_copies charge loose substitutions =
  let
    val complete = length loose
    fun is_open (types : (hol_type, hol_type) Lib.subst) =
      length types < complete
    fun binding (types : (hol_type, hol_type) Lib.subst) variable =
      Option.map #residue
        (List.find
           (fn {redex, residue = _} =>
             Type.compare (redex, variable) = EQUAL)
           types)
    fun added (target : (hol_type, hol_type) Lib.subst) types =
      List.filter
        (fn {redex, residue = _} => not (isSome (binding types redex)))
        target
    fun same left (right : (hol_type, hol_type) Lib.subst) =
      (charge searchBudget.Candidate;
       length left = length right andalso
       List.all
         (fn {redex, residue} =>
           case binding left redex of
               NONE => false
             | SOME value => Type.compare (value, residue) = EQUAL)
         right)
    fun specialize (target, copies) =
      let
        val (general, others) =
          List.partition
            (fn types => is_open types andalso not (null (added target types)))
            copies
        fun has_image types =
          List.exists (same (types @ added target types)) others
      in
        if List.all has_image general then others else copies
      end
  in
    if List.exists is_open substitutions then
      List.foldl specialize substitutions substitutions
    else substitutions
  end

(* A fact reaches a goal as an assumption, and the kernel fixes an
   assumption's type variables.  The same statement declared to the
   claset is instantiated freely, so a fact stated at [:'a -> 'b] is
   unusable exactly where a rule at that statement would apply:
   [bijI] at [INJ f s t ==> SURJ f s t ==> BIJ f s t] says nothing
   about a goal at one type until its [:'b] is [:'a].  Isabelle's
   [using] leaves a fact's type variables schematic and instantiates
   them per use; the instances a goal determines are built here
   instead.

   A fact carrying a type variable the goal never mentions says
   nothing the goal can use as written: its atoms are at a type no
   term of the goal is at, so nothing it states can meet anything the
   goal states.  Such a fact is replaced by the instances the goal
   determines for it, and kept as written if there are none.

   A fact whose type variables the goal does mention is kept and the
   instances are offered beside it.  Mentioning is by name, and the goal
   may need the fact at another of its types: a fact at [:'a] against a
   goal that mentions [:'a] and [:'b] may be wanted at [:'b].  Keeping
   the fact guards against a wrong guess, since the instance the goal
   needs may be the citation itself.

   A match then contributes only where it leaves alone the type
   variables the fact shares with the goal through a genuine free
   variable of its own, and the types of its support hypotheses.
   Quantified variables are specialized freshly after that
   classification, and loose type variables are freshened apart from
   the goal before matching.  Thus neither binder nor type-variable
   spelling determines which instances are offered. *)
fun goal_variables goal_terms =
  (Term.FVL goal_terms Term.empty_tmset,
   List.foldl (fn (term, seen) => Lib.union (type_vars_in_term term) seen)
     [] goal_terms)

fun polymorphic_instances_with budgeted charge
      get_goal_variables match_sites fact original_types =
  let
    val quantified = fst (boolSyntax.strip_forall (Thm.concl fact))
    val specialized =
      Drule.SPECL (map (Term.genvar o Term.type_of) quantified) fact
    val body = Thm.concl specialized
    val (goal_variables, goal_type_variables) = get_goal_variables ()
    val fact_variables =
      Term.free_varsl (Thm.concl fact :: Thm.hyp fact)
    val alien = Lib.set_diff original_types goal_type_variables
    val support_types =
      List.foldl
        (fn (term, seen) => Lib.union (type_vars_in_term term) seen)
        [] (Thm.hyp fact)
    val fixed =
      List.foldl
        (fn (variable, seen) =>
          if HOLset.member (goal_variables, variable) then
            Lib.union (Type.type_vars (Term.type_of variable)) seen
          else
            seen)
        support_types fact_variables
    val loose = Lib.set_diff (type_vars_in_term body) fixed
    val fresh_types =
      map (fn ty => {redex = ty, residue = Type.gen_tyvar ()}) loose
    fun same_support left right =
      List.all
        (fn term =>
          List.exists
            (fn other =>
              (charge searchBudget.Candidate;
               Term.aconv term other)) right) left andalso
      List.all
        (fn term =>
          List.exists
            (fn other =>
              (charge searchBudget.Candidate;
               Term.aconv term other)) left) right
  in
    if null loose then [fact]
    else
      let
        val _ = charge searchBudget.Normalization
        val match_fact = Thm.INST_TYPE fresh_types fact
        val _ = charge searchBudget.Normalization
        val match_body =
          Thm.concl
            (Drule.SPECL
              (map (Term.genvar o Term.type_of)
                (fst (boolSyntax.strip_forall (Thm.concl match_fact))))
              match_fact)
        val match_loose = map #residue fresh_types
        val schematic = Portable.HOLSusp.delay
          (fn () => Term.FVL [match_body] Term.empty_tmset)
        fun eligible sub =
          case free_vars sub of
              [] => true
            | variables =>
                let val free = Portable.HOLSusp.force schematic
                in List.all (fn v => HOLset.member (free, v)) variables end
        (* An abstraction that matches every function of its type names
           no type: [\x. f x] would take the type of every abstraction of
           the goal.  [\x. h (g x)] matches compositions only, and does
           name the types of the one it meets. *)
        fun informative (key, pattern) =
          key <> abstraction_key orelse
          let
            val (bound, body) = dest_abs pattern
            val generic =
              mk_abs (bound,
                      mk_comb (genvar (type_of bound --> type_of body),
                               bound))
          in
            not (Lib.can (Term.match_term pattern) generic)
          end
        val patterns =
          List.filter informative
            (matchable_subterms_with (fn () => charge searchBudget.Candidate)
               eligible match_body)
        fun instance_of (pattern, site) =
          (charge searchBudget.Candidate;
           case Lib.total (Term.match_term pattern) site of
              NONE => NONE
            | SOME (_, types) =>
                let
                  (* A match reports the type variables it leaves where
                     they are as well; those bind nothing. *)
                  val proper =
                    List.filter
                      (fn {redex, residue} =>
                        not (Type.compare (redex, residue) = EQUAL))
                      types
                in
                  if null proper then NONE
                  else if List.all
                            (fn {redex, ...} => Lib.mem redex match_loose)
                            proper
                  then SOME proper
                  else NONE
                end)
        val matched = match_sites instance_of patterns
        (* Retain each original binding order for INST_TYPE proof records.
           The ordered deduplication keys also serve the compatibility scan. *)
        val (substitutions, ordered) =
          case (budgeted, match_loose) of
              (true, _) => (matched, NONE)
            | (false, [_]) =>
                (listUtil.distinct_by compare_type_substitution I matched,
                 NONE)
            | _ =>
                let
                  val keyed = map
                    (fn types =>
                      (types, Listsort.sort compare_type_binding types))
                    matched
                  val unique = listUtil.distinct_by compare_type_substitution
                    #2 keyed
                in
                  (map #1 unique, SOME (Vector.fromList (map #2 unique)))
                end
        fun instantiate types =
          (charge searchBudget.Normalization;
           Thm.INST_TYPE types match_fact)
        fun add_measured_instance (types, kept) =
          let
            val instance = instantiate types
          in
            if List.exists
                 (fn earlier =>
                   (charge searchBudget.Candidate;
                    aconv (Thm.concl earlier) (Thm.concl instance))
                   andalso same_support (Thm.hyp earlier)
                     (Thm.hyp instance))
                 kept
            then kept
            else kept @ [instance]
          end
        fun add_indexed_instance (types, state as (seen, kept)) =
          let
            val instance = instantiate types
            (* The kernel returns hypotheses in Term.compare order. *)
            val key = (Thm.concl instance, Thm.hyp instance)
          in
            if HOLset.member (seen, key) then state
            else (HOLset.add (seen, key), instance :: kept)
          end
        val copies =
          case (budgeted, match_loose) of
              (* Distinct proper substitutions for one type variable are
                 incompatible. Measured search still charges for the
                 pairs. *)
              (false, [_]) => substitutions
            | _ =>
                without_general_copies charge match_loose
                  (substitutions @
                   maximal_type_joins_with budgeted charge ordered
                     substitutions)
        fun collect add initial = List.foldl add initial copies
        val instances =
          if budgeted then collect add_measured_instance []
          else
            List.rev (#2 (collect add_indexed_instance
              (HOLset.empty (Lib.pair_compare
                (Term.compare, List.collate Term.compare)), [])))
      in
        if null instances then [fact]
        else if null alien then fact :: instances
        else instances
      end
  end

fun goal_type_instances_with budgeted charge
      get_goal_variables match_sites fact =
  (charge searchBudget.Normalization;
   case type_vars_in_term (Thm.concl fact) of
       [] => [fact]
     | original_types =>
         polymorphic_instances_with budgeted charge
           get_goal_variables match_sites fact original_types)

(* ASSUME_TAC conses onto the assumption list, so the facts are assumed
   back-to-front to leave them in declaration order.  Order is observable:
   it is the recency tie-break the classical engines use when scanning
   assumptions, and what FIRST_ASSUM and friends see in the residue.
   The marker check stays where the tactic is built; the instances a
   fact is inserted at are the goal's, so they are taken when it runs. *)
fun insert_facts_tac_with budget facts =
  (check_aesop_markers "INSERT_FACTS_TAC" facts;
   fn goal as (assumptions, target) =>
     let
       val terms = target :: assumptions
       val variables = Portable.HOLSusp.delay (fn () => goal_variables terms)
       fun get_goal_variables () = Portable.HOLSusp.force variables
       val (budgeted, charge, match_sites) =
         case budget of
             NONE =>
               (false, fn _ => (),
                match_indexed_sites
                  (fn () => goal_match_sites listUtil.no_checkpoint terms))
           | SOME owned =>
               (true, searchBudget.charge owned,
                match_measured_sites owned terms)
       val instances =
         List.rev
           (List.concat
             (map
               (goal_type_instances_with budgeted charge
                 get_goal_variables match_sites)
               facts))
       fun assume fact inner ctxt =
         (charge searchBudget.Application;
          Tactic.ASSUME_TAC fact inner ctxt)
     in
       Tactical.MAP_EVERY assume instances goal
     end)

fun INSERT_FACTS_TAC facts =
  insert_facts_tac_with NONE facts

fun INSERT_FACTS_TAC_BUDGETED budget facts =
  insert_facts_tac_with (SOME budget) facts

(* A second reading is a search that the user has not asked for, and most
   often there is no proof to find.  So its searches end, those also that
   have no limit where the user asks for them: they charge this budget,
   the classical engines the work of their steps and of the rules they try
   as applications (see [classicalLib.reading_charge]) and the tableau
   what it does.  The simplification does so too, beside the budget of the
   call.  AESOP's has limits of its own for the whole call (see
   [clasimpLib.search_simp]) and charges nothing here.  Each limit is about
   two seconds of the work that charges it.  A normalization takes the
   simplifier some four microseconds, and the tableau makes ten candidates
   or more to one of its own.  RESOURCE_BUDGETS.md tells what proofs
   need. *)
val reading_applications = 12000000
val reading_normalizations = 9600000
val reading_limits : searchBudget.limits =
  {candidates = SOME 70000000, applications = SOME reading_applications,
   normalization = SOME reading_normalizations}

(* What a normalization charges, where the call may make [limit]: a
   reading may make half of them at most. *)
fun simplifier_weight limit =
  case limit of
      NONE => 16
    | SOME limit =>
        Int.max (16, reading_normalizations div Int.max (1, limit div 2))

(* Where the call simplifies, the reading may do only so much for a goal:
   it has these applications and normalizations at first, and as many more
   each time it has closed one (see [goal_closed]), up to its limits.  So a
   reading that closes many goals has all of them, and one that finds no
   proof of its goal ends early. *)
val goal_applications = 1500000
val goal_normalizations = 150000

(* The budget of the reading under way, whether it has refused a charge,
   whether [simplifying_in_reading] is at work for it, and what that does
   when a goal is closed. *)
val current_budget :
    {budget : searchBudget.budget, refused : unit -> exn option,
     simplifying : bool ref, closed : (unit -> unit) ref}
      option Context.Data.slot =
  Context.Data.new
    {name = "clasetLib.current_budget", empty = NONE,
     pp = fn _ => "<the work budget of a second reading>"}

fun reading_budget ctxt =
  case Context.Data.get current_budget ctxt of
      SOME {budget, ...} => SOME budget
    | NONE => NONE

fun reading_ended ctxt =
  case Context.Data.get current_budget ctxt of
      SOME {refused, ...} => Option.isSome (refused ())
    | NONE => false

fun goal_closed ctxt =
  case Context.Data.get current_budget ctxt of
      SOME {closed, ...} => !closed ()
    | NONE => ()

fun charge_simplification weight ctxt units =
  Option.app
    (fn budget =>
       searchBudget.charge_many budget searchBudget.Normalization
         (weight * units))
    (reading_budget ctxt)

fun call_weight budget =
  simplifier_weight (#normalization (searchBudget.limits budget))

(* The limits of a reading that has made these applications and
   normalizations, each of this [weight], when its goal begins. *)
fun limits_for_goal weight {applications, normalization}
      : searchBudget.limits =
  {candidates = #candidates reading_limits,
   applications =
     SOME (Int.min (reading_applications, applications + goal_applications)),
   normalization =
     SOME (Int.min (reading_normalizations,
                    normalization + weight * goal_normalizations))}

fun within_reading_budget own_budget ctxt =
  let
    val budget =
      searchBudget.create
        (case own_budget of
             NONE => reading_limits
           | SOME call =>
               limits_for_goal (call_weight call)
                 {applications = 0, normalization = 0})
  in
    (budget, Context.Data.update current_budget
       (K (SOME {budget = budget,
                 refused = searchBudget.refused_since budget,
                 simplifying = ref false, closed = ref ignore})) ctxt)
  end

(* The normalizations are charged to the reading at the end.  So [f] may
   make one more than the reading has left, and the charge is refused. *)
fun simplifying_in_reading budget f ctxt =
  let
    fun made budget = #normalization (searchBudget.usage budget)
    fun within reading simplifying closed =
      let
        val already = made budget
        val weight = call_weight budget
        fun more kind (limit : searchBudget.limits -> int option) limits =
          let
            fun units limits = Option.getOpt (limit limits, 0)
            val extra = units limits - units (searchBudget.limits reading)
          in
            if extra > 0 then searchBudget.extend reading kind extra else ()
          end
        val most =
          Option.getOpt
            (searchBudget.remaining budget searchBudget.Normalization,
             reading_normalizations)
        fun admissible () =
          case searchBudget.remaining reading searchBudget.Normalization of
              NONE => most
            | SOME units => Int.min (most, units div weight + 1)
        val admitted = ref (admissible ())
        fun next_goal () =
          let
            val {applications, normalization, ...} =
              searchBudget.usage reading
            val limits =
              limits_for_goal weight
                {applications = applications,
                 normalization =
                   normalization + weight * (made budget - already)}
            val _ = more searchBudget.Application #applications limits
            val _ = more searchBudget.Normalization #normalization limits
            val now = admissible ()
          in
            if now > !admitted then
              (searchBudget.extend budget searchBudget.Normalization
                 (now - !admitted);
               admitted := now)
            else ()
          end
        (* A search in turns may get back what it was charged for before
           this turn (see [searchTurns]), and then more than it makes. *)
        fun settle () =
          let val units = made budget - already
          in
            simplifying := false;
            closed := ignore;
            if units < 0 then
              searchBudget.refund_many reading searchBudget.Normalization
                (weight * ~units)
            else charge_simplification weight ctxt units
          end
        val _ = simplifying := true
        val _ = closed := next_goal
        val result =
          searchBudget.with_at_most budget searchBudget.Normalization
            (!admitted) f ctxt
          handle error => searchBudget.raise_after settle error
      in
        settle () handle searchBudget.LimitReached _ => ();
        result
      end
  in
    case Context.Data.get current_budget ctxt of
        SOME {budget = reading, simplifying as ref false, closed, ...} =>
          within reading simplifying closed
      | _ => f ctxt
  end

fun retried NONE tactic goal ctxt = tactic goal ctxt
  | retried (SOME budget) tactic goal ctxt =
      simplifying_in_reading budget (tactic goal) ctxt

(* [retry goal] names a second reading of a goal [first] leaves open or
   fails on; its answer is taken only where it closes the goal, and
   otherwise the first answer, or failure, stands.  So it does where the
   retry spends its own budget or [own_budget], the one the call has
   allocated; a caller's budget spent is the caller's to see. *)
fun closing_retry {own_budget : searchBudget.budget option} first retry
      goal ctxt =
  let
    val (result,failure) =
      (SOME (first goal ctxt),NONE)
      handle error as HOL_ERR _ => (NONE,SOME error)
    fun standing () =
      case (result,failure) of
          (SOME answer,_) => answer
        | (_,SOME error) => raise error
        | _ => raise mk_HOL_ERR "clasetLib" "closing_retry"
                       "missing result"
  in
    case result of
        SOME (answer as ([],_)) => answer
      | _ =>
          case retry goal of
              NONE => standing ()
            | SOME tactic =>
                let
                  val (budget, ctxt) = within_reading_budget own_budget ctxt
                  fun attempt () =
                    case retried own_budget tactic goal ctxt of
                        answer as ([],_) => answer
                      | _ => standing ()
                  (* Settling the reading can itself refuse a charge
                     while a different exception is unwinding. *)
                  fun guard budget = searchBudget.on_refusal budget
                    (fn _ => standing ())
                  fun reading () = guard budget attempt
                in
                  (case own_budget of NONE => reading ()
                                    | SOME call => guard call reading)
                  handle HOL_ERR _ => standing ()
                end
  end

(* For a search or tableau consumer, a supplied fact that is an
   implication is declared to the invocation claset and left out of the
   assumptions.  Isabelle's [using] chains a fact whose type variables
   stay schematic and whose premises its reasoner resolves where the
   proof wants a rule; an assumption here is type-fixed -- the instances
   [goal_type_instances_with] offers are the eager approximation of the
   first half -- and is a rule only where the search makes one of it,
   through the quantifier and implication eliminations, which is the
   expensive route to the same step.  The assumption is not merely
   redundant beside the rule: it enlarges the search, because both
   routes stay open at every node.

   Only an implication is declared instead of being inserted.  A fact
   that is not one stays an assumption: its shape can serve as a premise
   or occur under a connective.  Tableau search also gets a safe
   introduction view when such a fact has loose type variables, because
   an inserted assumption fixes them before a later goal exposes their
   useful carrier.  The view is safe because it has no premise: it closes
   the goal it meets.  A negation is not an implication here: [is_imp_only]
   keeps [~P] opaque, which leaves a negated fact where the tableau reads
   it as a literal.  A fact the claset declines -- an implication whose
   shape makes no destruction rule -- stays an assumption too, so no
   fact is lost by the routing.

   The rule reads the implication forwards only, from an assumption
   that matches its premise; Isabelle's [dest:] reads it so, and does
   not prove [k c] from [sp 3] with [$? sp ==> k c].  [using] also
   reads it backwards, as an assumption the search takes apart, which
   proves the premise as a goal.  So a call the rules leave without a
   proof is run again with the implications inserted, and that run is
   taken where it closes the goal.  The order keeps the cheap reading
   for every goal it proves.

   An inserted implication has the types its copies have.  Where the
   search can meet it at another (see [reaches_other_types]), that run
   also has an introduction view of each implication with loose type
   variables, if it is a tableau, and uses the implications as rewrites,
   if it simplifies.  The view is an unsafe rule: its premises are new
   goals, which a transitive or symmetric rule meets again, so each use
   has to count towards the depth.  Beside a copy, the view is a second
   route to every step the copy takes, and the rewrite takes the copy
   apart in every goal, which is why a run whose copies have all the
   types has neither. *)
datatype fact_reading =
  FactRules | FactPremises | FactPremisesAndRules

(* The facts that a run without the rewrites reads as assumptions and
   nothing else.  An implication with variables of its own is not one:
   its copies fix them. *)
fun assumed_only fact =
  not (clasetFacts.has_schematic_terms fact) andalso
  isSome (clasetFacts.implication_rule_view fact)

val invocation_fact_spec : rulespec =
  {kind = clasetRules.Dest, safe = false, prio = NONE}

val invocation_fact_prefix = "__invocation_fact_"

datatype fact_consumer = SafeFacts | SearchFacts | TableauFacts

(* Returns the claset the consumer runs against and the facts owed to
   the assumptions, in the order they were given. *)
fun declare_invocation_facts_with_charge charge
    consumer reading environment cs =
  let
    fun step (entry, (cs, assumed, from)) =
      let
        val _ = charge searchBudget.Candidate
        val fact = #theorem (clasetFacts.literal_view entry)
        fun install spec view keep_assumption =
          let
            val (name, index) = fresh_rule_name_indexed
              {prefix = invocation_fact_prefix, from = from} cs
            val theorem = #theorem (view : clasetFacts.view)
          in
            case Lib.total (add_derived_rule spec (name, theorem)) cs of
                SOME extended =>
                  (charge searchBudget.Application;
                   (extended, keep_assumption, index))
              | NONE => (cs, fact :: assumed, index)
          end
        val implication =
          if consumer = SafeFacts then NONE
          else clasetFacts.implication_rule_view entry
        val schematic =
          consumer = TableauFacts andalso
          clasetFacts.has_schematic_types entry
      in
        case implication of
            SOME view =>
              (case reading of
                   FactRules => install invocation_fact_spec view assumed
                 | FactPremises => (cs, fact :: assumed, from)
                 | FactPremisesAndRules =>
                     if schematic then
                       install intro_spec view (fact :: assumed)
                     else (cs, fact :: assumed, from))
          | NONE =>
              if schematic then
                install sintro_spec (clasetFacts.schematic_view entry)
                  (fact :: assumed)
              else (cs, fact :: assumed, from)
      end
    val (declared_cs, reversed, _) =
      List.foldl step (cs, [], 0) (clasetFacts.facts environment)
  in
    (declared_cs, List.rev reversed)
  end

fun invocation_claset base theorems =
  let val (tagged, leftovers) = process_claset_tags theorems base
  in
    (tagged, invocation_facts leftovers)
  end

type 'a invocation_simpset =
  {base : 'a,
   extend :
     {iff_prefix : string, simp_rules : thm list, iff_rules : thm list,
      claset : claset, simpset : 'a, context : Context.t} ->
     claset * 'a,
   steps : 'a -> typeReach.steps list}

(* A theorem's hypotheses are what Isabelle's proof context assumes for a
   fact proved from them: a step through the theorem keeps such a
   hypothesis, and the hypothesis fixes its free variables.  A parameter a
   tactic makes of a bound variable is fresh with respect to them, so a
   fact about a fixed [x] says nothing about a bound one. *)
val assumed_hypotheses : term list Context.Data.slot =
  Context.Data.new
    {name = "clasetLib.assumed_hypotheses", empty = [],
     pp = fn _ => "<the given theorems' hypotheses>"}

(* The search reads its goal reduced, so it takes such a hypothesis for an
   assumption that is spelt otherwise.  The theorem of the whole goal may
   have it only as the goal does. *)
fun spelt_as_assumed assumptions theorem =
  let
    val reduce =
      Conv.QCONV
        (Conv.THENC (clasetRules.paired_conv, Conv.DEPTH_CONV Drule.ETA_CONV))
    val reduced = Portable.HOLSusp.delay (fn () => map reduce assumptions)
    fun respell (hypothesis, theorem) =
      if tmem hypothesis assumptions then theorem
      else
        let
          val equation = reduce hypothesis
          fun meets equation' =
            aconv (rhs (concl equation)) (rhs (concl equation'))
        in
          case List.find meets (Portable.HOLSusp.force reduced) of
              SOME equation' =>
                PROVE_HYP
                  (EQ_MP (TRANS equation' (SYM equation))
                     (ASSUME (lhs (concl equation')))) theorem
            | NONE => theorem
        end
  in
    List.foldl respell theorem (Thm.hyp theorem)
  end

fun assuming theorems (tactic : tactic) (goal as (assumptions, _)) ctxt =
  case List.concat (map (Thm.hyp o markerLib.strip_wrappers) theorems) of
      [] => tactic goal ctxt
    | hypotheses =>
        let
          val (goals, validation) =
            tactic goal
              (Context.Data.update assumed_hypotheses
                 (Lib.op_union aconv hypotheses) ctxt)
        in
          (goals, spelt_as_assumed assumptions o validation)
        end

(* A tactic called within another, as by a claset's wrapper or an Aesop
   rule, works on a part of the goal the outer one was given. *)
val posed_names :
    term HOLset.set Portable.HOLSusp.susp option Context.Data.slot =
  Context.Data.new
    {name = "clasetLib.posed_names", empty = NONE,
     pp = fn _ => "<the free variables of the goal posed>"}

fun posing (assumptions, conclusion) =
  Context.Data.update posed_names
    (fn NONE =>
          SOME (Portable.HOLSusp.delay (fn () =>
            Term.FVL (conclusion :: assumptions) Term.empty_tmset))
      | outer => outer)

(* The environment is scoped to the tactic application, where the goal and
   its fixed parameters are known.  Views are demanded by the consumer. *)
fun with_invocation_fact_env_raw create_environment
    {iff_prefix,extra_markers}
    body base_cs (simpset : 'a invocation_simpset option) =
  markerLib.ABBRS_THEN
    (fn theorems => fn goal => fn ctxt =>
      (let
        val (classical_cs, invocation_ss, simp_controls, leftovers) =
          case simpset of
              NONE =>
                let val (cs, facts) = invocation_claset base_cs theorems
                in (cs, NONE, [], facts)
                end
            | SOME {base,extend,...} =>
                let
                  val {simp_rules,iff_rules,simp_controls,rest} =
                    classify_simp_args theorems
                  val (extended_cs, extended_ss) =
                    extend
                      {iff_prefix=iff_prefix, simp_rules=simp_rules,
                       iff_rules=iff_rules, claset=base_cs, simpset=base,
                       context=ctxt}
                  val (cs, facts) =
                    process_claset_tags rest extended_cs
                in
                  (cs, SOME extended_ss, simp_controls, facts)
                end
        val (invocation_cs, facts) =
          extra_markers leftovers classical_cs
        val environment = create_environment goal facts
      in
        assuming theorems
          (body invocation_cs invocation_ss simp_controls environment) goal
          (posing goal ctxt)
      end))

(* Whether the search can meet an implication of the invocation at types
   that none of its [copies] has, by a rule of [cs] or a rewrite. *)
fun reaches_other_types environment cs rewriting copies
      (assumptions, target) =
  let
    val polymorphic =
      List.mapPartial
        (fn fact =>
          if clasetFacts.has_schematic_types fact then
            Option.map
              (fn (view : clasetFacts.view) =>
                (clasetFacts.fixed_types fact, Thm.concl (#theorem view)))
              (clasetFacts.implication_rule_view fact)
          else NONE)
        (clasetFacts.facts environment)
  in
    not (null polymorphic) andalso
    let
      val rules =
        typeReach.index
          (map (fn (spec : rulespec, (_, theorem)) =>
                  typeReach.rule_step (#kind spec) theorem) (rules_of cs))
      val indexes = rules :: rewriting ()
      (* An implication leads to its own constants at the types of its
         copies only, so it is not among the steps for itself. *)
      fun reaches _ [] = false
        | reaches others ((cited as (fixed, statement)) :: rest) =
            let
              val citations =
                typeReach.index
                  (List.concat
                     (map (typeReach.citation_steps o #2) (others @ rest)))
              val sites =
                typeReach.sites (citations :: indexes)
                  (target :: assumptions) copies
            in
              typeReach.met_elsewhere sites fixed copies statement orelse
              reaches (cited :: others) rest
            end
    in
      reaches [] polymorphic
    end
  end

(* The invocation whose implications are assumed, and the reading that
   does so.  A consumer that also reads its facts as rewrites has read
   them so in the first reading, where a fact's rewrite takes away an
   inserted copy of it. *)
val current_reading :
    (clasetFacts.environment * fact_reading) option Context.Data.slot =
  Context.Data.new
    {name = "clasetLib.current_reading", empty = NONE,
     pp = fn _ => "<the invocation whose implications are assumed>"}

fun fact_reading environment ctxt =
  case Context.Data.get current_reading ctxt of
      SOME (current, reading) =>
        if Portable.pointer_eq (current, environment) then reading
        else FactRules
    | NONE => FactRules

fun with_invocation_fact_env_using ownership insert create_environment charge
    {iff_prefix,extra_markers,consumer}
    body base_cs simpset =
  with_invocation_fact_env_raw
    create_environment
    {iff_prefix=iff_prefix, extra_markers=extra_markers}
    (fn cs => fn ss => fn controls => fn environment =>
      let
        fun declare how =
          declare_invocation_facts_with_charge charge
            consumer how environment cs
        fun search search_cs = body search_cs ss controls environment
        val (rules_cs, assumed) = declare FactRules
        val first = Tactical.THEN (insert assumed, search rules_cs)
        fun rewriting () =
          case (simpset, ss) of
              (SOME {steps, ...}, SOME current) =>
                typeReach.index
                  (List.concat
                    (map (typeReach.rewrite_steps o clasetFacts.source)
                       (List.filter (not o assumed_only)
                          (clasetFacts.facts environment)))) ::
                steps current
            | _ => []
        (* The copies are the assumptions that [insert] adds. *)
        fun assuming (goal as (given, _)) ctxt =
          let
            val (premises_cs, assumed) = declare FactPremises
            fun continue (inserted as (assumptions, _)) ctxt =
              let
                val copies =
                  List.take (assumptions, length assumptions - length given)
                val (how, search_cs) =
                  if (consumer = TableauFacts orelse isSome simpset) andalso
                     reaches_other_types environment premises_cs rewriting
                       copies goal
                  then
                    (FactPremisesAndRules, #1 (declare FactPremisesAndRules))
                  else (FactPremises, premises_cs)
              in
                search search_cs inserted
                  (Context.Data.update current_reading
                     (K (SOME (environment, how))) ctxt)
              end
          in
            Tactical.THEN (insert assumed, continue) goal ctxt
          end
      in
        (* Every fact assumed: no implication became a rule, and the
           second reading would be the first. *)
        if length assumed = length (clasetFacts.facts environment) then
          first
        else
          closing_retry ownership first (fn _ => SOME assuming)
      end)
    base_cs simpset

fun with_invocation_fact_env options body base_cs simpset =
  with_invocation_fact_env_using {own_budget = NONE} INSERT_FACTS_TAC
    clasetFacts.create (fn _ => ())
    options body base_cs simpset

fun with_invocation_fact_env_budgeted {own_budget} budget options body
      base_cs simpset =
  with_invocation_fact_env_using
    {own_budget = if own_budget then SOME budget else NONE}
    (INSERT_FACTS_TAC_BUDGETED budget)
    (clasetFacts.create_with_charge (searchBudget.charge budget))
    (searchBudget.charge budget)
    options body base_cs simpset

fun no_extra_markers theorems cs = (cs, theorems)

end
