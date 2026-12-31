structure clasetMeta :> clasetMeta =
struct

structure ThreadLocal = memoUtil.Local

open HolKernel

type meta = term
type tymeta = hol_type

(* Metavariables are compared by name throughout a search, and every
   comparison reads through the shared prefix first, so it is short. *)
val meta_prefix = "%%meta"
val tymeta_prefix = "'claset_tymeta_"

fun marked prefix name = String.isPrefix prefix name

fun is_meta tm =
  is_var tm andalso marked meta_prefix (fst (dest_var tm))

fun is_tymeta ty =
  is_vartype ty andalso marked tymeta_prefix (dest_vartype ty)

fun meta_name tm =
  if is_var tm then
    let val (name, _) = dest_var tm
    in if marked meta_prefix name then SOME name else NONE
    end
  else NONE

fun tymeta_name ty =
  if is_tymeta ty then SOME (dest_vartype ty) else NONE

(* The tables are keyed by variable names, nearly all of them generated:
   a prefix every one shares and a counter.  Comparing lengths and then
   characters from the end decides on the counter, where a lexicographic
   comparison reads the whole prefix first.  The tables need only some
   total order. *)
fun string_compare (left : string, right) =
  if Portable.pointer_eq (left, right) then EQUAL
  else case Int.compare (size left, size right) of
      EQUAL =>
        let
          fun from index =
            if index < 0 then EQUAL
            else
              case Char.compare
                     (String.sub (left, index), String.sub (right, index)) of
                  EQUAL => from (index - 1)
                | order => order
        in
          from (size left - 1)
        end
    | order => order

(* Metavariables come first and are ordered by name, so the two spellings a
   type binding gives one metavariable compare equal; everything else keeps
   [Term.compare].  Discriminating on being a metavariable before comparing
   keeps the whole thing a total order on terms. *)
fun meta_compare (left, right) =
  case (meta_name left, meta_name right) of
      (SOME left_name, SOME right_name) =>
        string_compare (left_name, right_name)
    | (SOME _, NONE) => LESS
    | (NONE, SOME _) => GREATER
    | (NONE, NONE) => Term.compare (left, right)

(* The equality [meta_compare] induces, for the list-shaped metavariable
   collections that do not warrant a set: two spellings of one metavariable
   are the same metavariable, and a non-metavariable is never equal to
   anything. *)
fun same_meta left right =
  case (meta_name left, meta_name right) of
      (SOME left_name, SOME right_name) => left_name = right_name
    | _ => false

fun same_tymeta left right =
  case (tymeta_name left, tymeta_name right) of
      (SOME left_name, SOME right_name) => left_name = right_name
    | _ => false

fun numbered term =
  let
    fun name prefix index = prefix ^ Int.toString index
    val types =
      Lib.mapi
        (fn index => fn ty => ty |-> mk_vartype (name tymeta_prefix index))
        (List.filter is_tymeta (type_vars_in_term term))
    val term = if null types then term else Term.inst types term
    fun number index meta =
      meta |-> mk_var (name meta_prefix index, type_of meta)
    val metas = List.filter is_meta (free_vars term)
  in
    (Term.subst (Lib.mapi number metas) term, metas)
  end

(* [occurring] is every variable that stands in a binding's residue.
   Expansion only substitutes one residue into another, so no variable
   outside it can appear in any normalized residue, and registering an
   eigenvariable the set does not hold cannot invalidate a binding.  This
   spares [register_eigen] normalizing every binding in the store at
   every eigenvariable introduction, which is quadratic in the bindings a
   branch has made. *)

(* What a term holds free once the bindings are read: its unbound
   metavariables by name, the other variables, which of those metavariables
   are applied, and whether a binding has made a redex, so that a
   normalization might lose a variable. *)
type reach =
  {metas : (string, meta) Redblackmap.dict,
   others : term HOLset.set,
   applied : string Redblackset.set,
   reduces : bool}

(* What a store has found out about a binding.  [written] is the residue with
   every binding substituted, and the type metavariables it holds; it is
   made only where the term is asked for, since bindings that mention one
   another twice make a term exponential in their number.  All of it is true
   under further bindings too, but for the metavariables they bind, so a
   store starts with what the one it extends has found.  The next term is
   written from [source]: from the last one where that is [linear], holding
   each of its metavariables once, so that a binding goes in at one place,
   and otherwise from the residue. *)
type written = {term : term, types : tymeta list, linear : bool}
type expansion =
  {reach : reach,
   source : term,
   linear : bool,
   written : written option}

type store =
  {allows : (string, term list) Redblackmap.dict,
   eigens : (string, term list) Redblackmap.dict,
   metas : (string, meta) Redblackmap.dict,
   tm_bindings : (string, term) Redblackmap.dict,
   tymetas : (string, tymeta) Redblackmap.dict,
   ty_bindings :
     (string, tymeta * hol_type) Redblackmap.dict,
   occurring : string Redblackset.set,
   known : (string, expansion) Redblackmap.dict ref}

val empty =
  {allows = Redblackmap.mkDict string_compare,
   eigens = Redblackmap.mkDict string_compare,
   metas = Redblackmap.mkDict string_compare,
   tm_bindings = Redblackmap.mkDict string_compare,
   tymetas = Redblackmap.mkDict string_compare,
   ty_bindings = Redblackmap.mkDict string_compare,
   occurring = Redblackset.empty string_compare,
   known = ref (Redblackmap.mkDict string_compare)}

fun shares_bindings (left : store) (right : store) =
  Portable.pointer_eq (#tm_bindings left, #tm_bindings right) andalso
  Portable.pointer_eq (#ty_bindings left, #ty_bindings right)

(* Siblings share the tables they inherit from their common store. *)
fun combine merge (left, right) =
  if Portable.pointer_eq (left, right) orelse Redblackmap.isEmpty right
  then left
  else if Redblackmap.isEmpty left then right
  else Redblackmap.unionWithi merge (left, right)

fun merge_table table equal =
  combine (fn (key, value1, value2) =>
    if equal value1 value2 then value1
    else
      raise mk_HOL_ERR "clasetMeta" "absorb"
        ("conflicting " ^ table ^ " entry for key " ^ key))

(* The name indexes a set of typed variables, not a single assignment.
   Independent goals can each introduce a parameter named [x]. *)
fun merge_eigens (_, left, right) =
  if Portable.pointer_eq (left, right) orelse Lib.list_eq aconv left right
  then left
  else
    HOLset.listItems
      (HOLset.addList (HOLset.addList (Term.empty_varset, left), right))

fun absorb {base, extensions} =
  let
    fun merge (extension : store, store : store) =
      if Portable.pointer_eq (store, extension) then store
      else
        {allows =
           merge_table "allow-set" (Lib.list_eq aconv)
             (#allows store, #allows extension),
         eigens =
           combine merge_eigens (#eigens store, #eigens extension),
         metas =
           merge_table "term metavariable" aconv
             (#metas store, #metas extension),
         tm_bindings =
           merge_table "term binding" aconv
             (#tm_bindings store, #tm_bindings extension),
         tymetas =
           merge_table "type metavariable" (Lib.curry op =)
             (#tymetas store, #tymetas extension),
         ty_bindings =
           merge_table "type binding" (Lib.curry op =)
             (#ty_bindings store, #ty_bindings extension),
         occurring =
           if Portable.pointer_eq (#occurring store, #occurring extension)
           then #occurring store
           else Redblackset.union (#occurring store, #occurring extension),
         known = ref (!(#known store))}
  in
    List.foldl merge base extensions
  end

(* The names are counted here rather than taken from genvar, whose
   names carry a second prefix and whose counter is synchronised on
   every name.  The prefix keeps them apart from every name a goal can
   hold, and the count from one another.  Searches run on several
   threads at once, so each thread counts within a block of numbers of
   its own, and only taking a new block is synchronised. *)
local
  val block_size = 4096
  val next_block = Portable.make_counter {init = 1, inc = block_size}
  val block : {next : int ref, last : int} ThreadLocal.t =
    ThreadLocal.new ()
  fun new_block () =
    let
      val first = next_block ()
      val made = {next = ref first, last = first + block_size}
    in
      ThreadLocal.set (block, made);
      made
    end
  fun next_number () =
    let
      val {next, last} =
        case ThreadLocal.get block of
            SOME (made as {next, last}) =>
              if !next < last then made else new_block ()
          | NONE => new_block ()
      val number = !next
    in
      next := number + 1;
      number
    end
in
  fun fresh_meta ty =
    mk_var (meta_prefix ^ Int.toString (next_number ()), ty)
end

fun fresh_tymeta () =
  let
    val generated = dest_vartype (gen_tyvar ())
    val suffix =
      String.implode (List.filter Char.isDigit (String.explode generated))
  in
    mk_vartype (tymeta_prefix ^ suffix)
  end

fun new_meta {allow, ty} (store : store) =
  let
    fun add_eigen (eigen, eigens) =
      let
        val name = #1 (dest_var eigen)
        val bucket =
          case Redblackmap.peek (eigens, name) of
              NONE => []
            | SOME entries => entries
      in
        if boolSyntax.tmem eigen bucket then eigens
        else Redblackmap.insert (eigens, name, eigen :: bucket)
      end

    val m = fresh_meta ty
    val name = valOf (meta_name m)
    val allows = Redblackmap.insert (#allows store, name, allow)
    val eigens = List.foldl add_eigen (#eigens store) allow
    val metas = Redblackmap.insert (#metas store, name, m)
  in
    (m,
     {allows = allows,
      eigens = eigens,
      metas = metas,
      tm_bindings = #tm_bindings store,
      tymetas = #tymetas store,
      ty_bindings = #ty_bindings store,
      occurring = #occurring store,
      known = #known store})
  end

fun new_tymeta (store : store) =
  let
    val ty = fresh_tymeta ()
    val name = valOf (tymeta_name ty)
    val tymetas = Redblackmap.insert (#tymetas store, name, ty)
  in
    (ty,
     {allows = #allows store,
      eigens = #eigens store,
      metas = #metas store,
      tm_bindings = #tm_bindings store,
      tymetas = tymetas,
      ty_bindings = #ty_bindings store,
      occurring = #occurring store,
      known = #known store})
  end

fun type_residue (store : store) meta =
  Option.map (#2 : tymeta * hol_type -> hol_type)
    (Option.mapPartial (fn name => Redblackmap.peek (#ty_bindings store, name))
      (tymeta_name meta))

fun binding normalize store ty =
  Option.map (fn residue => ty |-> normalize residue) (type_residue store ty)

val function_id = #Tyop (Type.dest_thy_typeid (Type.bool --> Type.bool))

(* Rebuild only changed paths. The current declaration of a type name
   need not be the one in the input: on a retired operator let kernel
   substitution keep the identity rather than resolving its name. *)
fun norm_ty (store : store) ty =
  let
    exception Retired
    fun rebuild id args =
      case args of
          [dom, ran] =>
            if id = function_id then dom --> ran else named id args
        | _ => named id args
    and named id args =
      let
        val result = Type.mk_thy_type
          {Thy = KernelSig.seg_of id, Tyop = KernelSig.name_of id,
           Args = args} handle HOL_ERR _ => raise Retired
      in
        if #Tyop (Type.dest_thy_typeid result) = id then result
        else raise Retired
      end
    (* Stay in kernel substitution through the residues too. Otherwise
       a retired operator at the end of an alias chain makes each link
       retry the same traversal from there. *)
    fun recurse retired current =
      if is_vartype current then
        case type_residue store current of
            NONE => current
          | SOME residue => recurse retired residue
      else if retired then
        let
          fun collect (arg, subst) =
            if not (is_vartype arg) then
              List.foldl collect subst (#Args (Type.dest_thy_typeid arg))
            else if not (is_tymeta arg) orelse
                    List.exists (fn {redex, ...} => redex = arg) subst
            then subst
            else
              case binding (recurse true) store arg of
                  NONE => subst
                | SOME entry => entry :: subst
        in Type.type_subst (collect (current, [])) current end
      else
        let
          val {Tyop, Args, ...} = Type.dest_thy_typeid current
          fun normalize arg =
            let val value = recurse false arg
            in
              if Portable.pointer_eq (value, arg) then Lib.SAME
              else Lib.DIFF value
            end
        in
          case Lib.delta_map normalize Args of
              Lib.SAME => current
            | Lib.DIFF args => rebuild Tyop args
        end
  in
    if Redblackmap.numItems (#ty_bindings store) = 0 then ty
    else recurse false ty handle Retired => recurse true ty
  end

fun type_binding store = binding (norm_ty store) store

val norm_type = norm_ty

fun registered_meta (store : store) name tm =
  case Redblackmap.peek (#metas store, name) of
      NONE => NONE
    | entry as SOME registered =>
        if norm_ty store (type_of tm) = norm_ty store (type_of registered)
        then entry
        else NONE

fun owns_named_meta store name tm =
  Option.isSome (registered_meta store name tm)

fun owned_tymeta (store : store) ty =
  case tymeta_name ty of
    NONE => false
  | SOME name => Redblackmap.inDomain (#tymetas store, name)

(* A replay store retains fresh variables from earlier proof steps.  Most
   terms mention only the few type variables created by their own step, so
   rebuilding a substitution for the complete historical store on every
   walk makes long proofs quadratic in dead bindings.  Instantiate exactly
   the type variables reachable from the term instead. *)
fun inst_types (store : store) tm =
  if Redblackmap.numItems (#ty_bindings store) = 0 then tm
  else
    Term.inst (List.mapPartial (type_binding store) (type_vars_in_term tm)) tm

fun walk_with (store : store) instantiate tm =
  let
    fun recurse current =
      let
        val current' = instantiate current
      in
        case meta_name current' of
          SOME name =>
            (case Redblackmap.peek (#tm_bindings store, name) of
               SOME residue =>
                 if owns_named_meta store name current' then recurse residue
                 else current'
             | NONE => current')
        | NONE => current'
      end
  in
    recurse tm
  end

fun walk store tm = walk_with store (inst_types store) tm

(* Goal shapes keep abstractions that matching may contract. In either
   case preserve unchanged subterms and inspect only applications and
   abstractions, without unpacking the constants at their leaves. *)
fun normalize contract current =
  if is_comb current then
    let
      val (f, x) = dest_comb current
      val f' = normalize contract f
      val x' = normalize contract x
      val combined =
        if Portable.pointer_eq (f, f') andalso Portable.pointer_eq (x, x')
        then current else mk_comb (f', x')
    in
      if is_abs f' then normalize contract (beta_conv combined)
      else combined
    end
  else if is_abs current then
    let
      val (v, body) = dest_abs current
      val body' = normalize contract body
    in
      contract (if Portable.pointer_eq (body, body') then current
                else mk_abs (v, body'))
    end
  else current

val beta_eta_normalize =
  normalize (fn abs => Term.eta_conv abs handle HOL_ERR _ => abs)

(* Most metavariables a term holds are unbound, and the binding table
   answers that alone: the registration, which compares normalized
   types, is asked only of a bound one. *)
fun ordinary_binding (store : store) variable =
  case meta_name variable of
      NONE => NONE
    | SOME name =>
        (case Redblackmap.peek (#tm_bindings store, name) of
             NONE => NONE
           | SOME residue =>
               case registered_meta store name variable of
                   NONE => NONE
                 | SOME redex => SOME (name, redex, residue))

fun set_known (store : store) name expansion =
  let val known = #known store
  in known := Redblackmap.insert (!known, name, expansion) end

val no_metas : (string, meta) Redblackmap.dict =
  Redblackmap.mkDict string_compare
val no_names = Redblackset.empty string_compare

(* What [tm] holds as it stands, and whether it holds each of its
   metavariables once. *)
fun own_reach tm =
  let
    fun add (variable, (metas, others)) =
      case meta_name variable of
          SOME name => (Redblackmap.insert (metas, name, variable), others)
        | NONE => (metas, HOLset.add (others, variable))
    fun visit (tm, found) =
      if is_comb tm then
        let
          val (operator, operand) = dest_comb tm
          val (places, applied, redex) =
            visit (operator, visit (operand, found))
        in
          (places,
           case meta_name operator of
               SOME name => Redblackset.add (applied, name)
             | NONE => applied,
           redex orelse is_abs operator)
        end
      else if is_abs tm then visit (#2 (dest_abs tm), found)
      else if is_meta tm then (#1 found + 1, #2 found, #3 found)
      else found
    val (metas, others) =
      List.foldl add (no_metas, empty_tmset) (free_vars tm)
    val (places, applied, reduces) = visit (tm, (0, no_names, false))
  in
    ({metas = metas, others = others, applied = applied, reduces = reduces},
     places = Redblackmap.numItems metas)
  end

fun still_unbound ({tm_bindings, ...} : store) metas =
  not (Redblackmap.existsi
         (fn (name, _ : meta) => Redblackmap.inDomain (tm_bindings, name))
         metas)

(* [reach] with the bindings of its metavariables read. *)
fun read_reach store (reach as {metas, others, applied, reduces} : reach) =
  if still_unbound store metas then reach
  else
    let
      fun read (name, meta, found : reach) =
        case ordinary_binding store meta of
            NONE =>
              {metas = Redblackmap.insert (#metas found, name, meta),
               others = #others found,
               applied =
                 if Redblackset.member (applied, name)
                 then Redblackset.add (#applied found, name)
                 else #applied found,
               reduces = #reduces found}
          | SOME (_, _, residue) =>
              let
                val reached = #reach (expansion_of store name residue)
              in
                {metas =
                   Redblackmap.foldl
                     (fn (name, meta, metas) =>
                        Redblackmap.insert (metas, name, meta))
                     (#metas found) (#metas reached),
                 others = HOLset.union (#others found, #others reached),
                 applied =
                   Redblackset.union (#applied found, #applied reached),
                 reduces =
                   #reduces found orelse #reduces reached orelse
                   Redblackset.member (applied, name)}
              end
    in
      Redblackmap.foldl read
        {metas = no_metas, others = others, applied = no_names,
         reduces = reduces}
        metas
    end

and expansion_of (store : store) name residue : expansion =
  let
    fun renewed ({reach, source, linear, written} : expansion) =
      let
        val (source, linear) =
          case written of
              SOME {term, linear = true, ...} => (term, true)
            | _ => (source, linear)
        val expansion =
          {reach = read_reach store reach, source = source, linear = linear,
           written = NONE}
        val _ = set_known store name expansion
      in
        expansion
      end
  in
    case Redblackmap.peek (!(#known store), name) of
        SOME expansion =>
          if still_unbound store (#metas (#reach expansion)) then expansion
          else renewed expansion
      | NONE =>
          let val (reach, linear) = own_reach residue
          in
            renewed
              {reach = reach, source = residue, linear = linear,
               written = NONE}
          end
  end

fun open_types ({ty_bindings, ...} : store) types =
  not (List.exists
         (fn ty =>
            Redblackmap.inDomain (ty_bindings, valOf (tymeta_name ty)))
         types)

(* A binding's residue with every binding substituted, and the type
   metavariables it holds.  Substituting a dependency into the whole residue
   is essential: [Term.subst] alpha-variants enclosing binders when
   necessary, whereas a recursive walk that replaces a node below a binder
   can capture the dependency's free variables. *)
fun written_out store name residue =
  let
    val {reach, source, linear, written} = expansion_of store name residue
    fun write () =
      let
        val source' = inst_types store source
        val own_types =
          if Redblackmap.isEmpty (#tymetas store) then []
          else List.filter is_tymeta (type_vars_in_term source')
        (* [linear] still holds where no two bindings read bring in the same
           metavariable: [places] counts them with their repetitions. *)
        fun read (variable, found as (substitution, types, linear, places)) =
          case ordinary_binding store variable of
              NONE =>
                if is_meta variable
                then (substitution, types, linear, places + 1)
                else found
            | SOME (name, _, residue) =>
                let
                  val dependency = written_out store name residue
                  val {metas, ...} = #reach (expansion_of store name residue)
                in
                  ((variable |-> #term dependency) :: substitution,
                   Lib.op_union same_tymeta (#types dependency) types,
                   linear andalso #linear dependency,
                   places + Redblackmap.numItems metas)
                end
        val (substitution, types, linear', places) =
          List.foldl read ([], own_types, linear, 0) (free_vars source')
        val result =
          {term = Term.subst substitution source', types = types,
           linear =
             linear' andalso places = Redblackmap.numItems (#metas reach)}
        val _ =
          set_known store name
            {reach = reach, source = source, linear = linear,
             written = SOME result}
      in
        result
      end
  in
    case written of
        SOME result =>
          if open_types store (#types result) then result else write ()
      | NONE => write ()
  end

(* Whether a variable named as a metavariable the store binds occurs in
   [tm], free or bound.  Without one the expansion below finds no
   binding to substitute, and gathering the free variables to look for
   them is most of what it would do: the engines instantiate the same
   goal terms at every step, and most of them hold no bound
   metavariable. *)
fun mentions wanted tm =
  let
    fun recurse tm =
      if is_var tm then
        let val name = #1 (dest_var tm)
        in marked meta_prefix name andalso wanted name end
      else if is_comb tm then
        let val (rator, rand) = dest_comb tm
        in recurse rator orelse recurse rand end
      else if is_abs tm then recurse (#2 (dest_abs tm))
      else false
  in
    recurse tm
  end

val mentions_meta = mentions (K true)

fun mentions_bound_meta ({tm_bindings, ...} : store) =
  mentions (fn name => Redblackmap.inDomain (tm_bindings, name))

fun mentions_any metas =
  let
    val names =
      HOLset.addList
        (HOLset.empty String.compare, List.mapPartial meta_name metas)
  in
    mentions (fn name => HOLset.member (names, name))
  end

fun unbound (store : store) tm =
  Redblackmap.numItems (#tm_bindings store) = 0 orelse
  not (mentions_bound_meta store tm)

(* The binding of a variable of a term whose types are instantiated. *)
fun expanded store variable =
  case ordinary_binding store variable of
      NONE => NONE
    | SOME (name, _, residue) =>
        SOME (variable |-> #term (written_out store name residue))

fun instantiate store tm =
  let val instantiated = inst_types store tm
  in
    if unbound store tm then instantiated
    else
      Term.subst (List.mapPartial (expanded store) (free_vars instantiated))
        instantiated
  end

fun norm_beta store tm = normalize I (instantiate store tm)

fun norm store tm = beta_eta_normalize (instantiate store tm)

fun insert_meta store (m, metas) =
  case meta_name m of
    SOME name =>
      if owns_named_meta store name m then Redblackmap.insert (metas, name, m)
      else metas
  | NONE => metas

fun collect_metas store variables =
  Redblackmap.listItems' (List.foldl (insert_meta store)
    (Redblackmap.mkDict string_compare) variables)

fun term_meta_count (store : store) = Redblackmap.numItems (#metas store)

fun has_term_metas store = term_meta_count store <> 0

fun metas_of_normalized store tm =
  if has_term_metas store then collect_metas store (free_vars tm) else []

(* Type substitution and reduction cannot introduce a free term
   metavariable. Even when the store is large, most assumptions have
   none. Where all are unbound we need only instantiate their types
   before reduction, not look for term bindings again. *)
fun metas_of store tm =
  if not (has_term_metas store) orelse not (mentions_meta tm) then []
  else if unbound store tm then
    metas_of_normalized store (beta_eta_normalize (inst_types store tm))
  else
    let val {metas, reduces, ...} = read_reach store (#1 (own_reach tm))
    in
      if reduces then metas_of_normalized store (norm store tm)
      else
        collect_metas store
          (map (inst_types store o #2) (Redblackmap.listItems metas))
    end

fun occurs_unbound store tm = not (null (metas_of store tm))

fun same_var left right = aconv left right

fun is_eigen (store : store) variable =
  if not (is_var variable) then false
  else
    case Redblackmap.peek (#eigens store, #1 (dest_var variable)) of
        NONE => false
      | SOME entries =>
          let val normalized = inst_types store variable
          in
            List.exists
              (same_var normalized o inst_types store) entries
          end

fun allow_holds store allow normalized =
  List.exists (same_var normalized o inst_types store) allow

fun eigen_allowed store allow variable =
  not (is_eigen store variable) orelse
  allow_holds store allow (inst_types store variable)

fun allowance (store : store) name =
  valOf (Redblackmap.peek (#allows store, name))

fun normalized_allowed store name normalized =
  List.all (eigen_allowed store (allowance store name)) (free_vars normalized)

fun term_allowed store name term =
  normalized_allowed store name (norm store term)

fun admits store meta term = term_allowed store (valOf (meta_name meta)) term

fun allowed store meta = allowance store (valOf (meta_name meta))

fun respect_allows store bindings =
  let
    fun respected (name, residue) =
      let
        val {others, reduces, ...} =
          #reach (expansion_of store name residue)
        val allowed = eigen_allowed store (allowance store name)
      in
        not (Option.isSome (HOLset.find (not o allowed) others)) orelse
        reduces andalso term_allowed store name residue
      end
  in
    List.all respected bindings
  end

fun may_be (store : store) meta eigen =
  let
    val sought = valOf (meta_name meta)
    fun lacks_meta name residue =
      let
        val {metas, reduces, ...} = #reach (expansion_of store name residue)
      in
        not (Redblackmap.inDomain (metas, sought)) orelse
        reduces andalso
        not (List.exists (same_meta meta) (free_vars (norm store residue)))
      end
    fun permits (name, residue) =
      lacks_meta name residue orelse
      term_allowed store name eigen
  in
    admits store meta eigen andalso
    (not (Redblackset.member (#occurring store, sought)) orelse
     List.all permits (Redblackmap.listItems (#tm_bindings store)))
  end

fun register_eigen eigen (store : store) =
  if not (is_var eigen) orelse is_meta eigen
  then NONE
  else
    let
      val name = #1 (dest_var eigen)
      val bucket =
        case Redblackmap.peek (#eigens store, name) of
            NONE => []
          | SOME entries => entries
    in
      if boolSyntax.tmem eigen bucket then NONE
      else
        let
          val candidate =
            {allows = #allows store,
             eigens =
               Redblackmap.insert (#eigens store, name, eigen :: bucket),
             metas = #metas store,
             tm_bindings = #tm_bindings store,
             tymetas = #tymetas store,
             ty_bindings = #ty_bindings store,
             occurring = #occurring store,
             known = #known store}
          (* No residue can normalize to a term mentioning a variable no
             residue holds, so a name outside [occurring] leaves every
             binding's allow-set exactly as it was. *)
          val permitted =
            not (Redblackset.member (#occurring candidate, name)) orelse
            respect_allows candidate
              (Redblackmap.listItems (#tm_bindings candidate))
        in
          if permitted then SOME candidate else NONE
        end
    end

fun open_name (store : store) m =
  case meta_name m of
      NONE => NONE
    | SOME name =>
        if owns_named_meta store name m andalso
           not (Redblackmap.inDomain (#tm_bindings store, name))
        then SOME name else NONE

fun is_open_meta store m = Option.isSome (open_name store m)

fun bind (m, tm) (store : store) =
  case open_name store m of
      NONE => NONE
    | SOME name =>
        let
          val residue = norm store tm
          val variables = free_vars residue
          fun valid_variable variable =
            case meta_name variable of
                NONE => true
              | SOME other =>
                  other <> name andalso owns_named_meta store other variable
          val same_type =
            norm_ty store (type_of m) = norm_ty store (type_of residue)
        in
          if not (List.all valid_variable variables) orelse
             not same_type orelse
             not (List.all
               (fn ty => not (is_tymeta ty) orelse owned_tymeta store ty)
               (type_vars_in_term residue))
          then NONE
          else
            let
              val candidate =
                {allows = #allows store,
                 eigens = #eigens store,
                 metas = #metas store,
                 tm_bindings =
                   Redblackmap.insert
                     (#tm_bindings store, name, residue),
                 tymetas = #tymetas store,
                 ty_bindings = #ty_bindings store,
                 occurring =
                   List.foldl
                     (fn (variable, known) =>
                       Redblackset.add (known, #1 (dest_var variable)))
                     (#occurring store) variables,
                 known = ref (!(#known store))}
              (* A binding's allow-set admits all its normalized residue held
                 so far, so only the eigenvariables this residue brings in
                 can break it, and only for a binding whose residue depends
                 on the metavariable: it has it, or a metavariable bound to
                 a term with it, in its own residue, so in [occurring].
                 [valid_variable] has already excluded the new binding's
                 redex from this normalized residue. *)
              val introduced = List.filter (is_eigen store) variables
              fun admits_introduced (other, _) =
                let val allow = allowance store other
                in List.all (allow_holds store allow) introduced end
              val permitted =
                List.null introduced orelse
                admits_introduced (name, residue) andalso
                (not (Redblackset.member (#occurring store, name)) orelse
                 respect_allows candidate
                   (List.filter (not o admits_introduced)
                     (Redblackmap.listItems (#tm_bindings store))))
            in
              if permitted then SOME candidate else NONE
            end
        end

fun bind_ty (tymeta, ty) (store : store) =
  case tymeta_name tymeta of
    NONE => NONE
  | SOME name =>
      if not (owned_tymeta store tymeta) orelse
         Redblackmap.inDomain (#ty_bindings store, name)
      then NONE
      else
        let
          val residue = norm_ty store ty
          val variables = type_vars residue
          val occurs = List.exists
            (fn variable => tymeta_name variable = SOME name)
            variables
          val owned = List.all
            (fn variable =>
              not (is_tymeta variable) orelse
              owned_tymeta store variable)
            variables
        in
          if occurs orelse not owned then NONE
          else
            SOME
              {allows = #allows store,
               eigens = #eigens store,
               metas = #metas store,
               tm_bindings = #tm_bindings store,
               tymetas = #tymetas store,
               ty_bindings =
                 Redblackmap.insert
                   (#ty_bindings store, name, (tymeta, residue)),
               occurring = #occurring store,
               known = ref (!(#known store))}
        end

fun ground_types (store : store) =
  let
    fun ground_one ((name, tymeta), current) =
      if Redblackmap.inDomain (#ty_bindings current, name) then current
      else valOf (bind_ty (tymeta, Type.bool) current)
  in
    List.foldl ground_one store (Redblackmap.listItems (#tymetas store))
  end

fun ground_terms (store : store) =
  let
    fun ground_one ((name, m), current) =
      if Redblackmap.inDomain (#tm_bindings current, name) then current
      else
        let
          val ty = norm_ty current (type_of m)
        in
          valOf (bind (m, boolSyntax.mk_arb ty) current)
        end
  in
    List.foldl ground_one store (Redblackmap.listItems (#metas store))
  end

fun ground store = ground_terms (ground_types store)

fun term_residue (store : store) meta =
  Option.mapPartial (fn name => Redblackmap.peek (#tm_bindings store, name))
    (meta_name meta)

fun bindings (store : store) =
  let
    fun term_binding (name, residue) =
      case Redblackmap.peek (#metas store, name) of
          SOME redex => SOME (redex, residue)
        | NONE => NONE
    fun type_binding (_, binding) = binding
  in
    {terms =
       List.mapPartial term_binding
         (Redblackmap.listItems (#tm_bindings store)),
     types =
       map type_binding
         (Redblackmap.listItems (#ty_bindings store))}
  end

fun new_term_binding (old : store) (new : store) name =
  if Redblackmap.inDomain (#tm_bindings old, name) then NONE
  else Redblackmap.peek (#metas new, name)

fun binding_count (store : store) =
  Redblackmap.numItems (#tm_bindings store) +
  Redblackmap.numItems (#ty_bindings store)

fun new_bindings old new =
  let
    fun add_term (name, _, terms) =
      case new_term_binding old new name of
          NONE => terms
        | SOME meta => meta :: terms
    fun add_type (name, (tymeta, _), types) =
      if Redblackmap.inDomain (#ty_bindings old, name) then types
      else tymeta :: types
    fun added select add =
      if Portable.pointer_eq (select old, select new) then []
      else Redblackmap.foldr add [] (select new)
  in
    {terms = added #tm_bindings add_term, types = added #ty_bindings add_type}
  end

fun exists_new_binding {term, ty} old new =
  let
    fun exists_added select predicate =
      not (Portable.pointer_eq (select old, select new)) andalso
      Redblackmap.existsi predicate (select new)
  in
    exists_added #tm_bindings
      (fn (name, _) =>
        case new_term_binding old new name of
            NONE => false
          | SOME meta => term meta)
    orelse
    exists_added #ty_bindings
      (fn (name, (tymeta, _)) =>
        not (Redblackmap.inDomain (#ty_bindings old, name)) andalso ty tymeta)
  end

fun denies_since selected old new =
  let
    fun denied meta =
      selected meta andalso
      List.exists
        (fn eigen => may_be old meta eigen andalso not (may_be new meta eigen))
        (allowance old (valOf (meta_name meta)))
    fun held binder = metas_of new (valOf (term_residue new binder))
  in
    List.exists (List.exists denied o held) (#terms (new_bindings old new))
  end

(* A theorem's instantiation needs only the bindings of the metavariables
   and type metavariables that occur in it, each expanded through the
   bindings its residue depends on.  Instantiating with every binding of
   the store gives the same theorem, at the cost of the whole store: a
   branch's store keeps every binding its steps have made, and each rule
   application instantiates its rule. *)
fun instantiate_thm (store : store) theorem =
  let
    val terms = concl theorem :: hyp theorem
    val type_subst =
      if Redblackmap.numItems (#ty_bindings store) = 0 then []
      else List.mapPartial (type_binding store)
        (Lib.mk_set (List.concat (map type_vars_in_term terms)))
    fun term_binding variable =
      Option.map
        (fn {redex, residue} =>
          redex |-> beta_eta_normalize residue)
        (expanded store (inst_types store variable))
    val term_subst = List.mapPartial term_binding (free_varsl terms)
  in
    Drule.INST_TY_TERM (term_subst, type_subst) theorem
  end

end
