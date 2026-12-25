structure typeReach :> typeReach =
struct

open HolKernel boolLib

type name = string * string
type constant = name * term
type step =
  {consumed : constant list, added : constant list Portable.HOLSusp.susp}

val compare_names : name * name -> order =
  Lib.pair_compare (String.compare, String.compare)

datatype steps =
  Steps of
    {always : step list, applying_to : (name, step list) Redblackmap.dict}

datatype met = Anywhere | At of hol_type HOLset.set
type sites = (name, met) Redblackmap.dict

fun name_of constant =
  let val {Name, Thy, ...} = dest_thy_const constant in (Name, Thy) end

val logical =
  HOLset.addList (HOLset.empty compare_names,
    map name_of
      [boolSyntax.universal, boolSyntax.existential, boolSyntax.exists1,
       boolSyntax.equality, boolSyntax.conjunction, boolSyntax.disjunction,
       boolSyntax.implication, boolSyntax.negation, boolSyntax.T,
       boolSyntax.F])

fun constants_of terms =
  HOLset.foldl
    (fn (atom, constants) =>
      if is_const atom then
        let val name = name_of atom
        in
          if HOLset.member (logical, name) then constants
          else (name, atom) :: constants
        end
      else constants)
    [] (Term.all_atomsl terms Term.empty_tmset)

(* A constant the consumed part has at the same type is there already. *)
fun step (consumed, added) : step =
  let val before_it = constants_of consumed
  in
    {consumed = before_it,
     added = Portable.HOLSusp.delay (fn () =>
       List.filter
         (fn (_, constant) =>
           not (List.exists (aconv constant o #2) before_it))
         (constants_of added))}
  end

fun premises_and_conclusion term =
  let
    fun strip premises term =
      let val body = snd (strip_forall term)
      in
        case Lib.total boolSyntax.dest_imp_only body of
            SOME (premise, rest) => strip (premise :: premises) rest
          | NONE => (List.rev premises, body)
      end
  in
    strip [] term
  end

fun rule_step kind theorem =
  let
    val (premises, conclusion) = premises_and_conclusion (concl theorem)
  in
    case (kind, premises) of
        (clasetRules.Intro, _) => step ([conclusion], premises)
      | (clasetRules.Elim, major :: minor) => step ([major], minor)
      | (clasetRules.Dest, major :: minor) =>
          step ([major], conclusion :: minor)
      | _ => step ([], conclusion :: premises)
  end

fun rewrite_steps theorem =
  let
    fun steps conditions term =
      let val (premises, body) = premises_and_conclusion term
          val conditions = premises @ conditions
      in
        case Lib.total dest_conj body of
            SOME (left, right) =>
              steps conditions left @ steps conditions right
          | NONE =>
              (case Lib.total dest_eq body of
                   SOME (left, right) =>
                     [step ([left], right :: conditions)]
                 | NONE => [step ([body], conditions)])
      end
  in
    steps [] (concl theorem)
  end

fun steps_applying_to name (Steps {applying_to, ...}) =
  Option.getOpt (Redblackmap.peek (applying_to, name), [])

fun index steps =
  let
    fun add (step : step, Steps {always, applying_to}) =
      case #consumed step of
          [] => Steps {always = step :: always, applying_to = applying_to}
        | consumed =>
            Steps
              {always = always,
               applying_to =
                 List.foldl
                   (fn ((name, _), table) =>
                     Redblackmap.insert
                       (table, name,
                        step :: Option.getOpt
                                  (Redblackmap.peek (table, name), [])))
                   applying_to consumed}
  in
    List.foldl add
      (Steps {always = [], applying_to = Redblackmap.mkDict compare_names})
      steps
  end

fun type_size ty =
  if is_vartype ty then 1
  else List.foldl (fn (arg, size) => type_size arg + size) 1
         (#Args (dest_thy_type ty))

(* The sites with one more, or NONE if it was among them. *)
fun add_site sites (name, met) =
  case (Redblackmap.peek (sites, name), met) of
      (SOME Anywhere, _) => NONE
    | (_, NONE) => SOME (Redblackmap.insert (sites, name, Anywhere))
    | (SOME (At types), SOME ty) =>
        if HOLset.member (types, ty) then NONE
        else
          SOME (Redblackmap.insert (sites, name, At (HOLset.add (types, ty))))
    | (NONE, SOME ty) =>
        SOME (Redblackmap.insert
                (sites, name, At (HOLset.add (HOLset.empty Type.compare, ty))))

fun sites indexes formulas copies =
  let
    val known =
      List.foldl (fn (term, seen) => Lib.union (type_vars_in_term term) seen)
        [] formulas
    fun closed (_, constant) =
      null (Lib.set_diff (type_vars (type_of constant)) known)
    val given =
      constants_of formulas @ List.filter closed (constants_of copies)
    val largest =
      List.foldl (fn ((_, constant), size) =>
                    Int.max (type_size (type_of constant), size)) 0 given
    (* The types [added] has where [consumed] is at one of its sites. *)
    fun instances sites added (name, consumed) =
      case Redblackmap.peek (sites, name) of
          SOME (At types) =>
            List.mapPartial
              (fn ty =>
                Option.map
                  (fn bindings =>
                    if List.all
                         (fn {residue, redex = _} =>
                           type_size residue <= largest)
                         bindings
                    then SOME (type_subst bindings (type_of added))
                    else NONE)
                  (Lib.total (match_type (type_of consumed)) ty))
              (HOLset.listItems types)
        | _ => [NONE]
    fun reached sites (name, _) = isSome (Redblackmap.peek (sites, name))
    fun take ({consumed, added} : step, state as (sites, _)) =
      if not (List.all (reached sites) consumed) then state
      else
        List.foldl
          (fn ((name, constant), state as (sites, _)) =>
            let
              val variables = type_vars (type_of constant)
              fun fixes (_, other) =
                null (Lib.set_diff variables (type_vars (type_of other)))
              val types =
                if null variables then [SOME (type_of constant)]
                else
                  case List.find fixes consumed of
                      SOME other => instances sites constant other
                    | NONE => [NONE]
            in
              List.foldl (fn (ty, state) => meet (name, ty) state) state types
            end)
          state (Portable.HOLSusp.force added)
    and meet (site as (name, _)) (sites, changed) =
      case add_site sites site of
          NONE => (sites, changed)
        | SOME more => (more, name :: changed)
    fun close (sites, []) = sites
      | close (sites, name :: changed) =
          close
            (List.foldl take (sites, changed)
               (List.concat (map (steps_applying_to name) indexes)))
    val start =
      List.foldl
        (fn ((name, constant), state) =>
          meet (name, SOME (type_of constant)) state)
        (Redblackmap.mkDict compare_names, []) given
  in
    close
      (List.foldl take start
         (List.concat (map (fn Steps {always, ...} => always) indexes)))
  end

fun met_elsewhere sites fixed copies statement =
  let
    fun loose ty = Lib.set_diff (type_vars ty) fixed
    val constants =
      List.filter (not o null o loose o type_of o #2)
        (constants_of [statement])
    val instances =
      List.mapPartial
        (Option.map #2 o Lib.total (Term.match_term statement)) copies
    fun covered constant ty =
      List.exists
        (fn bindings =>
          Type.compare (type_subst bindings (type_of constant), ty) = EQUAL)
        instances
    fun elsewhere (name, constant) =
      case Redblackmap.peek (sites, name) of
          NONE => false
        | SOME Anywhere => true
        | SOME (At types) =>
            List.exists
              (fn ty =>
                Lib.can (match_type (type_of constant)) ty andalso
                not (covered constant ty))
              (HOLset.listItems types)
    val named = Lib.U (map (loose o type_of o #2) constants)
  in
    List.exists (fn ty => not (Lib.mem ty named))
      (Lib.set_diff (type_vars_in_term statement) fixed) orelse
    List.exists elsewhere constants
  end

end
