structure typeReach :> typeReach =
struct

open HolKernel boolLib

type name = string * string
type constant = name * term
type place = name * int
type needs = {always : name list, unless_open : (place * name list) list}
(* [equates]: whether the step adds an equation the application lacks.
   [opens]: the places where it puts a variable, either one of its own or,
   if one of the places [through] is open, what was there. *)
type step =
  {consumed : constant list, needs : needs Portable.HOLSusp.susp,
   added : constant list Portable.HOLSusp.susp,
   equates : bool Portable.HOLSusp.susp,
   opens : {own : place list, through : place list, carried : place list}
             Portable.HOLSusp.susp,
   cited : bool}

val compare_names : name * name -> order =
  Lib.pair_compare (String.compare, String.compare)
val no_places : place HOLset.set =
  HOLset.empty (Lib.pair_compare (compare_names, Int.compare))

datatype steps =
  Steps of
    {always : step list, applying_to : (name, step list) Redblackmap.dict}

datatype met = Anywhere | At of hol_type HOLset.set
type sites =
  {indexes : steps list, largest : int, met : (name, met) Redblackmap.dict,
   opened : place HOLset.set}

fun name_of constant =
  let val {Name, Thy, ...} = dest_thy_const constant in (Name, Thy) end

val logical =
  HOLset.addList (HOLset.empty compare_names,
    map name_of
      [boolSyntax.universal, boolSyntax.existential, boolSyntax.exists1,
       boolSyntax.equality, boolSyntax.conjunction, boolSyntax.disjunction,
       boolSyntax.implication, boolSyntax.negation, boolSyntax.T,
       boolSyntax.F])

fun is_logical name = HOLset.member (logical, name)

fun constants_of terms =
  HOLset.foldl
    (fn (atom, constants) =>
      if is_const atom then
        let val name = name_of atom
        in
          if is_logical name then constants
          else (name, atom) :: constants
        end
      else constants)
    [] (Term.all_atomsl terms Term.empty_tmset)

val equality = name_of boolSyntax.equality

fun equality_at ty = (equality, inst [alpha |-> ty] boolSyntax.equality)

(* As [constants_of], with equality, which a unique existence implies. *)
fun parts_of terms =
  HOLset.foldl
    (fn (atom, parts) =>
      if is_const atom andalso same_const atom boolSyntax.equality then
        (equality, atom) :: parts
      else if is_const atom andalso same_const atom boolSyntax.exists1 then
        equality_at (#1 (dom_rng (#1 (dom_rng (type_of atom))))) :: parts
      else parts)
    (constants_of terms) (Term.all_atomsl terms Term.empty_tmset)

(* An equation is also met at the types that its own is made of, as the
   values of functions and the components of a constructor are equated. *)
fun components (name, equality_type) =
  if name = equality then
    let val ty = #1 (dom_rng equality_type)
    in
      if is_vartype ty then []
      else map (type_of o #2 o equality_at) (#Args (dest_thy_type ty))
    end
  else []

fun is_polymorphic ty = not (null (type_vars ty))

(* The formulas that the logical constants of a statement join. *)
fun atomic_formulas term =
  if is_forall term then atomic_formulas (#2 (dest_forall term))
  else if is_exists term then atomic_formulas (#2 (dest_exists term))
  else if is_exists1 term then
    (* It also states that any two are equal. *)
    let val (variable, body) = dest_exists1 term
    in mk_eq (variable, variable) :: atomic_formulas body end
  else if is_neg term then atomic_formulas (dest_neg term)
  else if is_conj term orelse is_disj term orelse is_imp_only term orelse
          (is_eq term andalso type_of (rand term) = Type.bool)
  then atomic_formulas (rand (rator term)) @ atomic_formulas (rand term)
  else if aconv term boolSyntax.T orelse aconv term boolSyntax.F then []
  else [term]

(* The head of an atomic formula, unless it is a variable, and what stands
   in its places.  The sides of an equation share one, as a search turns
   equations round. *)
fun head_and_places atom =
  if is_eq atom then SOME (equality, [(0, atom)])
  else
    let val (head, arguments) = strip_comb atom
    in
      if is_const head andalso not (is_logical (name_of head)) then
        SOME (name_of head, Lib.enumerate 0 arguments)
      else NONE
    end

(* The places of the formulas that have a variable [is_open]. *)
fun places_with is_open terms =
  let
    fun places atom =
      case head_and_places atom of
          NONE => []
        | SOME (head, arguments) =>
            List.mapPartial
              (fn (position, argument) =>
                if List.exists is_open (free_vars argument) then
                  SOME (head, position)
                else NONE)
              arguments
  in
    List.concat (map places (List.concat (map atomic_formulas terms)))
  end

(* The constants a formula has to have for a step to apply to it.  A
   search puts what the step asks for in an argument in place of a variable
   that it can instantiate there. *)
fun unifying terms : needs =
  let
    fun names term = map #1 (constants_of [term])
    fun need (atom, {always, unless_open}) =
      case head_and_places atom of
          NONE => {always = names atom @ always, unless_open = unless_open}
        | SOME (head, arguments) =>
            {always = head :: always,
             unless_open =
               map (fn (position, argument) =>
                      ((head, position), names argument))
                 arguments @ unless_open}
  in
    List.foldl need {always = [], unless_open = []}
      (List.concat (map atomic_formulas terms))
  end

fun matching terms : needs =
  {always = map #1 (parts_of terms), unless_open = []}

(* What the consumed part has at the same type is there already. *)
fun step {needs, cited} (consumed, added) : step =
  let
    val before_it = parts_of consumed
    val new_parts = Portable.HOLSusp.delay (fn () =>
      List.filter
        (fn (_, constant) => not (List.exists (aconv constant o #2) before_it))
        (parts_of added))
  in
    {consumed = before_it, cited = cited,
     needs = Portable.HOLSusp.delay (fn () => needs consumed),
     opens = Portable.HOLSusp.delay (fn () =>
       let
         val variables = free_varsl consumed
         fun is_own variable = not (Lib.op_mem aconv variable variables)
       in
         {own = places_with is_own added,
          through = places_with (K true) consumed,
          carried = places_with (not o is_own) added}
       end),
     added = new_parts,
     equates = Portable.HOLSusp.delay (fn () =>
       List.exists
         (fn (name, constant) =>
           name = equality andalso is_polymorphic (type_of constant))
         (Portable.HOLSusp.force new_parts))}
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
    val step = step {needs = unifying, cited = false}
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
    val step = step {needs = matching, cited = false}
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

fun citation_steps statement =
  let
    fun from_each _ [] = []
      | from_each others (atom :: rest) =
          step {needs = unifying, cited = true} ([atom], others @ rest) ::
          from_each (atom :: others) rest
  in
    from_each [] (atomic_formulas statement)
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

(* Whether what a step needs is there, and the places it opens. *)
fun applies reached opened ({needs, ...} : step) =
  let val {always, unless_open} = Portable.HOLSusp.force needs
  in
    List.all reached always andalso
    List.all
      (fn (place, names) =>
        HOLset.member (opened, place) orelse List.all reached names)
      unless_open
  end

(* The constants a step brings into the formulas: also those that a
   variable takes where the step applies to it. *)
fun brought opened ({consumed, needs, added, ...} : step) =
  let
    val {unless_open, ...} = Portable.HOLSusp.force needs
    val taken =
      List.concat
        (List.mapPartial
           (fn (place, names) =>
             if HOLset.member (opened, place) then SOME names else NONE)
           unless_open)
  in
    List.filter (fn (name, _) => Lib.mem name taken) consumed @
    Portable.HOLSusp.force added
  end

fun open_places ({opens, ...} : step) (opened, changed) =
  let
    fun is_open place = HOLset.member (opened, place)
    val {own, through, carried} = Portable.HOLSusp.force opens
  in
    List.foldl
      (fn (place as (name, _), state as (opened, changed)) =>
        if HOLset.member (opened, place) then state
        else (HOLset.add (opened, place), name :: changed))
      (opened, changed)
      (if List.exists is_open through then carried @ own else own)
  end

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

fun sites indexes formulas copies : sites =
  let
    val known =
      List.foldl (fn (term, seen) => Lib.union (type_vars_in_term term) seen)
        [] formulas
    fun closed (_, constant) =
      null (Lib.set_diff (type_vars (type_of constant)) known)
    val given = parts_of formulas @ List.filter closed (parts_of copies)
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
    fun reached sites name = isSome (Redblackmap.peek (sites, name))
    fun take (step as {consumed, cited, ...} : step,
              state as (sites, opened, changed)) =
      if not (applies (reached sites) opened step) then state
      else
        let
          val (opened, changed) = open_places step (opened, changed)
          val (sites, changed) =
            extend consumed cited (brought opened step)
              (sites, changed)
        in
          (sites, opened, changed)
        end
    and extend consumed cited brought state =
        List.foldl
          (fn ((name, constant), state as (sites, _)) =>
            let
              val variables = type_vars (type_of constant)
              fun fixes (name, other) =
                reached sites name andalso
                null (Lib.set_diff variables (type_vars (type_of other)))
              val types =
                if null variables then [SOME (type_of constant)]
                else
                  case List.find fixes consumed of
                      SOME other => instances sites constant other
                    | NONE => if cited then [] else [NONE]
            in
              List.foldl (fn (ty, state) => meet (name, ty) state) state types
            end)
          state brought
    and meet (site as (name, _)) (sites, changed) =
      case add_site sites site of
          NONE => (sites, changed)
        | SOME more =>
            let
              val parts =
                case #2 site of
                    SOME ty => components (name, ty)
                  | NONE => []
            in
              List.foldl (fn (ty, state) => meet (name, SOME ty) state)
                (more, name :: changed) parts
            end
    fun close (sites, opened, []) = (sites, opened)
      | close (sites, opened, name :: changed) =
          close
            (List.foldl take (sites, opened, changed)
               (List.concat (map (steps_applying_to name) indexes)))
    val (start, changed) =
      List.foldl
        (fn ((name, constant), state) =>
          meet (name, SOME (type_of constant)) state)
        (Redblackmap.mkDict compare_names, []) given
    val fixed = free_varsl formulas
    val opened =
      HOLset.addList (no_places,
        places_with (fn variable => not (Lib.op_mem aconv variable fixed))
          (copies @ formulas))
    val (met, opened) =
      close
        (List.foldl take (start, opened, changed)
           (List.concat (map (fn Steps {always, ...} => always) indexes)))
  in
    {indexes = indexes, largest = largest, met = met, opened = opened}
  end

(* Whether something can fix the types [opened] that a use of a statement
   leaves open, at a type no copy [covered] has.
   Its [constants] are followed through the steps, with a marker for each
   of these types and [free] for the other [loose] ones, which the use
   fixes.  A marker is fixed where it meets a type: in a rule, or in the
   goal.  An equation at one is taken to be met anywhere, and a type that
   grows without end to be fixed. *)
fun fixes_open ({indexes, largest, met, opened = places} : sites) covered
      loose opened statement constants =
  let
    exception Fixed
    val free = gen_tyvar ()
    val markers = map (fn variable => (variable, gen_tyvar ())) opened
    val size =
      List.foldl (fn ((_, ty), size) => Int.max (type_size ty, size)) largest
        constants
    fun marked ty = List.find (fn (_, marker) => marker = ty) markers
    fun is_open ty = List.exists (isSome o marked) (type_vars ty)
    fun fix (variable, _) ty = covered variable ty orelse raise Fixed
    fun together meets (left, right) =
      not (is_vartype left) andalso not (is_vartype right) andalso
      let
        val left = dest_thy_type left
        val right = dest_thy_type right
      in
        #Thy left = #Thy right andalso #Tyop left = #Tyop right andalso
        ListPair.all meets (#Args left, #Args right)
      end
    (* Two types of the formulas that have to be the same. *)
    fun join (left, right) =
      left = right orelse left = free orelse right = free orelse
      (case (marked left, marked right) of
           (SOME marker, _) => fix marker right
         | (_, SOME marker) => fix marker left
         | _ => together join (left, right))
    (* [bindings] has the types of the variables of the rule. *)
    fun meets bindings (pattern, ty) =
      if is_vartype pattern then
        case Lib.assoc1 pattern (!bindings) of
            SOME (_, earlier) => join (earlier, ty)
          | NONE => (bindings := (pattern, ty) :: !bindings; true)
      else
        ty = free orelse
        (case marked ty of
             SOME marker => fix marker pattern
           | NONE => together (meets bindings) (pattern, ty))
    fun meets_goal name ty =
      case Redblackmap.peek (met, name) of
          SOME Anywhere => raise Fixed
        | SOME (At types) =>
            HOLset.app (fn other => ignore (join (ty, other))) types
        | NONE => ()
    fun add ((name, ty), state as (found, changed)) =
      let
        val types =
          Option.getOpt
            (Redblackmap.peek (found, name), HOLset.empty Type.compare)
      in
        if HOLset.member (types, ty) then state
        else if type_size ty > size then raise Fixed
        else
          (if is_open ty then meets_goal name ty else ();
           List.foldl (fn (part, state) => add ((name, part), state))
             (Redblackmap.insert (found, name, HOLset.add (types, ty)),
              name :: changed)
             (components (name, ty)))
      end
    fun take (step as {consumed, equates, ...} : step,
              state as (found, places, changed)) =
      let
        fun reached name =
          isSome (Redblackmap.peek (met, name)) orelse
          isSome (Redblackmap.peek (found, name))
        fun uses (name, constant) =
          case Redblackmap.peek (found, name) of
              NONE => []
            | SOME types =>
                List.mapPartial
                  (fn ty =>
                    let val bindings = ref []
                    in
                      if meets bindings (type_of constant, ty) then
                        SOME (!bindings)
                      else NONE
                    end)
                  (HOLset.listItems types)
        fun bound bindings variable =
          variable |->
          (case Lib.assoc1 variable bindings of
               SOME (_, ty) => ty
             | NONE => free)
        fun result bindings (name, constant) =
          let val ty = type_of constant
          in (name, type_subst (map (bound bindings) (type_vars ty)) ty) end
        fun apply (bindings, state) =
          if List.exists (is_open o #2) bindings andalso
             Portable.HOLSusp.force equates
          then raise Fixed
          else
            List.foldl (fn (item, state) => add (result bindings item, state))
              state (brought places step)
      in
        if applies reached places step then
          let
            val (places, changed) = open_places step (places, changed)
            val (found, changed) =
              List.foldl apply (found, changed)
                (List.concat (map uses consumed))
          in
            (found, places, changed)
          end
        else state
      end
    fun close (_, _, []) = false
      | close (found, places, name :: changed) =
          close
            (List.foldl take (found, places, changed)
               (List.concat (map (steps_applying_to name) indexes)))
    fun mark variable =
      variable |->
      (case Lib.assoc1 variable markers of
           SOME (_, marker) => marker
         | NONE => free)
    fun follow () =
      let
        val (found, changed) =
          List.foldl
            (fn ((name, ty), state) =>
              add ((name, type_subst (map mark (loose ty)) ty), state))
            (Redblackmap.mkDict compare_names, []) constants
      in
        close
          (found, HOLset.addList (places, places_with (K true) [statement]),
           changed)
      end
  in
    follow () handle Fixed => true
  end

fun met_elsewhere (sites as {met, ...} : sites) fixed copies statement =
  let
    fun loose ty = Lib.set_diff (type_vars ty) fixed
    fun types_of parts = Lib.U (map (loose o type_of o #2) parts)
    val constants =
      List.filter (not o null o loose o type_of o #2)
        (constants_of [statement])
    (* A use of the statement starts at one of the conclusions. *)
    val (premises, conclusion) = premises_and_conclusion statement
    val conclusions = atomic_formulas conclusion
    fun matches_all atom = not (is_const (#1 (strip_comb atom)))
    (* Equality has to be at the type of an equation as well, unless the
       other constants there fix it. *)
    val equations =
      List.mapPartial
        (fn atom =>
          let val ty = type_of (rand atom)
          in
            if null (Lib.set_diff (loose ty) (types_of (constants_of [atom])))
            then NONE
            else SOME (equality_at ty)
          end)
        (List.filter is_eq conclusions)
    val instances =
      List.mapPartial
        (Option.map #2 o Lib.total (Term.match_term statement)) copies
    fun covered ty other =
      List.exists (fn bindings => type_subst bindings ty = other) instances
    fun elsewhere (name, constant) =
      case Redblackmap.peek (met, name) of
          NONE => false
        | SOME Anywhere => true
        | SOME (At types) =>
            List.exists
              (fn ty =>
                Lib.can (match_type (type_of constant)) ty andalso
                not (covered (type_of constant) ty))
              (HOLset.listItems types)
    val all_types = Lib.set_diff (type_vars_in_term statement) fixed
    fun shown atom = types_of (parts_of [atom])
    fun leaves_open variable =
      List.exists (fn atom => not (Lib.mem variable (shown atom))) conclusions
    val opened = List.filter leaves_open all_types
    (* A premise says nothing of a type that only its variables have. *)
    fun hides_open premise =
      let val shown = shown premise
      in
        List.exists
          (fn variable =>
            Lib.mem variable opened andalso not (Lib.mem variable shown))
          (type_vars_in_term premise)
      end
  in
    not (null all_types) andalso
    (List.exists matches_all conclusions orelse
     List.exists elsewhere (equations @ constants) orelse
     List.exists hides_open (List.concat (map atomic_formulas premises)) orelse
     not (null opened) andalso
     fixes_open sites covered loose opened statement
       (map (fn (name, constant) => (name, type_of constant))
          (parts_of [statement])))
  end

end
