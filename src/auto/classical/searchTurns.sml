structure searchTurns :> searchTurns =
struct

open Abbrev HolKernel

(* So a depth search has gone well past its first bound, and the fair search
   beside it has had its first turn, before another reading begins, which
   costs more than its turn: each has to take in the rules and facts.  The
   bound is on the size of the states expanded; the rest is for the values
   of their unknowns and for safe steps. *)
val first_share = 4 * clasetSearch.first_bound

(* Most proofs are the first reading's, and they should not cost much more
   for what the others do.  So the others' turns are this part of the first
   search's, up to the turn of [leading_share].  The dearest proofs known
   of a first search take 570000, which is within that turn.  From then on,
   or once the first search has spent its normalizations, the others catch
   up and have turns as long. *)
val others_part = 8
val leading_share = 4 * first_share

(* A later reading often changes nothing for the goal at hand, and then its
   search repeats an earlier one step by step.  So as long as their steps
   have cost the same, its share runs out this many times as fast.  A
   reading that parts from the others later still gets there.  Where the
   earlier search spent its account within one expansion, this one mostly
   does so too, and has only this part of what is left for it. *)
val repeating = 4

(* The steps of a search, as far as it has gone: the work of each, and the
   normalizations made before it since the last.  [Refused] is the end where
   the account was spent within the next expansion. *)
datatype trace =
    End
  | Refused
  | Step of {work : int, normalizations : int, rest : trace ref}

type proof = goal list * validation

datatype progress =
    Proved of proof
  | Failed of exn
  | Stopped of proof seq.seq

type cost = {work : int, size : int}
type meter =
  {expanding : cost -> unit, stepping : cost -> unit,
   going : {fair : bool} -> bool, first : bool}

(* [again] forgets the expansion the search is at, which is then made again
   from its beginning.  [done] is the work of its steps. *)
type search =
  {reading : int, goal : goal, ctxt : Context.t, left : int ref,
   trace : trace ref, pending : int ref, again : unit -> unit,
   done : int ref, progress : progress ref}

(* [made] holds the normalizations while another account is in use, and
   [spent] the exception that refused one more. *)
type account = {made : int ref, spent : exn option ref}

fun is_spent ({spent, ...} : account) = Option.isSome (!spent)

(* [first] is the account of the first search still open, and [others] that
   of all else; the budget holds the normalizations of the one [in_use].
   When [first] is spent, [others] is there for all.  A turn of the search
   that has [first] is a [share], one of the others an [others_share].
   [readings] counts the readings of this run of the body; [searches] holds
   the searches of all runs, newest first.  [since] is what the budget had
   been charged at the last step of the search whose turn it is; [pending]
   of a stopped search are the normalizations made since its last step.
   [held] are normalizations not made, which the budget has been charged so
   that an expansion has only a part of what is left.  They are given back
   when the expansion ends, but not where it needs more: the account is
   spent then, as if they had been made. *)
type turns =
  {charge : int -> unit, first : account, others : account,
   in_use : account ref, budget : searchBudget.budget, share : int ref,
   others_share : int ref, readings : int ref,
   searches : search list ref, since : int ref, held : int ref}

fun normalizations budget = #normalization (searchBudget.usage budget)

exception ShareSpent

fun report ctxt message =
  traceUtil.trace (traceUtil.level_of clasetReplay.tracer ctxt) 2
    (fn () => message)

fun is_stopped (search : search) =
  case !(#progress search) of Stopped _ => true | _ => false
fun is_proved (search : search) =
  case !(#progress search) of Proved _ => true | _ => false

fun is_exhausted budget =
  case #normalization (searchBudget.limits budget) of
      SOME limit => normalizations budget >= limit
    | NONE => false

fun is_others ({others, in_use, ...} : turns) =
  #made (!in_use) = #made others

fun are_spent ({first, others, ...} : turns) =
  is_spent first andalso is_spent others

(* A charge of this [kind] was refused with [limit].  Whether the call goes
   on, with the other account. *)
fun goes_on_after (turns as {in_use, held, ...} : turns)
      (limit as searchBudget.LimitReached (searchBudget.Normalization, _)) =
      (#spent (!in_use) := SOME limit;
       held := 0;
       not (are_spent turns))
  | goes_on_after _ _ = false

fun charge_unmade ({budget, since, ...} : turns) change =
  (if change < 0 then
     searchBudget.refund_many budget searchBudget.Normalization (~change)
   else searchBudget.charge_many budget searchBudget.Normalization change;
   since := !since + change)

fun release (turns as {held, ...} : turns) =
  (charge_unmade turns (~(!held)); held := 0)

fun hold (turns as {budget, held, ...} : turns) =
  case searchBudget.remaining budget searchBudget.Normalization of
      SOME left =>
        (held := left - left div repeating; charge_unmade turns (!held))
    | NONE => ()

fun use (turns as {in_use, budget, ...} : turns) (account : account) =
  if #made (!in_use) = #made account then ()
  else
    let
      val _ = release turns
      val before_change = normalizations budget
      val change = !(#made account) - before_change
    in
      #made (!in_use) := before_change;
      charge_unmade turns change;
      in_use := account
    end

(* Whether the search of a reading has the first account: it is the first
   one still open. *)
fun is_leading ({first, searches, ...} : turns) reading =
  not (is_spent first) andalso
  not (List.exists
         (fn earlier : search =>
            is_stopped earlier andalso #reading earlier < reading)
         (!searches))

(* The account of what is done for a reading. *)
fun account_for (turns as {first, others, ...} : turns) reading =
  if is_leading turns reading then first else others

(* What a second reading of the goal makes is counted as a whole, so all of
   it goes to the account in use when that reading begins. *)
fun is_second ctxt = Option.isSome (clasetLib.reading_budget ctxt)

(* Goes on with a stopped search for one turn. *)
fun advance (turns as {others, share, others_share, budget, since, ...}
               : turns)
      (search as {reading, goal, ctxt, left, pending, again, done, progress,
                  ...} : search) =
  let
    val is_first = not (is_others turns)
    fun go_on sequence =
      let
        fun ended _ = Failed (mk_HOL_ERR "searchTurns" "search"
                                "work budget of the reading spent")
        fun within () =
          Proved (clasetLib.simplifying_in_reading budget
                    (NTactical.DETERM (fn _ => fn _ => sequence) goal) ctxt)
          handle ShareSpent => Stopped sequence
               | error as HOL_ERR _ => Failed error
        fun reading () =
          case clasetLib.reading_budget ctxt of
              NONE => within ()
            | SOME b => searchBudget.on_refusal b ended within
        fun spent limit =
          if clasetLib.reading_ended ctxt then ended limit
          else if goes_on_after turns limit then
            (again ();
             if not is_first then Stopped sequence
             else if is_spent others then go_on sequence
             else if !done >= clasetSearch.first_bound then Stopped sequence
             else
               (* Its steps are few and dear, and it would take from
                  the others what they need to get as far. *)
               Failed (mk_HOL_ERR "searchTurns" "search" "work budget spent"))
          else raise limit
      in searchBudget.on_cutoff budget spent reading end
  in
    case !progress of
        Stopped sequence =>
          if not is_first andalso is_spent others then ()
          else
            (left := !(if is_leading turns reading then share
                       else others_share);
             since := normalizations budget - !pending;
             progress := go_on sequence;
             release turns;
             pending := normalizations budget - !since;
             if is_stopped search then
               report ctxt "search stopped for the other readings' turn"
             else ())
      | _ => ()
  end

(* The rest of the trace after a step of this [work].  [follow] takes a
   search's trace with whether the search is for the goal at hand, and also
   gives the normalizations that such a search made for the step. *)
fun follow work (same_goal, trace) =
  case !trace of
      Step {work = done, normalizations, rest} =>
        if done = work then
          SOME (if same_goal then normalizations else 0, (same_goal, rest))
        else NONE
    | _ => NONE

(* Writes the step down unless the search made it before it was stopped. *)
fun extend work normalizations trace =
  case !trace of
      Step {rest, ...} => rest
    | _ =>
        let val rest = ref End
        in
          trace := Step {work = work, normalizations = normalizations,
                         rest = rest};
          rest
        end

fun is_refused (same_goal, trace) =
  same_goal andalso (case !trace of Refused => true | _ => false)

fun search (turns as {charge, first, others, budget, readings, searches,
                      since, ...} : turns) engine =
  let
    val reading = !readings
    val _ = readings := reading + 1

    fun start goal ctxt =
      let
        val second = is_second ctxt
        val beside = ref false
        val led = ref false
        val done = ref 0
        val left = ref 0
        val trace = ref End
        (* Where the search stands in its own trace, and in those of the
           earlier searches whose steps were the same work so far. *)
        val place =
          ref (trace,
               List.map
                 (fn earlier : search =>
                    (boolSyntax.goals_eq [#goal earlier] [goal],
                     #trace earlier))
                 (!searches))
        val expansion = ref (!place)
        fun spend ({work, size} : cost) =
          if !left <= 0 then raise ShareSpent
          else
            let
              val _ = release turns
              val _ = charge work
              val _ = done := !done + work
              val (own, earlier) = !place
              val (repeated, same) =
                ListPair.unzip (List.mapPartial (follow work) earlier)
              val spent = normalizations budget - !since
            in
              (* A step made a second time by this search stays charged. *)
              case !own of
                  Step _ => ()
                | _ =>
                    searchBudget.refund_many budget
                      searchBudget.Normalization
                      (Int.min (spent, List.foldl Int.max 0 repeated));
              since := normalizations budget;
              place := (extend work spent own, same);
              left :=
                !left - (if List.null same then size else repeating * size)
            end
        fun expanding cost =
          (expansion := !place;
           spend cost;
           if not second andalso List.exists is_refused (#2 (!expansion))
           then hold turns
           else ())
        (* The expansion is made again from its beginning. *)
        fun stepping cost =
          spend cost
          handle ShareSpent => (place := !expansion; raise ShareSpent)
        fun again () =
          let val (own, _) = !expansion
          in
            own := Refused;
            place := !expansion;
            since := normalizations budget
          end
        (* A depth-first search that has spent the first account leaves
           the other one to the fair search beside it. *)
        fun going {fair} =
          second orelse
          let val leading = is_leading turns reading
          in
            if fair then beside := true else ();
            if leading andalso !beside then led := true else ();
            use turns (if leading andalso not fair then first else others);
            if fair then not (leading andalso is_spent others)
            else leading orelse not (!led andalso is_spent first)
          end
        val meter =
          {expanding = expanding, stepping = stepping, going = going,
           first = reading = 0}
        val made =
          {reading = reading, goal = goal, ctxt = ctxt, left = left,
           trace = trace, pending = ref 0, again = again, done = done,
           progress =
             ref (Stopped (seq.delay (fn () => engine meter goal ctxt)))}
      in
        searches := made :: !searches;
        if second then () else use turns (account_for turns reading);
        advance turns made;
        made
      end
  in
    fn goal => fn ctxt =>
      let
        fun same (made : search) =
          #reading made = reading andalso
          boolSyntax.goals_eq [#goal made] [goal]
        val made =
          case List.find same (!searches) of
              SOME made => made
            | NONE => start goal ctxt
        (* What comes next is this reading's if the goal is proved, and the
           next one's if not. *)
        val next = if is_proved made then reading else reading + 1
      in
        if is_second ctxt then () else use turns (account_for turns next);
        case !(#progress made) of
            Proved proof => proof
          | Failed error => raise error
          | Stopped _ =>
              raise mk_HOL_ERR "searchTurns" "search" "stopped"
      end
  end

fun taking_turns {charge, budget} body goal ctxt =
  let
    (* A refusal of the caller's work charge ends the invocation even
       when it uses the same budget as the engine's normalizations. It
       is neither a failed reading nor an offer to switch accounts. *)
    exception Ended of exn
    fun pay units =
      charge units
      handle e as HOL_ERR _ => raise Ended e
           | e as searchBudget.LimitReached _ => raise Ended e
    fun account () : account = {made = ref 0, spent = ref NONE}
    val first = account ()
    val turns as {others, share, others_share, readings, searches, ...}
          : turns =
      {charge = pay, first = first, others = account (),
       in_use = ref first, budget = budget, share = ref first_share,
       others_share = ref (first_share div others_part),
       readings = ref 0, searches = ref [], since = ref 0, held = ref 0}

    fun spent limit =
      if is_others turns andalso goes_on_after turns limit then
        raise mk_HOL_ERR "searchTurns" "taking_turns" "work budget spent"
      else raise limit
    fun run () =
      (readings := 0;
       use turns (account_for turns 0);
       searchBudget.on_cutoff budget spent (fn () => body turns goal ctxt))

    (* The body failed with [error] where the first search without a proof
       may only have been stopped; the reason is that search's own. *)
    fun failure error =
      case List.find (not o is_proved) (List.rev (!searches)) of
          NONE => error
        | SOME search =>
            (case !(#progress search) of
                 Failed reason => reason
               | _ => error)

    (* [cut] says that the last run of the body may have left out readings,
       as the account they were charged to was spent.  When the searches
       before those have failed, there is room for them in the first one's,
       unless that is spent too. *)
    fun is_cut () =
      not (is_spent first) andalso is_others turns andalso
      (is_spent others orelse is_exhausted budget)

    (* Sets the turns of the next round, and gives the searches that have
       one: all, or those that are catching up with the first. *)
    fun next_round stopped =
      if is_spent first then
        (others_share := 2 * !others_share;
         stopped)
      else if !share < leading_share then
        (share := 2 * !share;
         others_share := !share div others_part;
         stopped)
      else if !others_share < !share then
        (others_share := 2 * !others_share;
         List.filter (not o is_leading turns o #reading) stopped)
      else
        (share := 2 * !share;
         others_share := !share;
         stopped)

    fun attempt () =
      run () handle error as HOL_ERR _ => go_on (is_cut ()) error
    and go_on cut error =
      case List.filter is_stopped (List.rev (!searches)) of
          [] => if cut then attempt () else raise error
        | stopped =>
            if are_spent turns then raise error
            else turn cut error (next_round stopped)
    and turn cut error [] = go_on cut (failure error)
      | turn cut error ((search : search) :: rest) =
          (use turns (account_for turns (#reading search));
           advance turns search;
           if is_proved search then
             run () handle error as HOL_ERR _ => turn (is_cut ()) error rest
           else turn cut error rest)
  in
    attempt ()
    handle Ended e => Portable.reraise e
         | error as HOL_ERR _ => raise getOpt (!(#spent first), error)
  end

end
