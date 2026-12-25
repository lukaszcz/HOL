structure searchTurns :> searchTurns =
struct

open Abbrev HolKernel

(* So a depth search has gone up to its first bound, and its fair search
   has had as much again, before another reading begins.  Often the fair
   search finds a proof as soon as it begins.  The bound is on the size of
   the states expanded; the last third is for the values of their unknowns
   and for safe steps. *)
val first_share = 3 * clasetSearch.first_bound

(* A later reading often changes nothing for the goal at hand, and then its
   search repeats an earlier one step by step.  So as long as their steps
   have cost the same, its share runs out this many times as fast.  A
   reading that parts from the others later still gets there. *)
val repeating = 4

(* The steps of a search, as far as it has gone: the work of each, and the
   normalizations made before it since the last. *)
datatype trace =
    End
  | Step of {work : int, normalizations : int, rest : trace ref}

type proof = goal list * validation

datatype progress =
    Proved of proof
  | Failed of exn
  | Stopped of proof seq.seq

type cost = {work : int, size : int}
type meter = {expanding : cost -> unit, stepping : cost -> unit}

type search =
  {reading : int, goal : goal, ctxt : Context.t, left : int ref,
   trace : trace ref, pending : int ref, progress : progress ref}

(* [readings] counts the readings of this run of the body; [searches] holds
   the searches of all runs, newest first.  [since] is what the budget had
   been charged at the last step of the search whose turn it is; [pending]
   of a stopped search are the normalizations made since its last step. *)
type turns =
  {charge : int -> unit, budget : searchBudget.budget, share : int ref,
   readings : int ref, searches : search list ref, since : int ref}

fun normalizations budget = #normalization (searchBudget.usage budget)

exception ShareSpent

fun report ctxt message =
  traceUtil.trace (traceUtil.level_of clasetReplay.tracer ctxt) 2
    (fn () => message)

fun is_stopped (search : search) =
  case !(#progress search) of Stopped _ => true | _ => false
fun is_proved (search : search) =
  case !(#progress search) of Proved _ => true | _ => false

(* Goes on with a stopped search for one share. *)
fun advance ({share, budget, since, ...} : turns)
      (search as {goal, ctxt, left, pending, progress, ...} : search) =
  case !progress of
      Stopped sequence =>
        (left := !share;
         since := normalizations budget - !pending;
         progress :=
           (Proved
              (clasetLib.simplifying_in_reading budget
                 (NTactical.DETERM (fn _ => fn _ => sequence) goal) ctxt)
            handle ShareSpent => Stopped sequence
                 | error as HOL_ERR _ => Failed error
                 | spent as searchBudget.LimitReached _ =>
                     (* A second reading has a budget of its own, and the
                        others go on without it. *)
                     if clasetLib.reading_ended ctxt then
                       Failed
                         (mk_HOL_ERR "searchTurns" "search"
                            "work budget of the reading spent")
                     else raise spent);
         pending := normalizations budget - !since;
         if is_stopped search then
           report ctxt "search stopped for the other readings' turn"
         else ())
    | _ => ()

(* The rest of the trace after a step of this [work].  [follow] takes a
   search's trace with whether the search is for the goal at hand, and also
   gives the normalizations that such a search made for the step. *)
fun follow work (same_goal, trace) =
  case !trace of
      Step {work = done, normalizations, rest} =>
        if done = work then
          SOME (if same_goal then normalizations else 0, (same_goal, rest))
        else NONE
    | End => NONE

(* Writes the step down unless the search made it before it was stopped. *)
fun extend work normalizations trace =
  case !trace of
      Step {rest, ...} => rest
    | End =>
        let val rest = ref End
        in
          trace := Step {work = work, normalizations = normalizations,
                         rest = rest};
          rest
        end

fun search (turns as {charge, budget, readings, searches, since, ...}
              : turns) engine =
  let
    val reading = !readings
    val _ = readings := reading + 1

    fun start goal ctxt =
      let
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
              val _ = charge work
              val (own, others) = !place
              val (repeated, same) =
                ListPair.unzip (List.mapPartial (follow work) others)
              val spent = normalizations budget - !since
            in
              (* A step made a second time by this search stays charged. *)
              case !own of
                  Step _ => ()
                | End =>
                    searchBudget.refund_many budget
                      searchBudget.Normalization
                      (Int.min (spent, List.foldl Int.max 0 repeated));
              since := normalizations budget;
              place := (extend work spent own, same);
              left :=
                !left - (if List.null same then size else repeating * size)
            end
        fun expanding cost = (expansion := !place; spend cost)
        (* The expansion is made again from its beginning. *)
        fun stepping cost =
          spend cost
          handle ShareSpent => (place := !expansion; raise ShareSpent)
        val meter = {expanding = expanding, stepping = stepping}
        val made =
          {reading = reading, goal = goal, ctxt = ctxt, left = left,
           trace = trace, pending = ref 0,
           progress =
             ref (Stopped (seq.delay (fn () => engine meter goal ctxt)))}
      in
        searches := made :: !searches;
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
      in
        case !(#progress made) of
            Proved proof => proof
          | Failed error => raise error
          | Stopped _ =>
              raise mk_HOL_ERR "searchTurns" "search" "stopped"
      end
  end

fun taking_turns {charge, budget} body goal ctxt =
  let
    val turns as {share, readings, searches, ...} : turns =
      {charge = charge, budget = budget, share = ref first_share,
       readings = ref 0, searches = ref [], since = ref 0}

    fun run () = (readings := 0; body turns goal ctxt)

    (* The body failed with [error] where the first search without a proof
       may only have been stopped; the reason is that search's own. *)
    fun failure error =
      case List.find (not o is_proved) (List.rev (!searches)) of
          NONE => error
        | SOME search =>
            (case !(#progress search) of
                 Failed reason => reason
               | _ => error)

    fun go_on error =
      case List.filter is_stopped (List.rev (!searches)) of
          [] => raise error
        | stopped => (share := 2 * !share; turn error stopped)
    and turn error [] = go_on (failure error)
      | turn error (search :: rest) =
          (advance turns search;
           if is_proved search then
             run () handle error as HOL_ERR _ => turn error rest
           else turn error rest)
  in
    run () handle error as HOL_ERR _ => go_on error
  end

end
