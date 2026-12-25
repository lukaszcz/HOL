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

(* The work of each step of a search, as far as it has gone. *)
datatype trace = End | Step of int * trace ref

type proof = goal list * validation

datatype progress =
    Proved of proof
  | Failed of exn
  | Stopped of proof seq.seq

type cost = {work : int, size : int}
type meter = {expanding : cost -> unit, stepping : cost -> unit}

type search =
  {reading : int, goal : goal, ctxt : Context.t, left : int ref,
   trace : trace ref, progress : progress ref}

(* [readings] counts the readings of this run of the body; [searches] holds
   the searches of all runs, newest first. *)
type turns =
  {charge : int -> unit, share : int ref, readings : int ref,
   searches : search list ref}

exception ShareSpent

fun report ctxt message =
  traceUtil.trace (traceUtil.level_of clasetReplay.tracer ctxt) 2
    (fn () => message)

fun is_stopped (search : search) =
  case !(#progress search) of Stopped _ => true | _ => false
fun is_proved (search : search) =
  case !(#progress search) of Proved _ => true | _ => false

(* Goes on with a stopped search for one share. *)
fun advance ({share, ...} : turns)
      (search as {goal, ctxt, left, progress, ...} : search) =
  case !progress of
      Stopped sequence =>
        (left := !share;
         progress :=
           (Proved (NTactical.DETERM (fn _ => fn _ => sequence) goal ctxt)
            handle ShareSpent => Stopped sequence
                 | error as HOL_ERR _ => Failed error);
         if is_stopped search then
           report ctxt "search stopped for the other readings' turn"
         else ())
    | _ => ()

(* The rest of the trace after a step of this [work]; [extend] writes the
   step down unless the search made it before it was stopped. *)
fun follow work trace =
  case !trace of
      Step (done, rest) => if done = work then SOME rest else NONE
    | End => NONE
fun extend work trace =
  case !trace of
      Step (_, rest) => rest
    | End =>
        let val rest = ref End
        in trace := Step (work, rest); rest end

fun search (turns as {charge, readings, searches, ...} : turns) engine =
  let
    val reading = !readings
    val _ = readings := reading + 1

    fun start goal ctxt =
      let
        val left = ref 0
        val trace = ref End
        (* Where the search stands in its own trace, and in those of the
           earlier searches whose steps were the same work so far. *)
        val place = ref (trace, List.map #trace (!searches))
        val expansion = ref (!place)
        fun spend ({work, size} : cost) =
          if !left <= 0 then raise ShareSpent
          else
            let
              val _ = charge work
              val (own, others) = !place
              val same = List.mapPartial (follow work) others
            in
              place := (extend work own, same);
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
           trace = trace,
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

fun taking_turns charge body goal ctxt =
  let
    val turns as {share, readings, searches, ...} : turns =
      {charge = charge, share = ref first_share, readings = ref 0,
       searches = ref []}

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
