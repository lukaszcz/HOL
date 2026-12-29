structure searchBudget :> searchBudget =
struct

open HolKernel

datatype kind = Candidate | Application | Normalization

type limits =
  {candidates : int option,
   applications : int option,
   normalization : int option}

type usage =
  {candidates : int,
   applications : int,
   normalization : int}

datatype budget = Budget of
  {limits : limits ref,
   candidates : int ref,
   applications : int ref,
   normalization : int ref,
   (* A checkpoint can restore the last refusal, but cannot reuse a
      serial number: a mark can straddle the restore. *)
   serial : int ref,
   refused : (int * exn option) ref,
   watching : bool ref,
   events : (int * int ref list * kind * usage) list ref,
   parent : budget option}

exception LimitReached of kind * usage

val ERR = mk_HOL_ERR "searchBudget"

fun valid NONE = true
  | valid (SOME limit) = limit >= 0

fun make parent (limits as {candidates, applications, normalization}) =
  if List.all valid [candidates, applications, normalization] then
    Budget
      {limits = ref limits, candidates = ref 0,
       applications = ref 0, normalization = ref 0,
       serial = ref 0, refused = ref (0, NONE), watching = ref false,
       events = ref [], parent = parent}
  else
    raise ERR "create" "work limits must not be negative"

fun create limits = make NONE limits

fun child parent limits = make (SOME parent) limits

fun unbounded () =
  create
    {candidates = NONE, applications = NONE,
     normalization = NONE}

fun limits (Budget {limits, ...}) = !limits

fun usage (Budget {candidates, applications, normalization, ...}) =
  {candidates = !candidates,
   applications = !applications,
   normalization = !normalization}

fun counter (Budget {limits, candidates, applications,
                     normalization, ...}) kind =
  let
    val (used, limit) =
      case kind of
          Candidate => (candidates, #candidates (!limits))
        | Application => (applications, #applications (!limits))
        | Normalization => (normalization, #normalization (!limits))
  in
    (used, limit)
  end

fun refuse origin (budget as Budget {serial,refused,watching,events,...})
      kind =
  let
    val used = usage budget
    val limit = LimitReached (kind,used)
    val next = !serial + 1
    fun path (Budget {serial=id,parent,...}) =
      id :: (case parent of NONE => [] | SOME b => path b)
  in
    serial := next;
    if !watching then events := (next,path origin,kind,used) :: !events
    else ();
    refused := (next, SOME limit);
    raise limit
  end

fun refused_since (Budget {serial,refused,...}) =
  let val earlier = !serial
  in
    fn () =>
      let val (now, last) = !refused
      in if now > earlier then last else NONE end
  end

(* A resumable engine can rebuild the pair, but passes on the usage
   snapshot made at refusal. Equal counters do not identify a budget.
   Keep snapshots only while needed: raise_after may have had a second
   charge refused before the original exception reaches the handler. *)
fun observe id (Budget {serial,watching,events,...}) run =
  let
    val outer = !watching
    val mark = !serial
    fun leave () = if outer then () else (watching := false; events := [])
    fun find_event matches () =
      let
        fun seen [] = NONE
          | seen ((n,path,k,u)::rest) =
              if n <= mark then NONE
              else if matches (k,u) andalso Lib.mem id path then
                SOME (LimitReached (k,u))
              else seen rest
      in seen (!events) end
  in
    Portable.finally leave (fn () => (watching := true; run find_event)) ()
  end

fun recognised find (LimitReached (kind,used)) =
      isSome (find (fn (k,u) => k = kind andalso
                      Portable.pointer_eq (u,used)) ())
  | recognised _ _ = false

fun with_refusals (budget as Budget {serial,...}) run =
  observe serial budget (fn find => run (recognised find))

fun handle_limit recover run owns =
  run () handle e as LimitReached _ => if owns e then recover e else raise e

fun on_refusal budget recover run =
  with_refusals budget (handle_limit recover run)

(* The limit in a caller's chain may be anywhere above its supplied
   budget. Observe just the charges that traversed the supplied one. *)
fun through (budget as Budget {serial,...}) run =
  let
    fun watch (b as Budget {parent,...}) use =
      observe serial b (fn here =>
        let fun either above matches () =
              case here matches () of
                  NONE => above matches ()
                | found => found
        in case parent of
               NONE => use here
             | SOME next => watch next (use o either)
        end)
  in watch budget run end

fun on_cutoff budget recover run =
  through budget (fn find => handle_limit recover run (recognised find))

fun with_cutoffs budget run = through budget (fn find => run (find (K true)))

fun remaining (budget as Budget {parent, ...}) kind =
  let
    val (used, limit) = counter budget kind
    val own = Option.map (fn maximum => maximum - !used) limit
    val above =
      Option.mapPartial (fn ancestor => remaining ancestor kind) parent
  in
    case (own, above) of
        (SOME units, SOME units') => SOME (Int.min (units, units'))
      | (NONE, _) => above
      | _ => own
  end

fun available budget kind =
  case remaining budget kind of
      NONE => true
    | SOME units => units > 0

fun charge (budget as Budget {parent, ...}) kind =
  let
    fun check_limit current =
      let val (used, limit) = counter current kind
      in
        (case limit of
             SOME maximum =>
               if !used >= maximum then refuse budget current kind else ()
           | NONE => ());
        used
      end
    fun check (current as Budget {parent, ...}) =
      (ignore (check_limit current);
       case parent of
           NONE => ()
         | SOME ancestor => check ancestor)
    fun increment (Budget {parent, candidates, applications,
                           normalization, ...}) =
      let
        val used =
          case kind of
              Candidate => candidates
            | Application => applications
            | Normalization => normalization
      in
        used := !used + 1;
        case parent of
            NONE => ()
          | SOME ancestor => increment ancestor
      end
  in
    let val used = check_limit budget
    in
      case parent of
          NONE => used := !used + 1
        | SOME ancestor =>
            (* Reject before writing anything, then charge from the
               innermost budget outwards. *)
            (check ancestor;
             used := !used + 1;
             increment ancestor)
    end
  end

fun refund_many (budget as Budget {parent, ...}) kind units =
  let val (used, _) = counter budget kind
  in
    used := !used - units;
    Option.app (fn ancestor => refund_many ancestor kind units) parent
  end

fun refund budget kind = refund_many budget kind 1

(* Charge the longest admitted prefix, without attempting the next unit. *)
fun reserve budget kind units =
  if units < 0 then raise ERR "charge_many" "work must not be negative"
  else if units = 0 then 0
  else
    let
      fun admit (current as Budget {parent, ...}) count counters =
        let
          val (used, limit) = counter current kind
          val cap =
            case limit of NONE => Int.maxInt | SOME _ => limit
          val count' =
            case cap of
                NONE => count
              | SOME maximum =>
                  (* A temporary allocation may have been extended and
                     spent before the original limit was restored. *)
                  if !used >= maximum then 0
                  else Int.min (count, maximum - !used)
        in
          case parent of
              NONE =>
                (* The whole chain admits this many units. A root
                   charge needs no list of counters. *)
                (used := !used + count';
                 List.app (fn c => c := !c + count') counters;
                 count')
            | SOME ancestor => admit ancestor count' (used :: counters)
        end
    in
      admit budget units []
    end

(* The next unit's charge fails as the first refused consecutive charge
   would: LimitReached from the same exhausted budget, or Overflow, after
   the same counter updates. *)
fun charge_many budget kind units =
  if reserve budget kind units = units then () else charge budget kind

fun extend (Budget {limits, ...}) kind extra =
  if extra < 0 then
    raise ERR "extend" "an additional allocation must not be negative"
  else
    let
      val {candidates, applications, normalization} = !limits
      fun grow NONE = NONE
        | grow (SOME maximum) =
            SOME (maximum + extra)
              handle Overflow =>
                raise ERR "extend" "work limit overflow"
    in
      limits :=
        (case kind of
             Candidate =>
               {candidates = grow candidates,
                applications = applications,
                normalization = normalization}
           | Application =>
               {candidates = candidates,
                applications = grow applications,
                normalization = normalization}
           | Normalization =>
               {candidates = candidates,
                applications = applications,
                normalization = grow normalization})
    end

(* The limit left at the end is the one before, also where [f] extended
   the budget: what the extension admitted is used up. *)
fun with_at_most (budget as Budget {limits, ...}) kind units f x =
  let
    val (used, limit) = counter budget kind
    fun set limit =
      let val {candidates, applications, normalization} = !limits
      in
        limits :=
          (case kind of
               Candidate =>
                 {candidates = limit, applications = applications,
                  normalization = normalization}
             | Application =>
                 {candidates = candidates, applications = limit,
                  normalization = normalization}
             | Normalization =>
                 {candidates = candidates, applications = applications,
                  normalization = limit})
      end
    val lower =
      case limit of SOME maximum => units < maximum - !used | NONE => true
  in
    if lower then
      (set (SOME (!used + units));
       let val result = f x handle error => (set limit; raise error)
       in set limit; result end)
    else f x
  end

fun raise_after charge error =
  (charge () handle LimitReached _ => (); raise error)

fun checkpoint budget =
  let
    val earlier = usage budget
    fun refusals (Budget {refused,watching,events,parent,...}) =
      let
        val earlier = !refused
        val saved = !events
        fun restore () =
          (refused := earlier; if !watching then events := saved else ())
      in
        restore ::
        (case parent of NONE => [] | SOME ancestor => refusals ancestor)
      end
    val refused = refusals budget
  in
    fn () =>
      let
        val now = usage budget
        fun back kind (units : usage -> int) =
          refund_many budget kind (units now - units earlier)
      in
        back Candidate #candidates;
        back Application #applications;
        back Normalization #normalization;
        List.app (fn restore => restore ()) refused
      end
  end

type charger =
  {candidate : unit -> unit,
   application : unit -> unit,
   normalization : unit -> unit}

val free_charger : charger =
  {candidate = fn () => (), application = fn () => (),
   normalization = fn () => ()}

(* A root charge has only one counter to check. Bind that counter once,
   but read the current limit on every poll: a caller may extend a budget
   or temporarily lower its limit between polls. *)
fun charger (budget as Budget {parent, limits, candidates, applications,
                               normalization, ...}) : charger =
  let
    fun bind kind counter limit =
      case parent of
          SOME _ => (fn () => charge budget kind)
        | NONE => fn () =>
            (case limit (!limits) of
                 NONE => ()
               | SOME n =>
                   if !counter >= n then refuse budget budget kind else ();
             counter := !counter + 1)
  in
    {candidate = bind Candidate candidates #candidates,
     application = bind Application applications #applications,
     normalization = bind Normalization normalization #normalization}
  end

type turn = {poll : charger, candidates : int -> unit,
             left : unit -> int option, flush : unit -> unit}

(* During a private search turn, debit a block on the whole chain and
   spend from that block, returning the unused part before yielding.
   Never reserve past a limit or into overflow. Refuse by the usual
   operation, with every counter up to date (including the other kinds). *)
fun turn_charger private (budget as Budget {parent, ...}) : turn =
  if not private orelse not (isSome parent) then
    {poll = charger budget, candidates = charge_many budget Candidate,
     left = fn () => remaining budget Candidate, flush = fn () => ()}
  else
    let
      val c = ref 0 and a = ref 0 and n = ref 0
      fun give kind unused =
        if !unused = 0 then ()
        else
          (* An interrupted settlement must not return a block twice. *)
          let val units = !unused
          in unused := 0; refund_many budget kind units end
      fun flush () =
        (give Candidate c; give Application a; give Normalization n)
      fun take kind unused units =
        if units < 0 then charge_many budget kind units
        else if !unused >= units then unused := !unused - units
        else
          let
            val need = units - !unused
            val paid = reserve budget kind (Int.max (need, 4096))
          in
            if paid >= need then unused := paid - need
            else (unused := 0; flush (); charge budget kind)
          end
      fun one kind unused () =
        if !unused > 0 then unused := !unused - 1 else take kind unused 1
    in
      {poll = {candidate = one Candidate c, application = one Application a,
               normalization = one Normalization n},
       candidates = take Candidate c,
       left = fn () =>
         Option.map (fn k => k + !c) (remaining budget Candidate),
       flush = flush}
    end

end
