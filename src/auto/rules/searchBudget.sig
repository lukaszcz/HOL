(* Operational work admitted by one automation invocation.  A budget is
   passed explicitly to nested consumers; it is not a diagnostic meter. *)
signature searchBudget =
sig
  datatype kind = Candidate | Application | Normalization

  type limits =
    {candidates : int option,
     applications : int option,
     normalization : int option}

  type usage =
    {candidates : int,
     applications : int,
     normalization : int}

  type budget
  exception LimitReached of kind * usage

  val create : limits -> budget
  val unbounded : unit -> budget
  (* A child has its own limits and charges each unit to every ancestor
     as well; a unit is admitted only if no budget on the chain is
     exhausted. *)
  val child : budget -> limits -> budget
  val usage : budget -> usage
  val limits : budget -> limits
  val available : budget -> kind -> bool
  (* The units the chain still admits; NONE if nothing bounds them. *)
  val remaining : budget -> kind -> int option
  (* Charge before work starts.  A zero limit rejects its first unit.
     Raises LimitReached with the usage of the innermost exhausted budget,
     before any counter changes. *)
  val charge : budget -> kind -> unit
  (* [refused_since budget] marks the present; the function it returns
     gives the last LimitReached the budget has raised since, if any.  A
     charge made inside a side condition's proof needs it: the simplifier
     turns every exception raised there into a failure to prove the
     condition. *)
  val refused_since : budget -> unit -> exn option
  (* During [run owns], [owns e] recognises a LimitReached raised by
     this budget during the scope and not rolled back. Preserve the usage
     record when passing a refusal through an intermediate result. Neither
     ancestors nor children are included. *)
  val with_refusals : budget -> ((exn -> bool) -> 'a) -> 'a
  (* Handle only such refusals escaping [run ()]. *)
  val on_refusal : budget -> (exn -> 'a) -> (unit -> 'a) -> 'a
  (* Also accept a refusal by an ancestor, but only if the failed
     charge passed through this budget. A parent's other children do
     not share the recovery scope. *)
  val on_cutoff : budget -> (exn -> 'a) -> (unit -> 'a) -> 'a
  (* Query such cutoffs even when the work caught them. The query is
     valid within the callback; the innermost account takes precedence. *)
  val with_cutoffs : budget -> ((unit -> exn option) -> 'a) -> 'a
  (* Give back a unit that was charged for work then found needless. *)
  val refund : budget -> kind -> unit
  (* Charge the longest prefix that fits every counter in the chain,
     without a refusal or overflow. Return the number charged. *)
  val reserve : budget -> kind -> int -> int
  (* Equivalent to consecutive charges with no intervening work. *)
  val charge_many : budget -> kind -> int -> unit
  val refund_many : budget -> kind -> int -> unit
  (* Add an allocation to a finite limit; an unbounded dimension remains
     unbounded.  Usage is kept, so a suspended invocation can resume with
     its existing cursors. *)
  val extend : budget -> kind -> int -> unit
  (* [with_at_most budget kind units f x] is [f x], with the limit lowered
     meanwhile so that no more than [units] are admitted. *)
  val with_at_most : budget -> kind -> int -> ('a -> 'b) -> 'a -> 'b

  (* [raise_after charge error] runs [charge], which charges what was done
     until [error] was raised, and raises [error].  So it does where the
     charge is refused: a refusal in place of [error] would hide an
     interrupt or a time limit, and the next charge is refused as well. *)
  val raise_after : (unit -> unit) -> exn -> 'a

  (* [checkpoint budget] marks the present; the function it returns
     refunds what the budget was charged since and forgets what it and its
     ancestors refused, for an attempt whose work is done again. *)
  val checkpoint : budget -> unit -> unit

  (* One charge callback per kind; [free_charger] charges nothing. *)
  type charger =
    {candidate : unit -> unit,
     application : unit -> unit,
     normalization : unit -> unit}
  val free_charger : charger
  val charger : budget -> charger

  (* A private turn owns the whole chain until it flushes. Flush before
     consulting or releasing the budget, even on an exception. *)
  type turn = {poll : charger, candidates : int -> unit,
               left : unit -> int option, flush : unit -> unit}
  val turn_charger : bool -> budget -> turn
end
