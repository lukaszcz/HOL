signature blastTerm =
sig
  (* This destructive term representation is private to the blast
     implementation.  In particular, it must not be put in clasetMeta's
     persistent stores or shared with the classical search engine. *)
  datatype term =
      Const of KernelSig.kernelname * term list
    | Skolem of string * term option ref list * term
    | Fvar of string * term
    | Goal
    | False
    | Var of term option ref * term
    | Bound of int
    | Abs of string * term
    | $ of term * term
  (* An unknown, a Skolem and a free variable carry their type, encoded
     as a prototerm: a type operator is a constant applied to its
     arguments, a rigid type variable an [Fvar] and a flexible one an
     unknown.  A type-level atom, an atom whose type is not known and
     one that cannot head an application (see blastRule.can_head) carry
     [untyped].  A constant carries its type instantiation, the encoded
     types for its generic type's [Type.type_vars], in order. *)
  val untyped : term

  type var = term option ref
  type state

  (* A constant's generic type and its type variables, in the order its
     arguments instantiate them.  Raises HOL_ERR for no constant. *)
  val generic_info :
    KernelSig.kernelname -> Type.hol_type * Type.hol_type list
  (* A HOL type as a prototerm, its type variables as [variable] gives,
     polling at each type it reaches. *)
  val encodeTypeWith :
    (unit -> unit) -> (Type.hol_type -> term) -> Type.hol_type -> term

  val mkGoal : term -> term
  val isGoal : term -> bool

  val newState : unit -> state
  val trailSize : state -> int
  (* Newest assignment first; used by blast's pruning test. *)
  val trailVars : state -> var list
  val clearTo : state -> int -> unit
  (* As clearTo, calling the hook once after each restored assignment.  This
     is used only by measured exception cleanup; ordinary state and rollback
     carry no instrumentation. *)
  val clearToWith : (unit -> unit) -> state -> int -> unit
  (* Normal measured rollback polls before each trail item.  If a poll raises,
     the remaining rollback is completed without callbacks before the exact
     exception is propagated. *)
  (* The assignments on the trail since a mark, and the trail put back to
     that mark with those assignments made again. *)
  val assignmentsSince : state -> int -> (var * term option) list
  val restoreAssignments :
    state -> int * (var * term option) list -> unit
  val clearToMeasured :
    (unit -> unit) -> state -> int -> unit
  (* Internal ownership-aware variant.  The cleanup callback receives the
     exception, state and target mark after a checkpoint raises.  It may
     decline restoration only when every term reachable from the state is
     owned by the abandoning caller. *)
  val clearToMeasuredWith :
    (exn -> state -> int -> unit) ->
    (unit -> unit) -> state -> int -> unit

  val rand : term -> term
  val sharedArgument : term -> term -> bool
  val list_comb : term * term list -> term
  val strip_comb : term -> term * term list
  val head_of : term -> term

  val aconv : term * term -> bool
  val aconvMeasured : (unit -> unit) -> term * term -> bool
  val mem_var : var * var list -> bool
  val add_term_vars : term * var list -> var list
  val add_terms_vars : term list * var list -> var list
  val vars_in_vars : var list -> var list
  val add_term_vars_measured :
    (unit -> unit) -> term * var list -> var list
  val add_terms_vars_measured :
    (unit -> unit) -> term list * var list -> var list
  val vars_in_vars_measured : (unit -> unit) -> var list -> var list

  val incr_boundvars : int -> term -> term
  val subst_bound : term * term -> term
  val incr_boundvars_measured : (unit -> unit) -> int -> term -> term
  val loose_bnos_measured : (unit -> unit) -> term -> int list
  val subst_bound_measured :
    (unit -> unit) -> term * term -> term

  val norm : term -> term
  val normMeasured : (unit -> unit) -> term -> term
  val wkNorm : term -> term
  val varOccur : var -> term -> bool
  val varOccurMeasured : (unit -> unit) -> var -> term -> bool

  (* [vars] are variables local to the freshly converted rule.  Their
     assignments are deliberately off-trail; branch-variable assignments
     are trailed and are rolled back if unification fails.  A typed
     unknown is assigned only a value whose type unifies with its own,
     on the same terms. *)
  val unify : state -> var list * term * term -> bool
  (* Whether [unify] could succeed on the two terms, as they are or once
     their unknowns have values: false only where their rigid structure
     differs, so a true can still fail. *)
  val mightUnify : term * term -> bool
  val mightUnifyMeasured : (unit -> unit) -> term * term -> bool
  (* SOME n only if [mightUnify] is false and unification fails with
     n checkpoints and no assignments, regardless of the values of
     the arguments. *)
  val clashCost : term * term -> int option
  val unifyMeasuredWith :
    (exn -> state -> int -> unit) ->
    (unit -> unit) -> state -> var list * term * term -> bool
end
