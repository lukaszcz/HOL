signature tableauLib =
sig
  include Abbrev

  type proof = blastSearch.proof
  type branch = blastSearch.branch
  type try_result =
    {fullTrace : branch list list,
     result : proof option}

  (* Supplied implications become invocation-local unsafe destruction
     rules; other facts are added as assumptions.  A fact with schematic
     type variables is also a safe introduction rule, so a type exposed
     during tableau search can still use it. *)
  val BLAST_TAC : thm list -> tactic
  (* BLAST_TAC on the given claset in place of the context's: the
     facts are installed and the set formers read as BLAST_TAC does. *)
  val CS_BLAST_TAC : clasetLib.claset -> thm list -> tactic
  val BLAST_DEPTH_TAC : int -> thm list -> tactic
  (* Fixed-depth search with the given claset extended by the safe
     elimination rules the tableau engine needs to decompose a negated
     implication or a negated universal, a caller supplying only its own
     rules, and without the rules declared [notableau]. *)
  val CS_BLAST_DEPTH_TAC : clasetLib.claset -> int -> tactic
  (* Fixed-depth search with an invocation-owned budget.  Unlike the
     tactics above, it searches the goal as it stands, its leading
     universals and implications taken apart by the search at every
     depth; clasimp's tableau stage, its caller, passes goals its safe
     steps have already taken apart.  The successful result has
     completed kernel replay in the supplied context.  A yielded turn
     retains the fixed-depth tableau frontier and its reconstruction
     continuation.  The caller extends the same budget before
     resuming. *)
  val CS_BLAST_DEPTH_RESUMABLE :
    searchBudget.budget -> clasetLib.claset -> int ->
    goal -> Context.t ->
    (goal list * validation) blastSearch.budget_outcome

  (* CS_BLAST_DEPTH_TAC, but where it finds no proof, the reference is
     given the statistics of the search.  Where they say that the depth
     did not cut it, no greater depth finds a proof. *)
  val CS_BLAST_DEPTH_NOTING_TAC :
    blastSearch.statistics option ref -> clasetLib.claset -> int -> tactic
  (* The searches of CS_BLAST_DEPTH_RESUMABLE at the depths above the one
     given, in turn, until one finds a proof or is not stopped by its
     depth.  They yield where the budget is spent. *)
  val CS_BLAST_DEEPER_RESUMABLE :
    searchBudget.budget -> clasetLib.claset -> int ->
    goal -> Context.t ->
    (goal list * validation) blastSearch.budget_outcome

  val depth_limit : int ref

  (* Fixed-depth tableau search only, with no reconstruction.  The result
     holds the recorded proof and the branch states at every search step. *)
  val tryIt : int -> thm list -> goal -> try_result
end
