signature linarithLib =
sig
  include Abbrev

  type linarith_config = linarithData.linarith_config
  val default_config : linarith_config

  val LINARITH_TAC : thm list -> tactic
  val SIMPLE_LINARITH_TAC : thm list -> tactic
  val CFG_LINARITH_TAC : linarith_config -> thm list -> tactic
  (* These share the caller's budget through splitting and replay.
     A work cutoff raises searchBudget.LimitReached with its usage;
     callers may extend the budget and retry the one-shot tactic. *)
  val LINARITH_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic
  val SIMPLE_LINARITH_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic
  val CFG_LINARITH_TAC_BUDGETED :
    searchBudget.budget -> linarith_config -> thm list -> tactic

  val LINARITH_PROVE : term -> thm
  val LINARITH_CONV : conv

  datatype budget_outcome =
      LinarithProved of thm
    | LinarithExhausted
    | LinarithLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* The full splitting search shares one invocation budget with every
     nested certificate search and guard proof.  The explicit context
     lets it run inside another proof without installing an ambient
     context override. *)
  val LINARITH_PROVE_BUDGETED_IN :
    Context.t -> searchBudget.budget -> term -> budget_outcome

  (* Name of the merged fragment the LINARITH_ss constructors install. *)
  val linarith_fragment_name : string
  (* Name of the solver linarith_solver and its variants carry. *)
  val linarith_solver_name : string
  val CACHED_LINARITH : thm list -> conv
  (* The reducer (of LINARITH_ss and its variants) decides from fewer
     context theorems than linarith_solver searches: the arithmetic
     literals among them, and of those with free variables only the
     ones with hypotheses, so not the instance |- 0 < FACT n.  It is
     offered every boolean subterm, and a lemma given to the simplifier
     over free variables would decide the terms that spell its own
     statement. *)
  val LINARITH_REDUCER : Traverse.reducer
  val LINARITH_ss : simpLib.ssfrag
  val LINARITH_ss_with : thm list -> simpLib.ssfrag
  (* The facts installed with LINARITH_ss_with. LINARITH_ss itself has
     no fixed facts. Other procedures give NONE. *)
  val reducer_facts : Traverse.reducer -> thm list option
  (* LINARITH_ss with the given reducer in the place of its own. *)
  val LINARITH_ss_by : Traverse.reducer -> simpLib.ssfrag
  (* A pair of arithmetic literals the solver can refute jointly
     after negating them. The reducer still asks about literals only. *)
  val arithmetic_alternatives : term -> bool
  (* The solver searches the facts among the conjuncts of the
     simplifier's context theorems -- assumptions and the theorems the
     simplifier was given.  A rule is not searched: a theorem with a
     universal quantifier to instantiate (a positive !, a negative ?),
     or one with free variables and no hypotheses unless it is an
     arithmetic literal.  So an instance |- 0 < FACT n is used, and
     neither |- !n. 0 < FACT n nor |- ~P xs [] is. *)
  val linarith_solver : Traverse.ssolver
  val linarith_solver_with_facts : thm list -> Traverse.ssolver
  (* These closures charge the owning invocation for arithmetic search and
     replay inside simplification.  The values above are unbudgeted and
     share the calling thread's result cache. *)
  val LINARITH_REDUCER_BUDGETED :
    Context.t -> searchBudget.budget -> Traverse.reducer
  val LINARITH_ss_budgeted :
    Context.t -> searchBudget.budget -> simpLib.ssfrag
  val linarith_solver_budgeted :
    Context.t -> searchBudget.budget -> Traverse.ssolver
  val clear_linarith_caches : unit -> unit
  (* Whether the relation is the order or the strict order of a
     registered carrier: every literal of it is decided here, so a
     procedure that also reasons about orders can leave it alone. *)
  val decides_relation : term -> bool
end
