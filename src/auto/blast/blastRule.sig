signature blastRule =
sig
  type hol_term = Term.term
  type hol_type = Type.hol_type
  type thm = Thm.thm
  type goal = Abbrev.goal
  type pterm = blastTerm.term
  type var = blastTerm.var

  datatype origin =
      Stored of {is_elim : bool, theorem : thm}
    | ImpIntro
    | AllIntro

  (* What reconstruction needs to state a stored rule's step in the
     kernel: the rule's canonical outer variables, the cells standing for
     them and for its type variables, and, for an elimination, the
     variable its conclusion is.  The cells of a copy are paired with the
     source's only when a proof asks for them. *)
  type cells = {terms : pterm list, types : (hol_type * pterm) list}
  type instance =
    {outer : hol_term list,
     cells : cells Portable.HOLSusp.susp,
     conclusion : hol_term option}

  (* Where a rule's cells come from.  A converted rule holds them, with
     the Skolems standing for each premise's binders; a copy holds the
     rule it copied, whose cells sit where the copy's do; a rotation holds
     the rule it rotated. *)
  datatype provenance =
      Converted of {instance : instance option, eigens : pterm list list}
    | Copied of
        {pattern : pterm, premises : pterm list list, source : provenance}
    | Rotated of {index : int, source : provenance}

  type tableau_rule =
    {origin : origin,
     pattern : pterm,
     premises : pterm list list,
     (* Parallel to premises.  SOME n records the typed elimination
        antecedent ~F which tableau conversion hides after n visible
        antecedents; exact replay still retains that assumption. *)
     hidden_assumptions : int option list,
     provenance : provenance}

  (* blast.trace.  A search is given its level, which the tactics read
     from their context with traceUtil.level_of. *)
  val tracer : traceUtil.tracer

  (* A cache belongs to one tableau search.  Cached rule templates that
     hold variables or Skolems are copied on retrieval because their
     variables are mutable.  It is made with the search's blast.trace
     level, at which the search is told of the elimination rules it
     cannot use.  [templatesTaken] counts the rule templates its
     acquisitions take, converted for it or kept from an earlier
     search. *)
  type cache
  val newCache : traceUtil.level -> cache
  (* Neither consult nor warm global rule-conversion tables. *)
  val privateCache : traceUtil.level -> cache
  val templatesTaken : cache -> int
  val hitCount : cache -> int
  (* Collect a certificate of the external reads of one fresh search.
     NONE if it warmed a template, used fresh names, or encountered
     any unsupported query. *)
  val observe : cache -> unit -> (clasetLib.claset -> bool) option
  val forget : cache -> unit

  (* HOL4 goals have no schematic term variables.  Thus the four TRANS
     failures in Isabelle's fromSubgoal are vacuous here: free term
     variables become nullary Skolems and free type variables stay rigid. *)
  val fromGoalTerm : hol_term -> pterm
  (* The spelling a search gives a formula: the membership crossing at
     formula positions and inside set formers, after the goal reduction.
     A rule is spelt with its own variables as holes; a goal has none. *)
  val crossed_conv_with : (hol_term -> bool) -> Abbrev.conv
  val crossed_conv : Abbrev.conv
  (* A goal in that spelling.  It takes inferences, and is the same for
     every search of the goal. *)
  type crossed_goal
  val crossed_goal : goal -> crossed_goal
  (* The goal's free variables are translated once per search, to
     Skolems no rule copy renames: a rule whose hypotheses fix one meets
     it as the same term, in any premise or conclusion.  The goal comes
     first, then the assumptions the oldest first. *)
  val initialBranch : cache -> crossed_goal -> pterm list
  val initialBranchMeasured :
    (unit -> unit) -> cache -> crossed_goal -> pterm list
  (* For a single search with a stop predicate, cross each formula
     after the checkpoint that admits it. *)
  val initialGoalMeasured : (unit -> unit) -> cache -> goal -> pterm list

  (* Conversion hooks are public for focused tests and diagnostics.  Normal
     clients acquire clauses through safeRules and unsafeRules. *)
  val convertIntro : cache -> var list -> thm -> tableau_rule
  val convertElim : cache -> var list -> thm -> tableau_rule option

  (* A formula's rules in the order the search tries them, as templates
     converted when the sequence reaches them.  The search tries a rule by
     its [copy], which it makes with the variables as they were when it
     acquired the rules. *)
  type template
  type offer = {rules : template seq.seq, copy : template -> tableau_rule}
  (* The pattern every copy of the template has, up to its own cells and
     Skolems. *)
  val templatePattern : template -> pterm
  val safeRules :
    cache -> clasetLib.claset -> var list -> pterm -> offer
  val unsafeRules :
    cache -> clasetLib.claset -> var list -> pterm -> offer
  val hasUnsafeRules :
    cache -> clasetLib.claset -> var list -> pterm -> bool
  (* Whether the rules for a formula include the search's own step for a
     universal or an implication to prove, which safe rules do. *)
  val has_pseudo_rules : bool -> pterm -> bool
  (* Offer just the built-in introductions of a goal. *)
  val introductions :
    (unit -> unit) -> cache -> var list -> pterm -> offer

  (* Search monitoring is deliberately confined to these measured rule
     acquisition entry points.  candidate records a tagged rule presented
     for conversion, conversion records the start of that conversion, and
     checkpoint may cooperatively interrupt net edges and result appends,
     ordering/partitioning, canonical theorem and HOL/type translation,
     quantified/bound-variable conversion, or cache-template copying.
     Individual kernel and persistent map/set operations remain indivisible.
     Acquisition polls before invoking either counter hook. *)
  type monitor =
    {candidate : unit -> unit,
     conversion : unit -> unit,
     checkpoint : unit -> unit}
  val safeRulesMeasured :
    monitor -> cache -> clasetLib.claset -> var list -> pterm -> offer
  val unsafeRulesMeasured :
    monitor -> cache -> clasetLib.claset -> var list -> pterm -> offer
  val hasUnsafeRulesMeasured :
    monitor -> cache -> clasetLib.claset -> var list -> pterm -> bool

  (* Premises that share an unbound variable are not independent for a
     search that attempts their branches in order: the branch attempted
     first decides the shared variable and its sibling inherits that
     decision.  [rotatePremises k rule] restates the rule with its premises
     rotated cyclically so that premise [k] leads, so a search may attempt
     the split in another order.  The stored theorem is permuted with the
     premises, which keeps a recorded application replayable subgoal by
     subgoal.  NONE when [k > 0] and the rule has no stored theorem. *)
  val rotatePremises : int -> tableau_rule -> tableau_rule option

  (* A rule's instance and premise Skolems in its own cells. *)
  val resolveProvenance :
    tableau_rule -> {instance : instance option, eigens : pterm list list}
  (* The cells a proof leaves unassigned, each read as one value for a
     whole replay: ARB at the type its occurrences agree on, bool where
     nothing constrains it.  [inferUnassigned] meets an instance's values
     at their stated types, whose type variables [types] pairs with the
     cells instantiating them; raises HOL_ERR where no types agree. *)
  type unassigned
  val newUnassigned : unit -> unassigned
  val inferUnassigned :
    unassigned ->
    {skolem : string -> hol_term, fvar : string -> hol_term} ->
    {types : (hol_type * pterm) list, values : (hol_type * pterm) list} ->
    unit
  (* The HOL type a type prototerm encodes. *)
  val holType : unassigned -> pterm -> hol_type
  (* The HOL term of a prototerm at the expected type, its Skolems and
     free variables read through the functions given.  Raises HOL_ERR
     where no HOL term fits. *)
  val holTerm :
    unassigned ->
    {skolem : string -> hol_term, fvar : string -> hol_term} ->
    hol_type -> pterm -> hol_term
  (* The goal's free variables and those fixed by rule hypotheses, by
     the fresh names of their Skolems and Fvars. *)
  val goalFrees : cache -> (string, hol_term) Redblackmap.dict
end
