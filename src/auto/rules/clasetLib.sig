signature clasetLib =
sig
  include Abbrev

  type rulekind = clasetRules.rulekind
  type rulespec = clasetRules.rulespec
  type tag = clasetRules.tag
  type brl = clasetRules.brl
  type info = clasetRules.info

  type claset
  type claset_part

  (* A declaration as the retrieval paths return it.  [info] holds the
     rule forms clasetRules.ext_info derived when the rule was declared,
     so an engine reads them here instead of re-deriving them from [thm]
     on every goal expansion. *)
  type aesop_rule =
    {name : string, spec : rulespec, thm : thm, info : info}

  val empty_cs : claset

  val add_rule : rulespec -> string * thm -> claset -> claset

  (* Adds a rule a library derived from a user declaration.  Behaves as
     add_rule, but warns about nothing -- the caller never named the rule,
     and invocation-scoped tactics would warn on every goal -- and a rule
     duplicating an installed rule of the same kind is added rather than
     dropped, so each declaration owns the rules derived from it and
     retracting one leaves another's in place.  A name already in use is
     still refused, silently. *)
  val add_derived_rule : rulespec -> string * thm -> claset -> claset

  (* add_rule of each rule in turn, all under the one spec. *)
  val add_rules : rulespec -> (string * thm) list -> claset -> claset
  val add_selims : (string * thm) list -> claset -> claset
  val remove_rule : string -> claset -> claset
  (* restate_rules restate cs restates each rule of cs whose statement
     restate gives a new one, under the rule's name and spec and in its
     place among the rules; a statement the rule's kind cannot take
     leaves the rule as it was. *)
  val restate_rules : (thm -> thm option) -> claset -> claset
  val merge_cs : claset * claset -> claset
  (* [merge_cs_below gap (cs, rules)] merges a claset of plain rules,
     with no wrappers and no distinctness table, numbering its rules from
     [gap] below cs's next free index, which stays as it was: up to [gap]
     rules declared afterwards rank as if declared before the merge
     ([clasetRules.merge_decls_below]). *)
  val merge_cs_below : int -> claset * claset -> claset
  (* Whether no rule of cs has the name or the statement of a rule of
     [rules]: [merge_cs (cs, rules)], for rules of distinct names and
     statements, then declares every one of them and warns of none. *)
  val merges_freely : claset * claset -> bool

  (* The claset of the context a tactic is run in; the_claset is that of
     the ambient context. *)
  val the_claset_of : Context.t -> claset
  val the_claset : unit -> claset
  val export_rule : rulespec -> string -> unit
  val temp_add_rule : rulespec -> string * thm -> unit
  (* The global claset always carries the rules derived from TypeBase:
     constructor injectivity and the distinctness handles, named with the
     reserved "__claset_tyinfo_" prefix.  [delrule] and [temp_delrule] on
     such a name warn and change nothing, and [delrule] records no delta,
     so the result does not depend on when the claset is first forced.
     Drop one per call with [Del], or locally with [remove_rule] and
     [with_claset].  [augment_claset] takes an arbitrary function and is
     not checked: a removal of these rules through it is undone by the
     next TypeBase catch-up, and does nothing before the first demand. *)
  val delrule : string -> unit
  val temp_delrule : string -> unit
  val augment_claset : (claset -> claset) -> unit

  val with_claset : claset -> ('a -> 'b) -> ('a -> 'b)

  val add_safe_wrapper : string * NTactical.wrapper -> claset -> claset
  val add_unsafe_wrapper : string * NTactical.wrapper -> claset -> claset
  val app_safe_wrappers : claset -> NTactical.ntactic -> NTactical.ntactic
  val app_unsafe_wrappers : claset -> NTactical.ntactic -> NTactical.ntactic
  val has_wrappers : claset -> bool
  (* Unlike arbitrary wrappers, these combinators cannot inspect a
     successful safe step or replace one with a different result. *)
  val has_opaque_wrappers : claset -> bool
  val add_unsafe_alternatives :
    string * NTactical.ntactic * NTactical.ntactic -> claset -> claset
  val add_safe_fallback : string * NTactical.ntactic -> claset -> claset

  (* Declarations with a matching derived conclusion, in [rules_of] order.
     Classical replay checks the hypotheses and chooses the matching variant
     among the plain, swapped, and duplicated forms. *)
  val rules_for_derived_concl : claset -> term -> aesop_rule list
  (* A plain or swapped rule of the claset with its premises in the
     order its declaration states them ([clasetRules.stated_rule]); any
     other theorem as it is.  The tableau attempts a postponed premise where
     it is stated, against the branch, before reflexivity. *)
  val stated_rule : claset -> thm -> thm
  (* The length of rules_of, without enumerating the declarations. *)
  val rule_count : claset -> int
  (* Every declaration of the claset, in canonical declaration order. *)
  val rules_of : claset -> (rulespec * (string * thm)) list
  (* The claset's Norm declarations: [rules_of] filtered by kind,
     precomputed for the aesop normalisation phase, which applies all of
     them to every goal instead of retrieving by goal shape. *)
  val norm_rules : claset -> aesop_rule list
  val pp_claset : claset Parse.pprinter

  val safe0_part : claset -> claset_part
  val safep_part : claset -> claset_part
  val unsafe_part : claset -> claset_part
  val dup_part : claset -> claset_part
  (* Whether this partition can generate lazy constructor clashes. *)
  val has_distinct_rules : claset_part -> bool
  (* The query, read through its view, asks the static net
     ([clasetNet.unifyViewMeasured]); the record, if any, is the query for
     lazy constructor pairs: the term, its genuine metas, and which type
     variables are schematic.  [checkpoint] runs before each unit of
     retrieval work; [derive] runs once before each constructor pair not
     yet derived and cached in the claset. *)
  val unify_elim_candidates_with :
    {checkpoint : unit -> unit, derive : unit -> unit} ->
    claset_part -> ('a -> 'a clasetNet.view) -> 'a ->
    {q : term, qvars : term HOLset.set, flexible_type : hol_type -> bool}
      option ->
    (tag * brl) list
  (* As above, without consulting or populating the constructor-pair
     cache. The checkpoint count is independent of previous calls. *)
  val unify_elim_candidates_fresh :
    {checkpoint : unit -> unit, derive : unit -> unit} ->
    claset_part -> ('a -> 'a clasetNet.view) -> 'a ->
    {q : term, qvars : term HOLset.set, flexible_type : hol_type -> bool}
      option ->
    (tag * brl) list
  val unify_intro_candidates_measured :
    (unit -> unit) -> claset_part -> ('a -> 'a clasetNet.view) -> 'a ->
    (tag * brl) list
  (* A rule prepared for freshening: the theorem, its type variables and
     the variables of its universal prefix, with the body under it.  An
     entry carries one only for an indexed theorem that canonicalisation
     left unchanged. *)
  type prepared_form =
    {theorem : thm, types : hol_type list, variables : term list,
     body : term}
  val prepare_form : thm -> prepared_form
  type prepared_rule = prepared_form Portable.HOLSusp.susp
  type classical_entry = (tag * brl) * prepared_rule option
  (* The main duplicating rules whose key reads a pair of unknowns,
     and a witness introduction, if registered. Empty above 64 entries. *)
  type reader_entry = {pat : term, patvars : term HOLset.set} *
                      (thm * classical_entry)
  val pair_readers : claset -> (thm * classical_entry) option *
                               reader_entry list
  (* Intro candidates for every conclusion term and elim candidates for
     every assumption term, sorted together by tag.  [query_metas],
     [schematic] (the free variables unification may assign),
     [flexible_type] and [derive] (on constructor-pair cache misses) are
     used only when [unify] is set. *)
  val prepared_classical_candidates :
    {unify : bool, derive : unit -> unit,
     query_metas : term -> term HOLset.set, schematic : term -> bool,
     flexible_type : hol_type -> bool} ->
    claset_part ->
    {conclusion : term list, assumptions : term list list} ->
    classical_entry list

  (* The rules with no subgoals that the formulas reach where an unknown
     applied to arguments, as [schematic] names the unknowns, meets any
     stored subterm.  In the order of [prepared_classical_candidates]. *)
  val closing_classical_candidates :
    (term -> bool) -> claset_part ->
    {conclusion : term list, assumptions : term list list} ->
    classical_entry list

  (* The rules of a partition that conclude a universal, opened, that a
     spelling of the conclusion reaches, sorted by tag.  Each comes with
     the number of the universal's variables, which are the last of the
     rule's own.  A search opens a universal before it tries most rules,
     so where the goal was one, these are the rules it met whole: they
     apply where the variables become names the goal introduced. *)
  val opened_candidates :
    (term -> bool) -> claset_part -> term list -> (int * classical_entry) list

  (* Aesop retrieval is unification-based and retains each declaration's
     complete rulespec.  Target candidates comprise Intro rules;
     hypothesis candidates comprise Elim, Dest, and Forward rules.  Safe
     rules precede unsafe rules.  Within those groups the order is
     classical candidate order, and decreasing success percentage (NONE
     counting as 50) followed by classical candidate order, respectively.
     Hypothesis candidates include the lazy constructor-clash rules. *)
  val aesop_target_rules :
    claset -> {q : term, qvars : term HOLset.set} -> aesop_rule list
  (* The checkpoint runs before each step of constructor-pair enumeration
     and derivation; the net query itself is not measured. *)
  val aesop_hyp_rules_measured :
    (unit -> unit) -> claset ->
    {q : term, qvars : term HOLset.set, flexible_type : hol_type -> bool} ->
    aesop_rule list

  val SIntro : thm -> thm
  val Intro : thm -> thm
  val SElim : thm -> thm
  val Elim : thm -> thm
  val SDest : thm -> thm
  val Dest : thm -> thm
  val Simp : thm -> thm
  val Iff : thm -> thm
  val Norm : thm -> thm
  val Forward : thm -> thm
  val SForward : thm -> thm
  val Del : string -> thm

  val destSIntro : thm -> thm option
  val destIntro : thm -> thm option
  val destSElim : thm -> thm option
  val destElim : thm -> thm option
  val destSDest : thm -> thm option
  val destDest : thm -> thm option
  val destSimp : thm -> thm option
  val destIff : thm -> thm option
  val destNorm : thm -> thm option
  val destForward : thm -> thm option
  val destSForward : thm -> thm option
  val destDel : thm -> string option

  datatype marker_payload = Theorem of thm | DeleteName of string
  type marker_info =
    {name : string, spec : rulespec option, payload : marker_payload}
  val marker_of : thm -> marker_info option

  val process_claset_tags : thm list -> claset -> claset * thm list

  (* [transport_rules {safe_only} base effective] lists base's
     declarations effective still has, then effective's marker
     declarations; with safe_only, only the safe ones.
     [prepare_transported_rule rule th] derives th's
     rule forms under rule's spec and returns a function adding th, as a
     derived rule, under a given name -- or NONE if th falls in another
     safe class (Safe0/SafeP) than rule. *)
  type transport_rule
  val transport_rules :
    {safe_only : bool} -> claset -> claset -> transport_rule list
  val transport_rule_theorem : transport_rule -> thm
  (* The premise the rule's canonical form keeps whole. *)
  val stored_rule_exemption : transport_rule -> clasetRules.spine_exemption
  (* The premise a view of the rule keeps whole.  A safe rule's view
     keeps the one its canonical form keeps (clasetRules.exemption_of):
     split, a conjoined major premise would be consumed one conjunct at
     a time by a step never undone, and a subgoal proving the others
     would have lost the consumed one.  An unsafe rule's view keeps none,
     so a major premise the simpset unfolds into a conjunction still
     meets the assumptions its conjuncts become; backtracking undoes a
     step that consumed too little. *)
  val transport_rule_exemption :
    transport_rule -> clasetRules.spine_exemption
  val prepare_transported_rule :
    transport_rule -> thm -> (string -> claset -> claset) option

  (* The first name of the form "<prefix><n>", with n at least [from],
     that no declaration in the claset uses.  Invocation-scoped rules --
     from marker arguments and supplied facts -- are named this way, so
     that such a rule can never collide with a user declaration. *)
  val fresh_rule_name : {prefix : string, from : int} -> claset -> string
  (* In an insertion-only batch, reuse the returned suffix as [from]. *)
  val fresh_rule_name_indexed :
    {prefix : string, from : int} -> claset -> string * int

  type simp_arg_split =
    {simp_rules : thm list,
     iff_rules : thm list,
     simp_controls : thm list,
     rest : thm list}
  (* Splits the arguments into Simp- and Iff-marked theorems (unwrapped),
     other markerLib directives such as Split/ExclX (unchanged), and the
     rest, each in input order.  Builds no simpset. *)
  val classify_simp_args : thm list -> simp_arg_split

  (* Assemble the classical rules and inserted facts for one tactic
     invocation.  Engines insert the facts with INSERT_FACTS_TAC, lifting it
     into their own tactic representation where necessary. *)
  val invocation_claset : claset -> thm list -> claset * thm list

  (* [extend] is given the context the invocation's tactic is applied
     in.  [steps] are those of the simpset's rewrites. *)
  type 'a invocation_simpset =
    {base : 'a,
     extend :
       {iff_prefix : string, simp_rules : thm list, iff_rules : thm list,
        claset : claset, simpset : 'a, context : Context.t} ->
       claset * 'a,
     steps : 'a -> typeReach.steps list}

  (* Safe consumers insert each literal fact.  Search consumers declare
     each implication's schematic view as an unsafe Dest rule and insert
     only the other facts and the implications the claset declines; a
     goal that reading leaves open is read again with the implications
     inserted (see closing_retry).  Tableau consumers also declare a
     schematic Intro view of an inserted fact with loose type variables:
     a safe one, or for an implication, whose premises become goals, an
     unsafe one, if the search can meet it at types it has no copy at.
     All routes share one invocation fact environment. *)
  datatype fact_consumer = SafeFacts | SearchFacts | TableauFacts

  (* [closing_retry {own_budget} first retry] runs [first]; where it
     leaves goals or fails with HOL_ERR, [retry goal] may name a second
     reading, whose answer is taken only if it closes the goal.
     Otherwise the first answer or failure stands.  The second reading has
     a work budget of its own, fixed in size, and one that spends it does
     not close the goal.  Nor does one that spends [own_budget], the
     budget the call has allocated.  LimitReached of any other budget,
     the call's caller's, passes on. *)
  val closing_retry :
    {own_budget : searchBudget.budget option} ->
    tactic -> (goal -> tactic option) -> tactic

  (* The budget of the second reading a search belongs to: a search that
     has no limit of its own is to charge it.  A search the user asked
     for has none. *)
  val reading_budget : Context.t -> searchBudget.budget option
  (* [simplifying_in_reading budget f ctxt] is [f ctxt], whose
     normalizations are charged to [budget], and which also charges them
     to the budget of the reading and ends when that is spent.  A call
     within [f] adds no second charge. *)
  val simplifying_in_reading :
    searchBudget.budget -> (Context.t -> 'a) -> Context.t -> 'a
  (* Says that a goal of the second reading, if one is under way, is
     closed: the simplifications of the next may take as much as those of
     the first could. *)
  val goal_closed : Context.t -> unit
  (* Whether that budget has refused a charge. *)
  val reading_ended : Context.t -> bool

  (* How the invocation with this environment reads its implications in
     this context: as rules, inserted as premises only, or inserted and
     used as rules and rewrites as well. *)
  datatype fact_reading =
    FactRules | FactPremises | FactPremisesAndRules
  val fact_reading : clasetFacts.environment -> Context.t -> fact_reading
  (* The facts that are premises and nothing else in FactPremises. *)
  val assumed_only : clasetFacts.fact -> bool

  (* The hypotheses of the theorems an invocation was given.  A step
     through one of the theorems keeps them as hypotheses of the proof, and
     the parameters the search makes avoid their free variables. *)
  val assumed_hypotheses : term list Context.Data.slot
  (* The tactic with those of the given theorems among them; the marks a
     simplifier argument carries as hypotheses say nothing.  The theorem it
     proves has a hypothesis that the goal assumes in another spelling, up
     to beta, eta and pairs, as the goal spells it. *)
  val assuming : thm list -> tactic -> tactic

  (* The free variables of the goal the outermost invocation was given, or
     NONE outside of one. *)
  val posed_names :
    term HOLset.set Portable.HOLSusp.susp option Context.Data.slot

  (* The fact environment belongs to the tactic application and retains
     the original theorems alongside lazily demanded schematic views. *)
  val with_invocation_fact_env :
    {iff_prefix : string,
     extra_markers : thm list -> claset -> claset * thm list,
     consumer : fact_consumer} ->
    (claset -> 'a option -> thm list ->
     clasetFacts.environment -> tactic) ->
    claset -> 'a invocation_simpset option -> thm list -> tactic
  val with_invocation_fact_env_budgeted :
    {own_budget : bool} -> searchBudget.budget ->
    {iff_prefix : string,
     extra_markers : thm list -> claset -> claset * thm list,
     consumer : fact_consumer} ->
    (claset -> 'a option -> thm list ->
     clasetFacts.environment -> tactic) ->
    claset -> 'a invocation_simpset option -> thm list -> tactic

  (* The extra_markers of an engine with no marker vocabulary of its own:
     every fact is passed on unchanged. *)
  val no_extra_markers : thm list -> claset -> claset * thm list

  (* Inserts the facts so that they appear in the assumption list in the
     order given.  They occupy the most-recent end, ahead of the goal's own
     assumptions, which is what the classical engines' recency tie-break and
     FIRST_ASSUM see first; Isabelle's cut_facts_tac instead makes them the
     first premises, so a traversal that starts from the oldest assumption
     -- asm_full_simp's, for one -- reaches them last rather than first.

     A fact carrying a type variable the goal never mentions is
     inserted at the instances the goal determines for it, and as
     written where it determines none.  Genuine free variables in the
     original theorem that are shared with the goal keep their types;
     quantified variables are freshly specialized and never classified
     as fixed by a coincidentally equal goal-variable name.  Hypothesis
     support keeps its types.  A fact whose type variables all occur in
     the goal is inserted as written, followed by the instances the goal
     determines.  An assumption's type variables are fixed, where
     Isabelle's [using] leaves a fact's schematic and instantiates them
     per use, so a fact may contribute more than one assumption, one per
     distinct instance. *)
  val INSERT_FACTS_TAC : thm list -> tactic
  (* The compatibility insertion path charged to an invocation budget.
     Subterm and match attempts charge Candidate, theorem instances
     charge Normalization, and admitted assumptions charge Application.
     A limit is raised before the next unit of work starts. *)
  val INSERT_FACTS_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic

  (* The persistent form of a rule name, as recorded in the claset delta
     stream: a bare name (taken in the current theory) or "Thy.Name"
     becomes the "Thy$Name" key; a name containing "$", or with more than
     one ".", is returned unchanged.  No theorem lookup is made. *)
  val normalise_rule_name : string -> string

  (* A contribution must be pure and deterministic.  Its result for a given
     tyinfo may be evaluated more than once; invocation count and timing are
     not API guarantees. *)
  val register_tyinfo_contribution :
      string * (TypeBasePure.tyinfo -> (rulespec * (string * thm)) list)
      -> unit

  val iff_rules :
    string -> thm -> (rulespec * (string * thm)) list
  (* The names [iff_rules stem theorem] gives its rules, read off the
     statement without deriving them. *)
  val iff_rule_names : string -> thm -> string list
  (* The stem of the rules an [iff] declaration of a theorem derives. *)
  val iff_stem : string -> string
  (* Removes a theorem's own rule and the rules an [iff] declaration of
     it derives. *)
  val remove_declaration : string -> thm -> claset -> claset
  (* The spec and duplicate-recognition statement of each rule
     [remove_declaration] would remove from the claset. *)
  val declaration_entries :
    string -> thm -> claset -> (rulespec * term) list

  val claset_config : {hyp_subst_tac : tactic, size_of : goal -> int}
end
