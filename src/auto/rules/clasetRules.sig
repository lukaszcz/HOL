signature clasetRules =
sig
  type term = Term.term
  type thm = Thm.thm
  type thname = KernelSig.kernelname

  datatype rulekind = Intro | Elim | Dest | Forward | Norm
  (* For unsafe Intro, Elim, Dest, and Forward rules, [prio] is a
     predicted success percentage in the range 1--100; NONE means 50.
     For Norm rules it is an integer penalty (any integer, with the
     built-in simplifier at zero), and NONE means zero.  For safe rules
     it is a weight, a natural number that orders the rule among the
     safe rules in place of its number of subgoals; NONE means that
     number. *)
  type rulespec = {kind : rulekind, safe : bool, prio : int option}
  (* [weight] orders the candidates; [subgoals] is the number of
     subgoals the rule leaves, which also decides whether a safe rule
     closes a goal outright. *)
  type tag = {weight : int, subgoals : int, index : int}
  type brl = bool * thm
  type rl = thm * thm option
  (* [postponed] lists the positions, in the rules of [rl] and [dup_rl]
     but not in their swapped forms, of the equation premises that
     reflexivity closes and that were moved behind a premise stated after
     them.  Where it was stated, such a premise is attempted against the
     assumptions alone.

     [opened] is given for an introduction rule that concludes a
     universal and is still of use once that is opened: the rule of [rl]
     and the one of [dup_rl] with that universal's variables bound last
     among their own, and how many they are.  See
     [clasetLib.opened_candidates]. *)
  type opened = {rule : thm, dup_rule : thm, variables : int}
  type info =
    {rl : rl, dup_rl : rl, postponed : int list, opened : opened option}
  type decl =
    {name : string, spec : rulespec, tag : tag, info : info, orig : thm}

  type canonical =
    {thm : thm, patvars : term HOLset.set, prems : term list, concl : term}

  (* Rename [vars] apart from the free variables of the theorem's
     hypotheses, so that specializing and later generalizing with the
     results cannot make GEN reject a free hypothesis. *)
  val fresh_forall_vars : thm -> term list -> term list

  (* Which premise of a rule's spine keeps its own conjunction when the
     others are curried: Intro and Norm keep none, Elim and Dest the
     first (major) premise, and Forward the last.  [premise_exempt e rest]
     says whether the premise before [rest] is that one, and
     [next_exemption e] is the exemption for the premises after it. *)
  datatype spine_exemption = ExemptNone | ExemptFirst | ExemptLast
  val exemption_of : rulekind -> spine_exemption
  val premise_exempt : spine_exemption -> term -> bool
  val next_exemption : spine_exemption -> spine_exemption

  (* Take the binders of a rule's conclusion as binders of the rule, so
     that its index is the atom it proves, as in Isabelle's hhf normal
     form: [!s. FINITE s ==> !t. t SUBSET s ==> CARD t <= CARD s] becomes
     [!s t. FINITE s ==> t SUBSET s ==> CARD t <= CARD s].  An unsafe
     introduction rule is declared in this form unless the atom is
     headed by a variable of the rule, an index that would match every
     goal (an induction rule's [P x]); this function takes it
     unconditionally, for a caller that knows the theorem stands for such
     an Isabelle rule. *)
  val atomise_conclusion : thm -> thm

  (* The form a rule's identity is keyed on, the hhf reading above. *)
  val canonical_rule : thm -> thm
  (* A stored rule read again, as it was stored. *)
  val canonical_rule_of : rulekind -> thm -> thm
  (* The form a declaration stores: hhf for an unsafe introduction rule,
     the stated form for every other, since a safe rule is invertible only
     as stated. *)
  val declared_rule_of : rulespec -> thm -> thm
  val canonical_form_of : rulekind -> thm -> canonical
  val canonical_form_of_measured :
    (unit -> unit) -> rulekind -> thm -> canonical
  val rule_index_of : rulekind -> canonical -> term
  val is_elim : rulekind -> bool

  val MAKE_ELIM_RULE : thm -> thm
  val CLASSICAL_RULE : thm -> thm
  val SWAP_INTRO_RULE : thm -> thm option
  val DUP_INTRO_RULE : thm -> thm
  val DUP_ELIM_RULE : thm -> thm
  val REV_DUP_ELIM_RULE : thm -> thm

  (* A rule's premises are independent antecedents, so any order of them
     states the same rule.  [PERMUTE_PREMISES_RULE kind order th] restates
     [th] with premise [List.nth (order, i)] of its canonical form in
     position [i]; [order] must be a permutation of the premise positions.
     Order is observable to a search that attempts the resulting subgoals
     one after another. *)
  val PERMUTE_PREMISES_RULE : rulekind -> int list -> thm -> thm

  val ext_info : rulespec -> thm -> info
  (* [stated_rule spec th] is the plain rule of [ext_info spec th] with
     the premises in the order [th] states them, which a postponed
     premise leaves. *)
  val stated_rule : rulespec -> thm -> thm

  (* [UNCURRY f (a, b)], [FST (a, b)] and [SND (a, b)] reduced to [f a b],
     [a] and [b], and beta redexes contracted, at every position. *)
  val paired_conv : Abbrev.conv
  (* One root step of paired_conv, for metered normalization. *)
  val paired_step : Abbrev.conv
  (* The same, with the applications to a pair reduced only where they
     satisfy the predicate. *)
  val paired_conv_where : (term -> bool) -> Abbrev.conv
  (* The terms a term pairs, at any depth, or the term itself. *)
  val pair_components : term -> term list

  (* The body of a quantified term, given with its variables, as the safe
     steps leave it: a variable of a product type is written out as a pair
     of new variables, at any depth, and what reads a pair is reduced.
     With it the variables that stand for the given ones. *)
  val read_apart : term list * term -> term list * term

  (* One of the rule's subgoals is always the goal it is applied to, and
     applying it gives no unknown of that goal a value, as with
     [!x. P x ==> P x] of any kind. *)
  val restates_goal : rulespec -> info -> bool

  datatype safe_class = Safe0 | SafeP
  val subgoals_of_form : bool -> canonical -> int
  val subgoals_of : brl -> int
  val safe_class_of : rulespec -> info -> safe_class option

  type decls
  val empty_decls : decls
  (* Reserve consecutive indices for lazily derived declarations. *)
  val reserve_decl_indices : int -> decls -> int * decls
  val make_decl : {name : string, spec : rulespec, subgoals : int,
                   info : info, orig : thm} -> decl
  val make_rule_decl : rulespec -> string * thm -> decl
  (* [decl_key] of [make_rule_decl spec (name, th)], which raises where
     the rule is ill-formed for its kind; this need not. *)
  val declared_key : rulespec -> thm -> term
  (* How many statements the memos of what is derived from a given rule
     keep: make_rule_decl's, and those of clasetLib's markers. *)
  val rule_memo_size : int
  val extend_decl : decl -> decls -> decl option * decls
  val extend_derived_decl : decl -> decls -> decl option * decls
  val remove_decl : string -> decls -> decl list * decls
  (* [restate_decl old new decls] puts [new] where the declaration [old]
     was, under [old]'s index; the result's first component is [new] as
     stored. *)
  val restate_decl : decl -> decl -> decls -> decl * decls
  val find_decl : decls -> string -> decl option
  val decl_count : decls -> int
  val decl_name_member : decls -> string -> bool
  val get_decls : decls -> thm -> decl list
  val dest_decls : decls -> decl list
  (* Look up the conclusion of any stored rule variant, in [dest_decls]
     order. The caller checks hypotheses and chooses the variant. *)
  val decls_for_derived_concl : decls -> term -> decl list
  (* The order [dest_decls] returns: kind-class group, then tag order
     within the group.  Exposed so that a derived list can be maintained
     in [dest_decls] order without re-sorting. *)
  val decl_order : decl * decl -> order
  (* Insert into a list held in [decl_order]. *)
  val insert_in_decl_order : decl -> decl list -> decl list
  val merge_decls : decls * decls -> decl list * decls
  (* [merge_decls_below gap (left, right)] merges as [merge_decls] does,
     numbering the incoming declarations from [gap] below [left]'s next
     free index and leaving that index unchanged, so that up to [gap]
     declarations made afterwards rank as if made before the merge. *)
  val merge_decls_below : int -> decls * decls -> decl list * decls
  (* The statement a declaration's duplicates are recognised by. *)
  val decl_key : decl -> term
  (* A rule's weight under its spec, given its number of subgoals. *)
  val order_weight : rulespec -> int -> int
  (* Lower weight first, then more recent declarations. *)
  val compare_tag : tag * tag -> order
  val candidate_order_measured :
    (unit -> unit) -> (tag * brl) list -> (tag * brl) list

  (* An addition with the theorem it names looked up in the database, or
     the name and spec nothing was found under.  The lookup is the only
     part of loading that reads the database, so it is done where the
     addition is decoded or recorded, never in a proof; take_looked_up
     then gives the theorem, or warns about a missing one when the
     addition is applied rather than when it is looked up. *)
  datatype looked_up =
      Found of thname * rulespec * thm
    | Missing of thname * rulespec
  val look_up : {name : thname, spec : rulespec} -> looked_up
  val take_looked_up : looked_up -> (thname * rulespec * thm) option
  (* Only the name and spec of an addition are persisted. *)
  datatype cdelta = ADD of looked_up | RM of string
  val encode_delta : cdelta -> ThyDataSexp.t
  val decode_delta : ThyDataSexp.t -> cdelta option
  val uptodate_delta : cdelta -> bool
end
