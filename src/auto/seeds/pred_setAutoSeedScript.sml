Theory pred_setAutoSeed
Ancestors
  pred_set relation
Libs
  clasetLib clasimpLib clasetFormer

val sintro_spec =
  {kind = clasetRules.Intro, safe = true, prio = NONE}

(* No Isabelle declaration.  Isabelle's simp closes [f x : range f]
   through [image_eqI] [simp] (Set.thy:886 @ f7e02b7e), instantiating
   the rule's condition-only variable by unification; HOL4's simplifier
   cannot (engine gap E2), and without this seed set_L1013 and set_L1016
   are lost.  Kept until E2 is closed. *)
Theorem EXISTS_SAME_IMAGE_AUTO[iff]:
  !function item. ?witness. function item = function witness
Proof
  metis_tac[]
QED

(* src/HOL/Fun.thy:140 @ f7e02b7e.  A rewrite only: Isabelle states
   inj_on as a definition and declares it to neither simpset nor
   claset, and the elimination an [iff] declaration derives would unfold
   every INJ assumption before a supplied inj_onD could apply to it. *)
Theorem INJ_DEF_AUTO[simp]:
  !function source target.
    INJ function source target <=>
    (!item. item IN source ==> function item IN target) /\
    (!left right.
       left IN source /\ right IN source ==>
       function left = function right ==> left = right)
Proof
  MATCH_ACCEPT_TAC pred_setTheory.INJ_DEF
QED

(* src/HOL/Set.thy:19 @ f7e02b7e.  [mem_Collect_eq] is [iff]: every
   method reads a membership in a set former.  Isabelle has one former,
   Collect, and writes [{f x | x. P x}] as [{y. EX x. y = f x & P x}];
   HOL4's GSPEC carries the element and the condition as a pair, so the
   one reading is three here, one per shape the parser builds: the
   plain former [{x | P x}] reads as its predicate, the former of an
   expression [{f x | P x}] as the existential Isabelle's spelling
   states, and the tupled former [{f x y | P x y}], whose body is a
   paired abstraction, as a former whose first component is fixed -- one
   equation for every number of components.  The simplifier reads these
   memberships through pred_set's SET_SPEC_CONV in srw_ss; the
   [set_former] readings are for the classical engines and the tableau,
   which have no simpset.  Declared as rules instead, the plain former's
   introduction is one more safe [x IN ?V] introduction in every blast
   step, which pushed set_theory_L18 past an instantiation-penalty
   threshold. *)
Theorem GSPEC_PREDICATE_AUTO[set_former]:
  !predicate. {x | predicate x} = (\x. predicate x)
Proof
  SRW_TAC [] [pred_setTheory.EXTENSION]
QED

Theorem GSPEC_IMAGE_AUTO[set_former]:
  !function predicate.
    {function x | predicate x} =
    (\value. ?x. value = function x /\ predicate x)
Proof
  SRW_TAC [] [pred_setTheory.EXTENSION] THEN METIS_TAC []
QED

Theorem GSPEC_UNCURRY_AUTO[set_former]:
  !former. GSPEC (UNCURRY former) = (\value. ?x. value IN GSPEC (former x))
Proof
  SIMP_TAC bool_ss
    [pred_setTheory.EXTENSION, pred_setTheory.GSPECIFICATION,
     pred_setTheory.IN_ABS, pairTheory.EXISTS_PROD, pairTheory.UNCURRY_DEF]
QED

(* src/HOL/Set.thy:566-1088 @ f7e02b7e *)
(* src/HOL/Set.thy:566-569 @ f7e02b7e.  This one declaration carries
   both empty_iff and emptyE: stated as a negation, the [iff] machinery
   derives the safe elimination that closes a branch on a membership in
   the empty set.  The tableau leg has no simpset, so without the rule
   it can only carry such a membership along. *)
Theorem NOT_IN_EMPTY_AUTO[iff] = pred_setTheory.NOT_IN_EMPTY

Theorem EMPTY_SUBSET_AUTO[iff] = pred_setTheory.EMPTY_SUBSET
Theorem UNIV_NOT_EMPTY_AUTO[iff] = pred_setTheory.UNIV_NOT_EMPTY
Theorem IN_POW_AUTO[iff] = pred_setTheory.IN_POW
(* src/HOL/Set.thy:657-781 @ f7e02b7e.  Isabelle states a membership in
   a complement, an intersection, a union, a difference and an insertion
   as a [simp] equivalence (Compl_iff :657, Int_iff :690, Un_iff :717,
   Diff_iff :743, insert_iff :769) and gives the claset the rules beside
   it: IntI [intro!] (:693), DiffI [intro!] (:746) and insertCI [intro!]
   (:781) here, and ComplD [dest!] (:670), IntE [elim!] (:702), UnE
   [elim!] (:730), DiffE [elim!] (:755), insertE [elim!] (:778) and
   the union's introduction at the end of this file.  An elimination
   takes a membership apart into its facts in one step, where the one an
   [iff] derives from the equivalence leaves a conjunction or
   disjunction to split in another.

   A complement and a union are introduced from the negation and the
   disjunction their equivalences state, as an [iff] would introduce
   them; notI and disjCI then give ComplI [intro!] (:660) and UnCI
   [intro!] (:727).  A goal whose assumption states that negation or
   disjunction outright then closes on it, where UnCI or ComplI first
   takes it apart; and an introduction is a guess on a membership in a
   set not yet known, so declaring Isabelle's beside these would add a
   guess to every such search. *)
Theorem IN_COMPL_AUTO[simp] = pred_setTheory.IN_COMPL

Theorem COMPL_NOT_I_AUTO[sintro]:
  !item s. ~(item IN s) ==> item IN COMPL s
Proof
  REWRITE_TAC [pred_setTheory.IN_COMPL]
QED

Theorem IN_INTER_AUTO[simp] = pred_setTheory.IN_INTER

Theorem INTER_I_AUTO[sintro]:
  !item s t. item IN s ==> item IN t ==> item IN s INTER t
Proof
  REWRITE_TAC [pred_setTheory.IN_INTER] THEN METIS_TAC []
QED

Theorem IN_UNION_AUTO[simp] = pred_setTheory.IN_UNION

Theorem IN_DIFF_AUTO[simp] = pred_setTheory.IN_DIFF

Theorem DIFF_I_AUTO[sintro]:
  !item s t. item IN s ==> ~(item IN t) ==> item IN s DIFF t
Proof
  REWRITE_TAC [pred_setTheory.IN_DIFF] THEN METIS_TAC []
QED

Theorem IN_INSERT_AUTO[simp] = pred_setTheory.IN_INSERT

Theorem INSERT_CI_AUTO[sintro]:
  !item element s.
    (~(item IN s) ==> item = element) ==> item IN element INSERT s
Proof
  REWRITE_TAC [pred_setTheory.IN_INSERT] THEN METIS_TAC []
QED

Theorem IN_SING_AUTO[iff] = pred_setTheory.IN_SING
Theorem EQUAL_SING_AUTO[iff] = pred_setTheory.EQUAL_SING
Theorem INSERT_EQ_SING_AUTO[iff] = pred_setTheory.INSERT_EQ_SING

(* src/HOL/Set.thy:1655 @ f7e02b7e.  [ball_simps]'s image clause is
   simp. *)
Theorem FORALL_IN_IMAGE_AUTO[iff] = pred_setTheory.FORALL_IN_IMAGE

Theorem IMAGE_EQ_EMPTY_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL pred_setTheory.IMAGE_EQ_EMPTY))

Theorem IMAGE_EQ_EMPTY_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL pred_setTheory.IMAGE_EQ_EMPTY))

(* src/HOL/Set.thy:1085,1088 @ f7e02b7e.  Isabelle reads a proper subset
   through the claset alone: [psubsetI] [intro!] and [psubsetE] [elim!],
   whose second fact is that the larger set is not a subset of the
   smaller; [psubset_eq] (:1095) is declared nowhere.  The rewrite is
   declared beside the rules: it reads a proper subset wherever one
   stands, under a function or a set former the claset cannot take
   apart as well. *)
Theorem PSUBSET_DEF_AUTO[simp] = pred_setTheory.PSUBSET_DEF

Theorem PSUBSET_I_AUTO[sintro]:
  !small large.
    small SUBSET large ==> small <> large ==> small PSUBSET large
Proof
  REWRITE_TAC [pred_setTheory.PSUBSET_DEF] THEN METIS_TAC []
QED

Theorem PSUBSET_E_AUTO[selim]:
  !small large conclusion.
    small PSUBSET large ==>
    (small SUBSET large ==> ~(large SUBSET small) ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.PSUBSET_DEF] THEN
  METIS_TAC [pred_setTheory.SUBSET_ANTISYM]
QED

(* src/HOL/Set.thy:598-601 @ f7e02b7e.  Isabelle states UNIV_I as [simp]
   and declares the classical half separately as an unsafe [intro] --
   "unsafe makes it less likely to cause problems".  Safe, it fires on
   any [item IN unknown] and settles the unknown on the universe before
   the branch's other goals are looked at; pred_set already carries
   IN_UNIV as [simp], so only the classical half is declared here. *)
Theorem IN_UNIV_AUTO[intro]:
  !item. item IN univ(:'a)
Proof
  MATCH_ACCEPT_TAC pred_setTheory.IN_UNIV
QED

(* src/HOL/Complete_Lattices.thy:950,955,1055,1060 @ f7e02b7e.  Isabelle
   keeps a union membership in the claset as rules, not as the [simp]
   equivalence [Union_iff] beside them, and declares the plain and the
   indexed union separately: HOL4 writes the indexed one as a union over
   an image, so the pair over [BIGUNION (IMAGE f sos)] is the one a goal
   stated with a set-valued function meets.  Without them a membership in
   a BIGUNION is inert in a claset search -- the tableau leg has no
   simpset, so it can only carry such a literal along. *)
Theorem BIGUNION_I_AUTO[intro]:
  !item s sos. s IN sos ==> item IN s ==> item IN BIGUNION sos
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGUNION] THEN METIS_TAC []
QED

Theorem BIGUNION_E_AUTO[selim]:
  !item sos conclusion.
    item IN BIGUNION sos ==>
    (!s. item IN s ==> s IN sos ==> conclusion) ==>
    conclusion
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGUNION] THEN METIS_TAC []
QED

Theorem BIGUNION_IMAGE_I_AUTO[intro]:
  !item f sos index.
    index IN sos ==> item IN f index ==> item IN BIGUNION (IMAGE f sos)
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGUNION_IMAGE] THEN METIS_TAC []
QED

Theorem BIGUNION_IMAGE_E_AUTO[selim]:
  !item f sos conclusion.
    item IN BIGUNION (IMAGE f sos) ==>
    (!index. index IN sos ==> item IN f index ==> conclusion) ==>
    conclusion
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGUNION_IMAGE] THEN METIS_TAC []
QED

(* src/HOL/Complete_Lattices.thy:793,802,805,871,874,877 @ f7e02b7e.
   The intersections' rules, declared beside the unions' above and for
   the same reason: [InterI] and [INT_I] safe introductions, [InterD],
   [InterE], [INT_D] and [INT_E] unsafe eliminations.  The [simp]
   equivalences [Inter_iff] and [INT_iff] are pred_set's own. *)
Theorem BIGINTER_I_AUTO[sintro]:
  !item sos. (!s. s IN sos ==> item IN s) ==> item IN BIGINTER sos
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER]
QED

Theorem BIGINTER_D_AUTO[elim]:
  !item sos s. item IN BIGINTER sos ==> s IN sos ==> item IN s
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER] THEN METIS_TAC []
QED

Theorem BIGINTER_E_AUTO[elim]:
  !item sos s conclusion.
    item IN BIGINTER sos ==>
    (s NOTIN sos ==> conclusion) ==>
    (item IN s ==> conclusion) ==>
    conclusion
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER] THEN METIS_TAC []
QED

Theorem BIGINTER_IMAGE_I_AUTO[sintro]:
  !item f sos.
    (!index. index IN sos ==> item IN f index) ==>
    item IN BIGINTER (IMAGE f sos)
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER_IMAGE]
QED

Theorem BIGINTER_IMAGE_D_AUTO[elim]:
  !item f sos index.
    item IN BIGINTER (IMAGE f sos) ==> index IN sos ==> item IN f index
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER_IMAGE] THEN METIS_TAC []
QED

Theorem BIGINTER_IMAGE_E_AUTO[elim]:
  !item f sos index conclusion.
    item IN BIGINTER (IMAGE f sos) ==>
    (item IN f index ==> conclusion) ==>
    (index NOTIN sos ==> conclusion) ==>
    conclusion
Proof
  SIMP_TAC bool_ss [pred_setTheory.IN_BIGINTER_IMAGE] THEN METIS_TAC []
QED

(* src/HOL/Set.thy:1740,1746,1752 @ f7e02b7e.  [vimage_eq] is simp, as
   pred_set's IN_PREIMAGE is; the claset has [vimageI] [intro], an
   unsafe introduction through the image the search has to name, and
   [vimageE] [elim!].  The safe introduction [vimageI2] (:1749) is
   declared nowhere. *)
Theorem PREIMAGE_I_AUTO[intro]:
  !function item image collection.
    function item = image ==> image IN collection ==>
    item IN PREIMAGE function collection
Proof
  REWRITE_TAC [pred_setTheory.IN_PREIMAGE] THEN METIS_TAC []
QED

Theorem PREIMAGE_E_AUTO[selim]:
  !function item collection conclusion.
    item IN PREIMAGE function collection ==>
    (!image. function item = image ==> image IN collection ==>
             conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_PREIMAGE] THEN METIS_TAC []
QED

(* src/HOL/Set.thy:827 @ f7e02b7e.  [singletonI] [intro!], whose
   own comment there reads "Redundant?  But unlike insertCI, it proves
   the subgoal immediately!".  That is the whole of what it adds: the
   iff derived from IN_SING already gives the safe introduction
   [x = y ==> x IN {y}], and against an undetermined set the search
   settles it on a singleton and is then left holding the equation that
   names the element, which it must solve before the branch closes.
   Stated with the element in both places the rule closes the branch
   outright, the set being determined by the same unification. *)
Theorem IN_SING_I_AUTO[sintro]:
  !item. item IN {item}
Proof
  REWRITE_TAC [pred_setTheory.IN_SING]
QED

(* src/HOL/Set.thy:484,493,501,505 @ f7e02b7e.  Isabelle states the
   membership reading of a subset as [subset_eq] (:505) and declares it
   to neither simpset nor claset: a subset is settled classically, by
   [subsetI] [intro!] and the two unsafe eliminations [subsetD] (:493)
   and [subsetCE] (:501).  Carrying the equivalence as an [iff] instead
   would put the reading in the simpset, where Isabelle keeps it out,
   and a quantified subset among the assumptions would become a
   conditional rewrite whose condition carries a variable its left-hand
   side does not: [set (TAKE i l) SUBSET set l] rewrites to [MEM x l]
   conditional on [MEM x (TAKE i l)], and since the left-hand side is a
   membership at two variables it matches every membership, while
   discharging the condition reproduces the same shape. *)
Theorem SUBSET_I_AUTO[sintro]:
  !left right.
    (!item. item IN left ==> item IN right) ==> left SUBSET right
Proof
  REWRITE_TAC [pred_setTheory.SUBSET_DEF]
QED

Theorem SUBSET_D_AUTO[elim]:
  !left right item.
    left SUBSET right ==> item IN left ==> item IN right
Proof
  REWRITE_TAC [pred_setTheory.SUBSET_DEF] THEN METIS_TAC []
QED

Theorem SUBSET_CE_AUTO[elim]:
  !left right item conclusion.
    left SUBSET right ==>
    (item NOTIN left ==> conclusion) ==>
    (item IN right ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.SUBSET_DEF] THEN METIS_TAC []
QED

val _ =
  clasetLib.export_rule sintro_spec "pred_set.SUBSET_ANTISYM"

(* src/HOL/Set.thy:551 @ f7e02b7e.  SUBSET_ANTISYM is Isabelle's
   equalityI; this is its elimination counterpart.  Without it the
   claset reaches a set equality only by proving one, so an equality
   among the hypotheses contributes nothing.  The case split is what
   makes it usable in a search: the item is left to unification, and
   both branches keep the equality's full content. *)
Theorem SET_EQUALITY_CASES_AUTO[elim]:
  !left right item conclusion.
    left = right ==>
    (item IN left ==> item IN right ==> conclusion) ==>
    (item NOTIN left ==> item NOTIN right ==> conclusion) ==>
    conclusion
Proof
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN metis_tac[]
QED

(* src/HOL/Set.thy:1192-1195 @ f7e02b7e.  Collect_empty_eq and
   empty_Collect_eq.  Sets are predicates here, so every set is a set
   former and Isabelle's two rules are one schema stated on an arbitrary
   set, in both orientations.  Without it an emptiness claim reached by
   unfolding stays an equation between formers, and the search can only
   attack it by splitting the equation on an undetermined item.

   Their left side reads an arbitrary set, so under HOL4's
   outermost-first traversal they would fire above every rule about the
   set's own head -- [these B = {}] read before [these_def] unfolds
   [these B] and before image_is_empty reads the image -- where
   Isabelle's innermost-first order offers Collect_empty_eq only a set
   already normal.  [simp_bottom_up] is that order.

   The claset reads an emptiness the same way in both positions: an
   emptiness hypothesis through the eliminations below, and an emptiness
   goal through the introductions, which CLARIFY_TAC needs to take the
   goal to the membership it refutes.  They are [notableau]: the tableau
   proves an emptiness goal through SUBSET_ANTISYM, Isabelle's equalityI,
   and would try them on every equation whose right side is still an
   unknown, binding it to the empty set; ordered first by their single
   premise, they then hide SUBSET_ANTISYM wherever the binding exceeds
   the bound, and set_theory_L44 took 0.21 s instead of 0.14 s
   (2026-12-21). *)
Theorem SET_EQ_EMPTY_AUTO[simp_bottom_up]:
  !collection. (collection = {}) <=> !item. item NOTIN collection
Proof
  REWRITE_TAC [pred_setTheory.EXTENSION, pred_setTheory.NOT_IN_EMPTY]
QED

Theorem EMPTY_EQ_SET_AUTO[simp_bottom_up]:
  !collection. ({} = collection) <=> !item. item NOTIN collection
Proof
  ONCE_REWRITE_TAC [boolTheory.EQ_SYM_EQ] THEN
  REWRITE_TAC [pred_setTheory.EXTENSION, pred_setTheory.NOT_IN_EMPTY]
QED

Theorem SET_EQ_EMPTY_D_AUTO[sdest]:
  !collection. collection = {} ==> !item. item NOTIN collection
Proof
  REWRITE_TAC [SET_EQ_EMPTY_AUTO]
QED

Theorem EMPTY_EQ_SET_D_AUTO[sdest]:
  !collection. {} = collection ==> !item. item NOTIN collection
Proof
  REWRITE_TAC [EMPTY_EQ_SET_AUTO]
QED

Theorem SET_EQ_EMPTY_I_AUTO[sintro,notableau]:
  !collection. (!item. item NOTIN collection) ==> collection = {}
Proof
  REWRITE_TAC [SET_EQ_EMPTY_AUTO]
QED

Theorem EMPTY_EQ_SET_I_AUTO[sintro,notableau]:
  !collection. (!item. item NOTIN collection) ==> {} = collection
Proof
  REWRITE_TAC [EMPTY_EQ_SET_AUTO]
QED

(* src/HOL/Set.thy:886,896,907 @ f7e02b7e.  Isabelle's claset reads an
   image membership through two rules: [image_eqI] [simp, intro], an
   unsafe introduction, since the element it asks for is a witness the
   search has to find, and [imageE] [elim!], which names that element.
   Safe, the introduction would replace a witness a method supplies by
   an existential no unification reaches.  [image_iff] (:907) has no
   attribute.  [imageE] obtains the equation and the domain membership;
   stated here in [image_def]'s order (:883), the membership first, the
   tableau takes the membership in before it substitutes the equation,
   and set_theory_L79 searches 120 branches where it searched 142 in
   Isabelle's order (0.47 s against 0.28 s of CPU, 2026-12-20).

   The simp half differs.  Isabelle's simplifier leaves an image
   membership alone; pred_set declares IN_IMAGE [simp], so HOL4's
   simplifier rewrites every one to an existential before [image_eqI]'s
   conditional rewrite could fire, which leaves that rewrite nothing to
   do but to be tried: declared, it costs 128 inferences or more on 122
   corpus goals and closes none (2026-12-20).  It is not declared.
   IN_IMAGE_AUTO restates pred_set's rewrite in the order of Isabelle's
   [image_def] (:883), the bounded domain premise before the value
   equation.  The
   order is what a conditional rewrite under the membership needs: the
   simplifier carries a conjunct's left siblings into it as context, so
   stated the source's way the membership is in hand when the
   equation's right-hand side is simplified, and a fact of the form
   [x IN s ==> f x = g x] applies there.  Stated pred_set's way it
   never does. *)
Theorem IMAGE_EQ_I_AUTO[intro]:
  !value function item collection.
    value = function item ==> item IN collection ==>
    value IN IMAGE function collection
Proof
  REWRITE_TAC [pred_setTheory.IN_IMAGE] THEN metis_tac []
QED

Theorem IMAGE_E_AUTO[selim]:
  !value function collection conclusion.
    value IN IMAGE function collection ==>
    (!item. item IN collection ==> value = function item ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_IMAGE] THEN metis_tac []
QED

Theorem IN_IMAGE_AUTO[simp]:
  !function collection value.
    value IN IMAGE function collection <=>
    ?item. item IN collection /\ value = function item
Proof
  REWRITE_TAC [pred_setTheory.IN_IMAGE] THEN metis_tac []
QED

(* src/HOL/Fun.thy:143,155-156 @ f7e02b7e.  Isabelle states no constant
   for surjectivity onto a set: [bij_betw_def] unfolds to [inj_on f A /\
   f ` A = B] and [surj] is an abbreviation for [range f = UNIV], so the
   claim always reaches a method as an image equation and the ambient
   image membership reads it.  HOL4 states it as the constant SURJ,
   which the ambient layer leaves an atom -- BIJ_DEF hands a method
   [SURJ f s t] and nothing reduces it, so the half Isabelle closes
   through membership stands unreduced.  IMAGE_SURJ is that claim in
   the source's vocabulary, ambient here for the reason the notation is
   ambient there. *)
Theorem SURJ_IMAGE_AUTO[simp]:
  !(function : 'a -> 'b) source target.
    SURJ function source target <=> IMAGE function source = target
Proof
  MATCH_ACCEPT_TAC pred_setTheory.IMAGE_SURJ
QED

(* src/HOL/Complete_Lattices.thy:1052 and src/HOL/Set.thy:1655,1666
   @ f7e02b7e.  [UN_iff] and the image clause of [bex_simps] are simp
   there and pred_set declares neither.  Isabelle's [UN x:A. B x] is
   BIGUNION (IMAGE B A), so [UN_iff] is the fused reading of a
   membership in such a union: it names the element A holds and applies
   B to it, where HOL4 reaches the same membership as
   IN_BIGUNION and IN_IMAGE separately and leaves an undetermined set
   standing between them, fixed only by an equation under a further
   existential.  Neither simplifier eliminates a quantifier so fixed,
   so the unfused route stops one layer in, and a
   membership in a union of a union never reaches the layer beneath it.
   [bex_simps]'s image clause does the same for an image the membership
   is the bound of: it applies the function to the name rather than
   leaving the equation that names it.  [ball_simps]'s is already
   carried, as FORALL_IN_IMAGE_AUTO above. *)
Theorem IN_BIGUNION_IMAGE_AUTO[simp] = pred_setTheory.IN_BIGUNION_IMAGE
Theorem EXISTS_IN_IMAGE_AUTO[simp] = pred_setTheory.EXISTS_IN_IMAGE

(* src/HOL/Finite_Set.thy:158-532 @ f7e02b7e.  HOL4 COUNT k is
   Isabelle's set comprehension {n | n < k}. *)
Theorem FINITE_COUNT_AUTO[iff] = pred_setTheory.FINITE_COUNT
Theorem FINITE_UNION_AUTO[iff] = pred_setTheory.FINITE_UNION
Theorem FINITE_POW_AUTO[iff] = pred_setTheory.FINITE_POW_EQN

(* src/HOL/Finite_Set.thy:158,161,246 @ f7e02b7e.  The set formers of
   the numbers below and up to a bound are finite, [iff], and a former
   whose predicate is a conjunction is finite when the former of either
   conjunct is, [simp, intro]: an unsafe introduction, since it chooses
   the conjunct. *)
Theorem FINITE_LESS_AUTO[iff]:
  !bound. FINITE {item | item < bound}
Proof
  REWRITE_TAC [GSYM pred_setTheory.count_def, pred_setTheory.FINITE_COUNT]
QED

Theorem FINITE_LESS_EQ_AUTO[iff]:
  !bound. FINITE {item | item <= bound}
Proof
  GEN_TAC THEN
  MATCH_MP_TAC pred_setTheory.SUBSET_FINITE_I THEN
  Q.EXISTS_TAC `count (SUC bound)` THEN
  SIMP_TAC (srw_ss ()) [pred_setTheory.SUBSET_DEF, pred_setTheory.FINITE_COUNT]
  THEN DECIDE_TAC
QED

Theorem FINITE_GSPEC_CONJ_AUTO[simp, intro]:
  !predicate predicate'.
    FINITE {item | predicate item} \/ FINITE {item | predicate' item} ==>
    FINITE {item | predicate item /\ predicate' item}
Proof
  REWRITE_TAC [pred_setTheory.GSPEC_AND, pred_setTheory.FINITE_INTER]
QED

(* src/HOL/Finite_Set.thy:300 @ f7e02b7e.  [finite_imageI] is a [simp]
   rule and an unsafe [intro]; pred_set states the same content as
   IMAGE_FINITE and declares it to neither, so a finiteness goal over
   an image is inert -- the tableau leg has no simpset, and the
   conditional rewrite is what discharges the premise a claset search
   leaves. *)
Theorem IMAGE_FINITE_AUTO[simp, intro]:
  !s function. FINITE s ==> FINITE (IMAGE function s)
Proof
  METIS_TAC [pred_setTheory.IMAGE_FINITE]
QED

(* src/HOL/Relation.thy:19-1426 @ f7e02b7e.  Isabelle r O s maps to
   HOL4 s O r because the two libraries print composition oppositely. *)
Theorem EMPTY_REL_AUTO[iff] = relationTheory.EMPTY_REL_DEF
Theorem RUNIV_AUTO[iff] = relationTheory.RUNIV
Theorem RINTER_AUTO[iff] = relationTheory.RINTER
Theorem RUNION_AUTO[iff] = relationTheory.RUNION
Theorem REL_INV_AUTO[iff] = relationTheory.inv_DEF

(* src/HOL/Relation.thy:1135,1147,1413,1417,1421,1425 @ f7e02b7e.  A
   composition, domain or range is read through the claset alone: an
   unsafe introduction, [relcompI], [DomainI] and [RangeI] [intro],
   since each names an intermediate point or partner the search has to
   find, and a safe elimination, [relcomppE], [DomainE] and [RangeE]
   [elim!].  The unfoldings [relcompp_apply] (:1229), [Domain_iff] and
   [Range_iff] (:1482,1485) are declared nowhere; they are rewrites
   here, beside the rules, so a composition, domain or range is read
   wherever it stands, under a function the claset cannot take apart as
   well. *)
Theorem REL_COMP_AUTO[simp] = relationTheory.O_DEF
Theorem IN_RDOM_AUTO[simp] = relationTheory.IN_RDOM
Theorem IN_RRANGE_AUTO[simp] = relationTheory.IN_RRANGE

Theorem REL_COMP_I_AUTO[intro]:
  !left right first middle last.
    right first middle ==> left middle last ==> (left O right) first last
Proof
  REWRITE_TAC [relationTheory.O_DEF] THEN METIS_TAC []
QED

Theorem REL_COMP_E_AUTO[selim]:
  !left right first last conclusion.
    (left O right) first last ==>
    (!middle. right first middle ==> left middle last ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [relationTheory.O_DEF] THEN METIS_TAC []
QED

Theorem RDOM_I_AUTO[intro]:
  !relation item partner. relation item partner ==> item IN RDOM relation
Proof
  REWRITE_TAC [relationTheory.IN_RDOM] THEN METIS_TAC []
QED

Theorem RDOM_E_AUTO[selim]:
  !relation item conclusion.
    item IN RDOM relation ==>
    (!partner. relation item partner ==> conclusion) ==> conclusion
Proof
  REWRITE_TAC [relationTheory.IN_RDOM] THEN METIS_TAC []
QED

Theorem RRANGE_I_AUTO[intro]:
  !relation item partner. relation partner item ==> item IN RRANGE relation
Proof
  REWRITE_TAC [relationTheory.IN_RRANGE] THEN METIS_TAC []
QED

Theorem RRANGE_E_AUTO[selim]:
  !relation item conclusion.
    item IN RRANGE relation ==>
    (!partner. relation partner item ==> conclusion) ==> conclusion
Proof
  REWRITE_TAC [relationTheory.IN_RRANGE] THEN METIS_TAC []
QED

(* src/HOL/Set.thy:1604 @ f7e02b7e.  [Pow_singleton_iff] is simp. *)
Theorem POW_EQ_SING_AUTO[simp]:
  !set item. POW set = {item} <=> set = {} /\ item = {}
Proof
  rw [pred_setTheory.EXTENSION, pred_setTheory.IN_POW, EQ_IMP_THM] >>
  metis_tac [pred_setTheory.EMPTY_SUBSET, pred_setTheory.SUBSET_REFL,
             pred_setTheory.SUBSET_EMPTY, pred_setTheory.MEMBER_NOT_EMPTY]
QED

(* src/HOL/Set.thy:1825 @ f7e02b7e.  [is_singletonI] is simp and
   intro!; srw_ss's SING reads it already, the claset did not. *)
Theorem SING_I_AUTO[sintro]:
  !item. SING {item}
Proof
  REWRITE_TAC [pred_setTheory.SING]
QED

(* src/HOL/Set.thy:2003 @ f7e02b7e.  [disjnt_Un2] is simp. *)
Theorem DISJOINT_UNION_RIGHT_AUTO[simp]:
  !set left right.
    DISJOINT set (left UNION right) <=>
    DISJOINT set left /\ DISJOINT set right
Proof
  metis_tac [pred_setTheory.DISJOINT_UNION_BOTH]
QED

(* src/HOL/Fun.thy:208,485 @ f7e02b7e.  [bij_id] is simp and
   [bij_betw_id] intro and simp; the identity on a set is a bijection of
   it, which covers both. *)
Theorem BIJ_I_AUTO[simp,intro]:
  !set. BIJ I set set
Proof
  REWRITE_TAC [pred_setTheory.BIJ_I_SAME]
QED

(* src/HOL/Fun.thy:251 @ f7e02b7e.  [inj_on_empty] is iff. *)
Theorem INJ_EMPTY_I_AUTO[sintro]:
  !function target. INJ function {} target
Proof
  REWRITE_TAC [pred_setTheory.INJ_EMPTY]
QED

(* src/HOL/Fun.thy:364,367 @ f7e02b7e. *)
Theorem BIJ_SING_AUTO[simp]:
  !function item image. BIJ function {item} {image} <=> function item = image
Proof
  rw [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
      pred_setTheory.SURJ_DEF] >> metis_tac []
QED

Theorem BIJ_SING_I_AUTO[intro]:
  !function item image. function item = image ==>
                        BIJ function {item} {image}
Proof
  rw [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
      pred_setTheory.SURJ_DEF]
QED

(* src/HOL/Fun.thy:878 @ f7e02b7e.  [fun_upd_triv] is iff. *)
Theorem UPDATE_TRIV_I_AUTO[sintro] = combinTheory.APPLY_UPDATE_ID

(* src/HOL/Product_Type.thy:682 @ f7e02b7e.  [pair_imageI] is intro. *)
Theorem IMAGE_UNCURRY_I_AUTO[intro]:
  !function first second set.
    (first, second) IN set ==>
    function first second IN IMAGE (UNCURRY function) set
Proof
  rw [pred_setTheory.IN_IMAGE] >> qexists_tac `(first, second)` >>
  rw [pairTheory.UNCURRY_DEF]
QED

(* src/HOL/Product_Type.thy:880,883 @ f7e02b7e.  [map_prod_imageI]
   intro, [prod_fun_imageE] elim!. *)
Theorem IMAGE_PAIR_MAP_I_AUTO[intro]:
  !f g first second set.
    (first, second) IN set ==> (f first, g second) IN IMAGE (f ## g) set
Proof
  rw [pred_setTheory.IN_IMAGE] >> qexists_tac `(first, second)` >>
  rw [pairTheory.PAIR_MAP_THM]
QED

Theorem IMAGE_PAIR_MAP_E_AUTO[selim]:
  !f g item set conclusion.
    item IN IMAGE (f ## g) set ==>
    (!first second. item = (f first, g second) ==>
                    (first, second) IN set ==> conclusion) ==>
    conclusion
Proof
  rw [pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD] >>
  metis_tac [pairTheory.PAIR_MAP_THM, pairTheory.pair_CASES]
QED

(* src/HOL/Product_Type.thy:976-988 @ f7e02b7e. *)
Theorem PAIR_IN_IMAGE_SWAP_AUTO[simp]:
  !first second set.
    (first, second) IN IMAGE SWAP set <=> (second, first) IN set
Proof
  rw [pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD,
      pairTheory.SWAP_def] >> metis_tac []
QED

Theorem INJ_SWAP_AUTO[simp]:
  !set. INJ SWAP set UNIV
Proof
  rw [pred_setTheory.INJ_DEF, pairTheory.SWAP_def, pairTheory.PAIR_FST_SND_EQ]
  >> metis_tac []
QED

Theorem SURJ_SWAP_AUTO[simp]:
  SURJ SWAP UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> metis_tac [pairTheory.SWAP_SWAP]
QED

Theorem BIJ_SWAP_AUTO[simp]:
  BIJ SWAP UNIV UNIV
Proof
  rw [pred_setTheory.BIJ_DEF, INJ_SWAP_AUTO, SURJ_SWAP_AUTO]
QED

(* src/HOL/Product_Type.thy:1364,1367 @ f7e02b7e. *)
Theorem DISJOINT_CROSS_LEFT_AUTO[simp]:
  !common left right.
    DISJOINT (common CROSS left) (common CROSS right) <=>
    common = {} \/ DISJOINT left right
Proof
  rw [pred_setTheory.IN_DISJOINT, pred_setTheory.EXTENSION,
      pairTheory.FORALL_PROD] >> metis_tac []
QED

Theorem DISJOINT_CROSS_RIGHT_AUTO[simp]:
  !common left right.
    DISJOINT (left CROSS common) (right CROSS common) <=>
    common = {} \/ DISJOINT left right
Proof
  rw [pred_setTheory.IN_DISJOINT, pred_setTheory.EXTENSION,
      pairTheory.FORALL_PROD] >> metis_tac []
QED

(* src/HOL/Option.thy:351 @ f7e02b7e.  [finite_option_UNIV] is simp. *)
Theorem FINITE_UNIV_OPTION_AUTO[simp]:
  FINITE univ(:'a option) <=> FINITE univ(:'a)
Proof
  `univ(:'a option) = NONE INSERT IMAGE SOME univ(:'a)`
    by (rw [pred_setTheory.EXTENSION] >> Cases_on `x` >> rw []) >>
  rw [pred_setTheory.INJECTIVE_IMAGE_FINITE]
QED

(* src/HOL/Fun.thy:743 @ f7e02b7e.  [bij_betw_add] is simp for group_add;
   the statement holds for num as well. *)
Theorem BIJ_ADD_NUM_AUTO[simp]:
  !a A B. BIJ ($+ (a : num)) A B <=> IMAGE ($+ a) A = B
Proof
  rw [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF,
      pred_setTheory.EXTENSION] >> metis_tac []
QED

(* src/HOL/Fun.thy:952 @ f7e02b7e.  [the_inv_into_onto] is simp; HOL4's
   inverse on a set is LINV. *)
Theorem IMAGE_LINV_IMAGE_AUTO[simp]:
  !f A. INJ f A UNIV ==> IMAGE (LINV f A) (IMAGE f A) = A
Proof
  REPEAT STRIP_TAC >>
  REWRITE_TAC [pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE] >>
  metis_tac [pred_setTheory.LINV_DEF, pred_setTheory.IN_UNIV]
QED

(* src/HOL/Fun.thy:257 @ f7e02b7e.  [inj_on_insert] is iff; stated for
   any codomain. *)
Theorem INJ_INSERT_AUTO[iff]:
  !f a A t.
    INJ f (a INSERT A) t <=>
    INJ f A t /\ f a IN t /\ f a NOTIN IMAGE f (A DIFF {a})
Proof
  rw [pred_setTheory.INJ_INSERT] >> metis_tac []
QED

(* src/HOL/Fun.thy:881 @ f7e02b7e.  [fun_upd_apply] is simp. *)
Theorem APPLY_UPDATE_AUTO[simp]:
  !f x y z. (x =+ y) f z = if z = x then y else f z
Proof
  rw [combinTheory.APPLY_UPDATE_THM] >> metis_tac []
QED

(* src/HOL/Set.thy:670-778 @ f7e02b7e.  The eliminations of a membership
   in a complement, an intersection, a union, a difference and an
   insertion: ComplD [dest!] (:670), IntE [elim!] (:702), UnE [elim!]
   (:730), DiffE [elim!] (:755) and insertE [elim!] (:778).  Isabelle
   declares them before the image and union eliminations; they are
   declared last here, so that on a membership in a set not yet known
   they are tried before the other set eliminations of this file, as the
   [iff] views they replace were. *)
Theorem COMPL_D_AUTO[sdest]:
  !item s. item IN COMPL s ==> ~(item IN s)
Proof
  REWRITE_TAC [pred_setTheory.IN_COMPL]
QED

Theorem INTER_E_AUTO[selim]:
  !item s t conclusion.
    item IN s INTER t ==>
    (item IN s ==> item IN t ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_INTER] THEN METIS_TAC []
QED

Theorem UNION_E_AUTO[selim]:
  !item s t conclusion.
    item IN s UNION t ==>
    (item IN s ==> conclusion) ==>
    (item IN t ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_UNION] THEN METIS_TAC []
QED

Theorem DIFF_E_AUTO[selim]:
  !item s t conclusion.
    item IN s DIFF t ==>
    (item IN s ==> ~(item IN t) ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_DIFF] THEN METIS_TAC []
QED

Theorem INSERT_E_AUTO[selim]:
  !item element s conclusion.
    item IN element INSERT s ==>
    (item = element ==> conclusion) ==>
    (item IN s ==> conclusion) ==>
    conclusion
Proof
  REWRITE_TAC [pred_setTheory.IN_INSERT] THEN METIS_TAC []
QED

(* The union's introduction, stated as the [iff] view of Un_iff
   (Set.thy:717 @ f7e02b7e) it replaces, is declared last for the same
   reason: on a membership in a set not yet known it was tried first, and
   behind the other set introductions such a guess searches about three
   times as long (set_theory_L18). *)
Theorem UNION_DISJ_I_AUTO[sintro]:
  !item s t. item IN s \/ item IN t ==> item IN s UNION t
Proof
  REWRITE_TAC [pred_setTheory.IN_UNION]
QED
