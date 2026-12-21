Theory finite_mapAutoSeed
Ancestors
  finite_map alist
Libs
  clasetLib clasimpLib

(* src/HOL/Map.thy:355,359,363 @ f7e02b7e.  Isabelle's map addition is
   right-biased, whereas FUNION is left-biased.  Isabelle declares
   [map_add_SomeD] [dest!] and [map_add_find_right] [simp] and leaves
   the equivalence [map_add_Some_iff] undeclared.  Declared here as the
   equivalence [iff]: seedAudit's prover stack cannot show the safe
   destruction's second branch preserves its major premise, which needs
   FLOOKUP_FUNION, and the assembled corpus admits no waiver. *)
Theorem FMAP_AUTO_FUNION_SOME[iff]:
  FLOOKUP (FUNION n m) k = SOME x <=>
  FLOOKUP n k = SOME x \/
  FLOOKUP n k = NONE /\ FLOOKUP m k = SOME x
Proof
  Cases_on `FLOOKUP n k`
  >> simp [finite_mapTheory.FLOOKUP_FUNION]
QED

(* src/HOL/Map.thy:366 @ f7e02b7e.  [map_add_None] is iff. *)
Theorem FMAP_AUTO_FUNION_NONE[iff]:
  FLOOKUP (FUNION n m) k = NONE <=>
  FLOOKUP n k = NONE /\ FLOOKUP m k = NONE
Proof
  Cases_on `FLOOKUP n k` >>
  simp [finite_mapTheory.FLOOKUP_FUNION]
QED

(* src/HOL/Map.thy:575 @ f7e02b7e.  [domIff] is [iff, simp del]: the
   claset reads a domain membership as a defined lookup, safely in both
   directions, and the simpset leaves it a membership.  Here clasimp's
   simpset reads it as well, so a membership under a function or a
   filter is read where the claset cannot take it apart.  It is stated
   in the form srw_ss leaves a defined lookup in, an existential value:
   stated as a lookup other than NONE it costs the simplifier a second
   rewrite at each use, and every search that meets a NONE a candidate
   rewrite to rule out.

   The rewrite is [clasimp_simp], not [simp]: FLOOKUP_DEF reads a lookup
   as a domain membership, the rewrite reads that membership back as a
   lookup, and in srw_ss the two loop in every plain simp a descendant
   theory passes FLOOKUP_DEF to -- the simp del Isabelle gives it.  For
   the same reason it comes after the rules, whose proofs unfold FLOOKUP
   to the membership it reads. *)
Theorem FMAP_AUTO_FLOOKUP_DOM_I[sintro]:
  !f k. FLOOKUP f k <> NONE ==> k IN FDOM f
Proof
  simp [finite_mapTheory.FLOOKUP_DEF]
QED

Theorem FMAP_AUTO_FLOOKUP_DOM_D[sdest]:
  !f k. k IN FDOM f ==> FLOOKUP f k <> NONE
Proof
  simp [finite_mapTheory.FLOOKUP_DEF]
QED

Theorem FMAP_AUTO_FLOOKUP_DOM[clasimp_simp]:
  k IN FDOM f <=> ?v. FLOOKUP f k = SOME v
Proof
  simp [finite_mapTheory.FLOOKUP_DEF]
QED

(* No Isabelle declaration.  Map.thy:638 @ f7e02b7e ([dom_minus],
   [unfolding dom_def by simp]) is lost without these two; why
   Isabelle's simp needs no such rule is not yet diagnosed.  Kept until
   it is. *)
Theorem OPTION_DOMAIN_NEQ_NONE_AUTO[iff]:
  !mapping missing key.
    mapping missing = NONE ==>
    (((?value. mapping key = SOME value) /\ key <> missing) <=>
     ?value. mapping key = SOME value)
Proof
  rw[EQ_IMP_THM]
  >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

Theorem OPTION_DOMAIN_NEQ_NONE_CONJ_AUTO[iff]:
  !mapping missing key guard.
    mapping missing = NONE ==>
    (((?value. mapping key = SOME value) /\ key <> missing /\ guard) <=>
     (?value. mapping key = SOME value) /\ guard)
Proof
  rw[EQ_IMP_THM]
  >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

(* A successful lookup is the canonical simplifier consequence of a
   distinct association-list membership.  This is Isabelle Map.thy's
   map_of_is_SomeI rule in HOL4's ALOOKUP representation. *)
Theorem ALOOKUP_ALL_DISTINCT_MEM_AUTO[simp]:
  !association key value.
    ALL_DISTINCT (MAP FST association) /\
    MEM (key, value) association ==>
    ALOOKUP association key = SOME value
Proof
  rpt gen_tac
  >> MATCH_ACCEPT_TAC alistTheory.ALOOKUP_ALL_DISTINCT_MEM
QED

(* src/HOL/Map.thy:185 @ f7e02b7e.  [map_of_eq_Some_iff] is simp. *)
Theorem ALOOKUP_EQ_SOME_DISTINCT_AUTO[iff]:
  !association key value.
    ALL_DISTINCT (MAP FST association) ==>
    (ALOOKUP association key = SOME value <=>
     MEM (key, value) association)
Proof
  rw[boolTheory.EQ_IMP_THM]
  >- metis_tac[alistTheory.ALOOKUP_MEM]
  >> metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM]
QED

(* src/HOL/Map.thy:565 @ f7e02b7e.  [dom_eq_empty_conv] is simp. *)
Theorem FDOM_EQ_EMPTY_AUTO[iff] = finite_mapTheory.FDOM_EQ_EMPTY

val _ =
  List.app
    (clasetLib.export_rule
      {kind = clasetRules.Intro, safe = true, prio = NONE})
    ["finite_map.SUBMAP_FEMPTY", "finite_map.SUBMAP_REFL"]

(* Beyond Isabelle's declarations: the empty-domain equation read the
   other way round, and the submap order's facts as rules. *)
Theorem FDOM_EQ_EMPTY_SYM_AUTO[iff] = finite_mapTheory.FDOM_EQ_EMPTY_SYM
Theorem FEMPTY_SUBMAP_AUTO[iff] = finite_mapTheory.FEMPTY_SUBMAP
Theorem SUBMAP_ANTISYM_AUTO[iff] = finite_mapTheory.SUBMAP_ANTISYM

val _ =
  clasetLib.export_rule
    {kind = clasetRules.Forward, safe = false, prio = SOME 10}
    "finite_map.SUBMAP_TRANS"
