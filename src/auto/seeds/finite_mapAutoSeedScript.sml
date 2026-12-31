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

(* A successful lookup gives an entry even when keys repeat
   (map_of_SomeD, src/HOL/Map.thy:281 @ f7e02b7e). Neither spelling
   is a safe destruction: a later entry can be shadowed. *)
Theorem ALOOKUP_MEM_AUTO[dest] = alistTheory.ALOOKUP_MEM
Theorem ALOOKUP_MEM_SYM_AUTO[dest] =
  CONV_RULE (STRIP_QUANT_CONV (LAND_CONV SYM_CONV)) alistTheory.ALOOKUP_MEM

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

(* Map.thy @ f7e02b7e's simp declarations as finite-map facts: Isabelle's
   [m ++ n] is [FUNION n m] (its addition is right-biased),
   [m(xs [|->] ys)] is [m |++ ZIP (xs, ys)], [m |` A] is [DRESTRICT m A]
   and [m(x := None)] is [m \\ x]. *)

(* src/HOL/Map.thy:155 @ f7e02b7e.  [image_map_upd] is simp. *)
Theorem IMAGE_OPTION_UPDATE_AUTO[simp]:
  !m x y A.
    x NOTIN A ==> IMAGE ((x =+ SOME y) (m : 'a -> 'b option)) A = IMAGE m A
Proof
  rw [pred_setTheory.EXTENSION, combinTheory.APPLY_UPDATE_THM] >>
  metis_tac []
QED

(* src/HOL/Map.thy:170,177 @ f7e02b7e. *)
Theorem ALIST_TO_FMAP_EQ_FEMPTY_AUTO[simp]:
  !xys. alist_to_fmap xys = FEMPTY <=> xys = []
Proof
  Cases >> rw [] >> Cases_on `h` >> rw []
QED

Theorem FEMPTY_EQ_ALIST_TO_FMAP_AUTO[simp]:
  !xys. FEMPTY = alist_to_fmap xys <=> xys = []
Proof
  metis_tac [ALIST_TO_FMAP_EQ_FEMPTY_AUTO]
QED

(* src/HOL/Map.thy:201 @ f7e02b7e. *)
Theorem ALOOKUP_ZIP_NONE_AUTO[simp]:
  !xs ys x.
    LENGTH xs = LENGTH ys ==> (ALOOKUP (ZIP (xs, ys)) x = NONE <=> ~MEM x xs)
Proof
  rw [alistTheory.ALOOKUP_NONE, listTheory.MAP_ZIP]
QED

(* src/HOL/Map.thy:331,332 @ f7e02b7e.  [map_comp_simps]. *)
Theorem FLOOKUP_F_O_F_NONE_AUTO[simp]:
  !m1 m2 k. FLOOKUP m2 k = NONE ==> FLOOKUP (m1 f_o_f m2) k = NONE
Proof
  rw [FLOOKUP_DEF, f_o_f_DEF] >> fs []
QED

Theorem FLOOKUP_F_O_F_SOME_AUTO[simp]:
  !m1 m2 k k'.
    FLOOKUP m2 k = SOME k' ==> FLOOKUP (m1 f_o_f m2) k = FLOOKUP m1 k'
Proof
  rw [FLOOKUP_DEF, f_o_f_DEF] >> fs [] >> metis_tac []
QED

(* src/HOL/Map.thy:352,369 @ f7e02b7e.  [map_add_assoc] nests to the
   left in Isabelle's order, which is to the right in FUNION's. *)
Theorem FUNION_ASSOC_AUTO[simp] = GSYM finite_mapTheory.FUNION_ASSOC
Theorem FUNION_FUPDATE_AUTO[simp] = finite_mapTheory.FUNION_FUPDATE_1

(* src/HOL/Map.thy:372 @ f7e02b7e. *)
Theorem FUNION_FUPDATE_LIST_AUTO[simp]:
  !m1 m2 l. FUNION (m2 |++ l) m1 = FUNION m2 m1 |++ l
Proof
  Induct_on `l` >> rw [FUPDATE_LIST_THM] >> Cases_on `h` >>
  rw [FUNION_FUPDATE_1] >> metis_tac [FUNION_FUPDATE_1]
QED

(* src/HOL/Map.thy:394 @ f7e02b7e.  [inj_on_map_add_dom] is iff. *)
Theorem INJ_FLOOKUP_FUNION_AUTO[iff]:
  !m m'.
    INJ (FLOOKUP (FUNION m' m)) (FDOM m') UNIV <=>
    INJ (FLOOKUP m') (FDOM m') UNIV
Proof
  rw [pred_setTheory.INJ_DEF, FLOOKUP_FUNION] >> eq_tac >> rw [] >>
  res_tac >> fs [FLOOKUP_DEF] >> rfs [] >> metis_tac []
QED

(* src/HOL/Map.thy:414,432,727,887,925 @ f7e02b7e. *)
Theorem DRESTRICT_EMPTY_AUTO[simp] = finite_mapTheory.DRESTRICT_IS_FEMPTY
Theorem FDOM_DRESTRICT_AUTO[simp] = finite_mapTheory.FDOM_DRESTRICT
Theorem DOMSUB_NOT_IN_DOM_AUTO[simp] = finite_mapTheory.DOMSUB_NOT_IN_DOM
Theorem SUBMAP_FUNION_AUTO[simp] =
  CONJUNCT1 finite_mapTheory.SUBMAP_FUNION_ID
Theorem FUNION_EQ_FEMPTY_AUTO[simp] = finite_mapTheory.FUNION_EQ_FEMPTY

(* src/HOL/Map.thy:929 @ f7e02b7e. *)
Theorem FEMPTY_EQ_FUNION_AUTO[simp]:
  !f g. FEMPTY = FUNION g f <=> f = FEMPTY /\ g = FEMPTY
Proof
  rw [Once EQ_SYM_EQ, FUNION_EQ_FEMPTY] >> metis_tac []
QED

(* src/HOL/Map.thy:423,426 @ f7e02b7e. *)
Theorem FLOOKUP_DRESTRICT_IN_AUTO[simp]:
  !m A x. x IN A ==> FLOOKUP (DRESTRICT m A) x = FLOOKUP m x
Proof
  rw [FLOOKUP_DRESTRICT]
QED

Theorem FLOOKUP_DRESTRICT_OUT_AUTO[simp]:
  !m A x. x NOTIN A ==> FLOOKUP (DRESTRICT m A) x = NONE
Proof
  rw [FLOOKUP_DRESTRICT]
QED

(* src/HOL/Map.thy:445 @ f7e02b7e.  [fun_upd_None_restrict]. *)
Theorem DRESTRICT_DOMSUB_AUTO[simp]:
  !m D x.
    DRESTRICT m D \\ x =
    if x IN D then DRESTRICT m (D DIFF {x}) else DRESTRICT m D
Proof
  rw [DRESTRICT_DOMSUB] >>
  rw [fmap_EXT, FDOM_DRESTRICT, DRESTRICT_DEF, pred_setTheory.EXTENSION] >>
  metis_tac []
QED

(* src/HOL/Map.thy:467-547 @ f7e02b7e.  [map_upds_*], [fun_upds_*],
   [restrict_map_upds]. *)
Theorem FUPDATE_LIST_ZIP_NIL1_AUTO[simp]:
  !m bs. m |++ ZIP ([], bs) = m
Proof
  Cases_on `bs` >> rw [FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem FUPDATE_LIST_ZIP_NIL2_AUTO[simp]:
  !m xs. m |++ ZIP (xs, []) = m
Proof
  Cases_on `xs` >> rw [FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem FUPDATE_LIST_ZIP_CONS_AUTO[simp]:
  !m a xs b ys.
    m |++ ZIP (a :: xs, b :: ys) = (m |+ (a, b)) |++ ZIP (xs, ys)
Proof
  rw [FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem FUPDATE_LIST_ZIP_SNOC_AUTO[simp]:
  !xs ys m x.
    LENGTH xs < LENGTH ys ==>
    m |++ ZIP (xs ++ [x], ys) =
    (m |++ ZIP (xs, ys)) |+ (x, EL (LENGTH xs) ys)
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def, FLOOKUP_UPDATE]
QED

Theorem FUPDATE_LIST_ZIP_LUPDATE_AUTO[simp]:
  !xs ys m i y.
    LENGTH xs <= i ==> m |++ ZIP (xs, LUPDATE y i ys) = m |++ ZIP (xs, ys)
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >> Cases_on `i` >>
  fs [listTheory.LUPDATE_def, FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem FUPDATE_LIST_ZIP_TWIST_AUTO[simp]:
  !xs ys m a b.
    ~MEM a xs ==>
    (m |+ (a, b)) |++ ZIP (xs, ys) = (m |++ ZIP (xs, ys)) |+ (a, b)
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def] >>
  metis_tac [FUPDATE_COMMUTES]
QED

Theorem FLOOKUP_FUPDATE_LIST_ZIP_AUTO[simp]:
  !xs ys f x.
    ~MEM x xs ==> FLOOKUP (f |++ ZIP (xs, ys)) x = FLOOKUP f x
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def, FLOOKUP_UPDATE]
QED

Theorem FUPDATE_LIST_ZIP_APPEND1_AUTO[simp]:
  !xs ys m zs.
    LENGTH xs = LENGTH ys ==> m |++ ZIP (xs ++ zs, ys) = m |++ ZIP (xs, ys)
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem FUPDATE_LIST_ZIP_APPEND2_AUTO[simp]:
  !xs ys m zs.
    LENGTH xs = LENGTH ys ==> m |++ ZIP (xs, ys ++ zs) = m |++ ZIP (xs, ys)
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def]
QED

Theorem DRESTRICT_FUPDATE_LIST_ZIP_AUTO[simp]:
  !xs ys m D.
    LENGTH xs = LENGTH ys /\ set xs SUBSET D ==>
    DRESTRICT (m |++ ZIP (xs, ys)) D =
    DRESTRICT m (D DIFF set xs) |++ ZIP (xs, ys)
Proof
  rw [FLOOKUP_EXT, FUN_EQ_THM, alistTheory.FLOOKUP_FUPDATE_LIST,
      FLOOKUP_DRESTRICT] >> CASE_TAC >>
  fs [alistTheory.ALOOKUP_NONE, listTheory.MAP_REVERSE] >>
  rfs [listTheory.MAP_ZIP] >> imp_res_tac alistTheory.ALOOKUP_MEM >>
  fs [listTheory.MEM_REVERSE] >>
  `MEM x (MAP FST (ZIP (xs, ys)))`
    by (fs [listTheory.MEM_MAP] >> metis_tac [pairTheory.FST]) >>
  rfs [listTheory.MAP_ZIP, pred_setTheory.SUBSET_DEF]
QED

(* src/HOL/Map.thy:581 @ f7e02b7e.  [dom_fun_upd], for maps as option
   functions. *)
Theorem OPTION_DOMAIN_UPDATE_AUTO[simp]:
  !x y f.
    {a | (x =+ y) f a <> NONE} =
    if y = NONE then {a | (f : 'a -> 'b option) a <> NONE} DIFF {x}
    else x INSERT {a | f a <> NONE}
Proof
  rw [pred_setTheory.EXTENSION, combinTheory.APPLY_UPDATE_THM] >>
  metis_tac []
QED

(* src/HOL/Map.thy:602 @ f7e02b7e. *)
Theorem FDOM_FUPDATE_LIST_ZIP_AUTO[simp]:
  !xs ys m.
    FDOM (m |++ ZIP (xs, ys)) = set (TAKE (LENGTH ys) xs) UNION FDOM m
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def] >>
  rw [pred_setTheory.EXTENSION] >> metis_tac []
QED

(* src/HOL/Map.thy:723 @ f7e02b7e. *)
Theorem FRANGE_FUPDATE_NEW_AUTO[simp]:
  !m a b. FLOOKUP m a = NONE ==> FRANGE (m |+ (a, b)) = b INSERT FRANGE m
Proof
  rw [FLOOKUP_DEF, FRANGE_FUPDATE, GSYM fmap_domsub, DOMSUB_NOT_IN_DOM]
QED

(* src/HOL/Map.thy:863,866 @ f7e02b7e. *)
Theorem SUBMAP_DOMSUB_FUPDATE_AUTO[simp]:
  !m1 m2 x y. m1 SUBMAP m2 ==> (m1 \\ x) SUBMAP (m2 |+ (x, y))
Proof
  rw [SUBMAP_DEF, DOMSUB_FAPPLY_THM, FAPPLY_FUPDATE_THM] >> fs []
QED

Theorem SUBMAP_FUPDATE_LIST_ZIP_AUTO[simp]:
  !xs ys f g.
    f SUBMAP g ==> (f |++ ZIP (xs, ys)) SUBMAP (g |++ ZIP (xs, ys))
Proof
  Induct >> rpt strip_tac >> Cases_on `ys` >>
  fs [FUPDATE_LIST_THM, listTheory.ZIP_def] >>
  first_x_assum irule >> fs [SUBMAP_DEF, FAPPLY_FUPDATE_THM] >> rw []
QED
