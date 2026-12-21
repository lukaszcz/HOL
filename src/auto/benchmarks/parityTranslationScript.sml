Theory parityTranslation
Ancestors
  sorting relation integer string alist set_relation monoid bit

(* Isabelle/HOL src/HOL/List.thy:5911-5974.  Unlike HOL4's adjacent
   SORTED predicate, sorted_wrt relates every earlier element to every
   later element. *)
Definition source_sorted_wrt_def:
  (source_sorted_wrt relation ([] : 'a list) <=> T) /\
  (source_sorted_wrt relation (head::tail) <=>
     (!item. MEM item tail ==> relation head item) /\
     source_sorted_wrt relation tail)
End

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:399-442.  A source linorder is represented by its
   explicit weak ordering relation.  Isabelle's [sorted] is
   [sorted_wrt (<=)] -- the all-pairs reading, not HOL4's adjacent
   SORTED, which the two agree with only for a transitive relation.
   Isabelle's strict operation is HOL4's STRORD construction on that
   relation. *)
Definition source_sorted_def:
  source_sorted le (xs : 'a list) = source_sorted_wrt le xs
End

(* Isabelle has no [strict_sorted] constant: it writes [sorted_wrt (<)]
   inline, so its goals carry [sorted_wrt]'s own equations and nothing
   else.  Reading the notation onto SORTED instead would hand a goal the
   adjacent predicate where the source had the all-pairs one, and the
   cons equation Isabelle proves [strict_sorted_simps] from would not be
   there. *)
Definition source_strict_sorted_def:
  source_strict_sorted le (xs : 'a list) =
    source_sorted_wrt (relation$STRORD le) xs
End

Theorem source_sorted_wrt_bridge:
  !relation xs.
    relation$transitive relation ==>
    (source_sorted_wrt relation xs <=>
     sorting$SORTED relation xs)
Proof
  gen_tac
  >> Induct
  >- simp[source_sorted_wrt_def]
  >> simp[source_sorted_wrt_def, sortingTheory.SORTED_EQ,
          CONJ_COMM]
QED

(* [sorted] and HOL4's SORTED agree exactly when the relation is
   transitive, which is what the source linorder always supplies. *)
Theorem source_sorted_bridge:
  !le xs : 'a list.
    relation$transitive le ==>
    (source_sorted le xs <=> sorting$SORTED le xs)
Proof
  simp[source_sorted_def, source_sorted_wrt_bridge]
QED

Theorem source_strict_sorted_bridge:
  !le xs : 'a list.
    relation$transitive (relation$STRORD le) ==>
    (source_strict_sorted le xs <=>
     sorting$SORTED (relation$STRORD le) xs)
Proof
  simp[source_strict_sorted_def, source_sorted_wrt_bridge]
QED

Theorem source_sorted_wrt_nth_less:
  !relation xs.
    source_sorted_wrt relation xs <=>
    !left right.
      left < right ==> right < LENGTH xs ==>
      relation (EL left xs) (EL right xs)
Proof
  gen_tac
  >> Induct
  >- simp[source_sorted_wrt_def]
  >> simp[source_sorted_wrt_def, listTheory.MEM_EL]
  >> gen_tac
  >> eq_tac
  >- (strip_tac
      >> rpt gen_tac
      >> strip_tac
      >> Cases_on `left`
      >> Cases_on `right`
      >> fs[]
      >> metis_tac[])
  >> strip_tac
  >> conj_tac
  >- (rpt gen_tac
      >> strip_tac
      >> fs[]
      >> qpat_x_assum `!left right. _`
           (qspecl_then [`0`, `SUC n`] mp_tac)
      >> simp[])
  >> rpt gen_tac
  >> strip_tac
  >> qpat_x_assum `!left right. _`
       (qspecl_then [`SUC left`, `SUC right`] mp_tac)
  >> simp[]
QED

Theorem source_weak_linear_transitive:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==> relation$transitive le
Proof
  simp[relationTheory.WeakLinearOrder,
       relationTheory.WeakOrder]
QED

Theorem source_weak_linear_reflexive:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==> relation$reflexive le
Proof
  simp[relationTheory.WeakLinearOrder,
       relationTheory.WeakOrder]
QED

Theorem source_weak_linear_antisymmetric:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    relation$antisymmetric le
Proof
  simp[relationTheory.WeakLinearOrder,
       relationTheory.WeakOrder]
QED

(* src/HOL/Orderings.thy:208 @ f7e02b7e: [order_refl] [iff], stated on
   the premise the translation makes of the class. *)
Theorem source_weak_linear_refl:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==> !value. le value value
Proof
  rpt strip_tac
  >> drule source_weak_linear_reflexive
  >> simp[relationTheory.reflexive_def]
QED

(* src/HOL/Orderings.thy:228 @ f7e02b7e: [less_irrefl] [iff], stated on
   the premise the translation makes of the class. *)
Theorem source_strong_linear_irrefl:
  !lt : 'a -> 'a -> bool.
    relation$StrongLinearOrder lt ==> !value. ~lt value value
Proof
  simp[relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
       relationTheory.irreflexive_def]
QED

Theorem source_sorted_wrt_length01:
  !relation xs.
    LENGTH xs <= 1 ==> source_sorted_wrt relation xs
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >- simp[source_sorted_wrt_def]
  >> Cases_on `t`
  >> simp[source_sorted_wrt_def]
QED

Theorem source_sorted_wrt_drop:
  !relation count xs.
    source_sorted_wrt relation xs ==>
    source_sorted_wrt relation (DROP count xs)
Proof
  gen_tac
  >> Induct
  >- simp[]
  >> Cases_on `xs`
  >> simp[source_sorted_wrt_def]
QED

Theorem source_sorted_wrt_append:
  !relation xs ys.
    source_sorted_wrt relation (xs ++ ys) <=>
    source_sorted_wrt relation xs /\ source_sorted_wrt relation ys /\
    (!left right. MEM left xs ==> MEM right ys ==> relation left right)
Proof
  gen_tac
  >> Induct
  >- simp[source_sorted_wrt_def]
  >> simp[source_sorted_wrt_def]
  >> metis_tac[]
QED

Theorem source_sorted_wrt_map:
  !relation function xs.
    source_sorted_wrt relation (MAP function xs) <=>
    source_sorted_wrt
      (\left right. relation (function left) (function right)) xs
Proof
  ntac 2 gen_tac
  >> Induct
  >> simp[source_sorted_wrt_def, listTheory.MEM_MAP]
  >> metis_tac[]
QED

Theorem source_sorted_wrt_mono_rel:
  !weaker stronger xs.
    (!left right.
       MEM left xs ==> MEM right xs ==> stronger left right ==>
       weaker left right) ==>
    source_sorted_wrt stronger xs ==> source_sorted_wrt weaker xs
Proof
  ntac 2 gen_tac
  >> Induct
  >> simp[source_sorted_wrt_def]
  >> metis_tac[]
QED

Theorem source_sorted_wrt_iff_nth_Suc_transp:
  !relation xs.
    relation$transitive relation ==>
    (source_sorted_wrt relation xs <=>
     !index. SUC index < LENGTH xs ==>
             relation (EL index xs) (EL (SUC index) xs))
Proof
  rpt strip_tac
  >> simp[source_sorted_wrt_bridge, sortingTheory.SORTED_EL_SUC]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:6049.  The [<] characterisation of [sorted], with
   its two antecedents curried; sorting$SORTED_EL_LESS conjoins them
   and is stated on HOL4's own SORTED. *)
Theorem source_sorted_iff_nth_mono_less:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs.
      (source_sorted le xs <=>
       !left right.
         left < right ==> right < LENGTH xs ==>
         le (EL left xs) (EL right xs))
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> simp[source_sorted_bridge, sortingTheory.SORTED_EL_LESS]
  >> metis_tac[]
QED

Theorem source_sorted_iff_nth_mono:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs.
      (source_sorted le xs <=>
       !left right.
         left <= right ==> right < LENGTH xs ==>
         le (EL left xs) (EL right xs))
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> drule source_weak_linear_refl
  >> strip_tac
  >> simp[source_sorted_bridge, sortingTheory.SORTED_EL_LESS]
  >> eq_tac
  >> rpt strip_tac
  >- (Cases_on `left = right` >> simp[] >> first_x_assum irule >> simp[])
  >> first_x_assum irule
  >> simp[]
QED

Theorem source_sorted_same:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !value xs.
      source_sorted le (FILTER (\item. item = value) xs)
Proof
  rpt strip_tac
  >> Induct_on `xs`
  >- simp[source_sorted_def, source_sorted_wrt_def]
  >> simp[source_sorted_def]
  >> Cases_on `h = value`
  >> fs[source_sorted_def, source_sorted_wrt_def, listTheory.MEM_FILTER]
  >> metis_tac[source_weak_linear_refl]
QED

(* src/HOL/List.thy:6191 @ f7e02b7e: [sorted_map_same]. *)
Theorem source_sorted_map_same:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function selector xs.
      source_sorted le
        (MAP function (FILTER (\item. function item = selector xs) xs))
Proof
  rpt strip_tac
  >> drule source_sorted_same
  >> disch_then (qspecl_then [`selector xs`, `MAP function xs`] mp_tac)
  >> simp[rich_listTheory.FILTER_MAP, combinTheory.o_DEF]
QED

Theorem source_strord_transitive:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    relation$transitive (relation$STRORD le)
Proof
  rpt strip_tac
  >> `relation$WeakOrder le` by
       fs[relationTheory.WeakLinearOrder]
  >> `relation$Order le` by
       metis_tac[relationTheory.WeakOrd_Ord]
  >> `relation$StrongOrder (relation$STRORD le)` by
       metis_tac[relationTheory.STRORD_Strong]
  >> fs[relationTheory.StrongOrder]
QED

Theorem source_strict_sorted_iff:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs.
      (source_strict_sorted le xs <=>
       source_sorted le xs /\ ALL_DISTINCT xs)
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> `relation$transitive (relation$STRORD le)`
       by metis_tac[source_strord_transitive]
  >> simp[source_sorted_bridge, source_strict_sorted_bridge]
  >> Induct_on `xs`
  >- simp[]
  >> rw[sortingTheory.SORTED_EQ, relationTheory.STRORD,
        boolTheory.FORALL_AND_THM]
  >> metis_tac[]
QED

(* src/HOL/List.thy:6737 @ f7e02b7e [strict_sorted_equal], in
   linorder: two strictly sorted lists with one set are equal. *)
Theorem source_strict_sorted_equal:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs ys.
      source_strict_sorted le xs /\
      source_strict_sorted le ys /\
      LIST_TO_SET ys = LIST_TO_SET xs ==>
      ys = xs
Proof
  metis_tac[source_strict_sorted_iff, source_sorted_bridge,
            source_weak_linear_transitive,
            source_weak_linear_antisymmetric,
            sortingTheory.SORTED_ALL_DISTINCT_LIST_TO_SET_EQ]
QED

(* src/HOL/List.thy:6123 @ f7e02b7e [sorted_distinct_set_unique], stated
   in linorder (:6015). *)
Theorem source_sorted_all_distinct_unique:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs ys.
      source_sorted le xs ==>
      ALL_DISTINCT xs ==>
      source_sorted le ys ==>
      ALL_DISTINCT ys ==>
      LIST_TO_SET xs = LIST_TO_SET ys ==>
      xs = ys
Proof
  metis_tac[source_sorted_bridge, source_weak_linear_transitive,
            source_weak_linear_antisymmetric,
            sortingTheory.SORTED_ALL_DISTINCT_LIST_TO_SET_EQ]
QED

(* Isabelle/HOL src/HOL/List.thy:6222-6400.  The source insertion
   sort is parameterized here by its weak linear order. *)
Definition source_insort_key_def:
  (source_insort_key le function value [] = [value]) /\
  (source_insort_key le function value (head::tail) =
     if le (function value) (function head) then
       value::head::tail
     else
       head::source_insort_key le function value tail)
End

Definition source_insort_def:
  source_insort le value xs =
    source_insort_key le I value xs
End

Definition source_sort_key_def:
  (source_sort_key le function [] = []) /\
  (source_sort_key le function (head::tail) =
     source_insort_key le function head
       (source_sort_key le function tail))
End

Definition source_sort_def:
  source_sort le xs = source_sort_key le I xs
End

Definition source_insort_insert_key_def:
  source_insort_insert_key le function value xs =
    if function value IN IMAGE function (LIST_TO_SET xs) then xs
    else source_insort_key le function value xs
End

Definition source_insort_insert_def:
  source_insort_insert le value xs =
    source_insort_insert_key le I value xs
End

Theorem source_set_insort_key:
  !le function value xs.
    LIST_TO_SET (source_insort_key le function value xs) =
    value INSERT LIST_TO_SET xs
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_insort_key_def]
  >> gen_tac
  >> IF_CASES_TAC
  >> simp[pred_setTheory.EXTENSION]
  >> metis_tac[]
QED

Theorem source_map_insort_key:
  !le function value xs.
    MAP function (source_insort_key le function value xs) =
    source_insort le (function value) (MAP function xs)
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_insort_def, source_insort_key_def,
          combinTheory.I_THM]
  >> Cases_on `le (function value) (function h)`
  >> simp[source_insort_def, source_insort_key_def,
          combinTheory.I_THM]
QED

Theorem source_sorted_insort_identity:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !value xs.
      (source_sorted le
         (source_insort_key le I value xs) <=>
       source_sorted le xs)
Proof
  gen_tac
  >> strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> gen_tac
  >> Induct_on `xs`
  >- simp[source_sorted_def, source_sorted_wrt_def,
          source_insort_key_def]
  >> rw[source_insort_key_def]
  >> fs[source_sorted_bridge, sortingTheory.SORTED_EQ,
        source_set_insort_key, combinTheory.I_THM,
        relationTheory.WeakLinearOrder_dichotomy,
        relationTheory.WeakOrder]
  >> rfs[source_sorted_bridge]
  >> metis_tac[]
QED

Theorem source_sorted_insort:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !value xs.
      (source_sorted le (source_insort le value xs) <=>
       source_sorted le xs)
Proof
  simp[source_insort_def, source_sorted_insort_identity]
QED

Theorem source_sorted_insort_key:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function value xs.
      (source_sorted le
         (MAP function
           (source_insort_key le function value xs)) <=>
       source_sorted le (MAP function xs))
Proof
  simp[source_map_insort_key, source_sorted_insort]
QED

Theorem source_sorted_sort_key:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function xs.
      source_sorted le (MAP function
        (source_sort_key le function xs))
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> Induct_on `xs`
  >- simp[source_sort_key_def, source_sorted_bridge]
  >> simp[source_sort_key_def, source_sorted_insort_key]
QED

Theorem source_sorted_sort:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs. source_sorted le (source_sort le xs)
Proof
  gen_tac
  >> strip_tac
  >> gen_tac
  >> simp[source_sort_def]
  >> drule source_sorted_sort_key
  >> strip_tac
  >> first_x_assum (qspecl_then [`I`, `xs`] mp_tac)
  >> simp[]
QED

Theorem source_insort_key_is_cons:
  !le function value xs.
    (!item.
       MEM item xs ==>
       le (function value) (function item)) ==>
    source_insort_key le function value xs = value::xs
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >> simp[source_insort_key_def]
QED

Theorem source_sort_key_id_if_sorted:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function xs.
      source_sorted le (MAP function xs) ==>
      source_sort_key le function xs = xs
Proof
  gen_tac
  >> strip_tac
  >> gen_tac
  >> Induct_on `xs`
  >- simp[source_sort_key_def]
  >> rpt strip_tac
  >> `source_sorted le (MAP function xs)` by
       fs[source_sorted_def, source_sorted_wrt_def]
  >> `source_sort_key le function xs = xs` by metis_tac[]
  >> `!mapped.
        MEM mapped (MAP function xs) ==>
        le (function h) mapped` by
       fs[source_sorted_def, source_sorted_wrt_def]
  >> simp[source_sort_key_def]
  >> irule source_insort_key_is_cons
  >> rpt strip_tac
  >> qpat_x_assum
       `!mapped.
          MEM mapped (MAP function xs) ==>
          le (function h) mapped`
       (qspec_then `function item` mp_tac)
  >> disch_then match_mp_tac
  >> simp[listTheory.MEM_MAP]
  >> qexists_tac `item`
  >> simp[]
QED

Theorem source_sorted_sort_id:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !xs.
      source_sorted le xs ==>
      source_sort le xs = xs
Proof
  simp[source_sort_def]
  >> metis_tac[source_sort_key_id_if_sorted,
               listTheory.MAP_ID]
QED

Theorem source_sorted_replicate:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !n value.
      source_sorted le (REPLICATE n value)
Proof
  gen_tac
  >> strip_tac
  >> drule source_sorted_same
  >> strip_tac
  >> rpt gen_tac
  >> `FILTER (\item. item = value) (REPLICATE n value) =
      REPLICATE n value` by
       (Induct_on `n` >> simp[])
  >> first_x_assum
       (qspecl_then [`value`, `REPLICATE n value`] mp_tac)
  >> simp[]
QED

Theorem source_insort_insert_key_triv:
  !le function value xs.
    function value IN IMAGE function (LIST_TO_SET xs) ==>
    source_insort_insert_key le function value xs = xs
Proof
  simp[source_insort_insert_key_def]
  >> metis_tac[]
QED

Theorem source_insort_insert_insort_key:
  !le function value xs.
    function value NOTIN IMAGE function (LIST_TO_SET xs) ==>
    source_insort_insert_key le function value xs =
    source_insort_key le function value xs
Proof
  simp[source_insort_insert_key_def]
  >> metis_tac[]
QED

Theorem source_sorted_insort_insert_key:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function value xs.
      source_sorted le (MAP function xs) ==>
      source_sorted le
        (MAP function
          (source_insort_insert_key le function value xs))
Proof
  simp[source_insort_insert_key_def]
  >> metis_tac[source_sorted_insort_key]
QED

Definition source_stable_sort_key_def:
  source_stable_sort_key le sorter <=>
    !function xs key.
      FILTER (\value. function value = key)
        (sorter le function xs) =
      FILTER (\value. function value = key) xs
End

Theorem source_filter_insort_key:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function value xs key.
      FILTER (\item. function item = key)
        (source_insort_key le function value xs) =
      if function value = key then
        value::FILTER (\item. function item = key) xs
      else
        FILTER (\item. function item = key) xs
Proof
  gen_tac
  >> strip_tac
  >> gen_tac
  >> gen_tac
  >> Induct_on `xs`
  >- simp[source_insort_key_def]
  >> rpt gen_tac
  >> rw[source_insort_key_def]
  >> Cases_on `function value = key`
  >> Cases_on `function h = key`
  >> fs[]
  >> metis_tac[source_weak_linear_refl]
QED

Theorem source_sort_key_stable:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function xs key.
      FILTER (\value. function value = key)
        (source_sort_key le function xs) =
      FILTER (\value. function value = key) xs
Proof
  gen_tac
  >> strip_tac
  >> gen_tac
  >> Induct_on `xs`
  >- simp[source_sort_key_def]
  >> gen_tac
  >> simp[source_sort_key_def, source_filter_insort_key]
QED

Definition source_transpose_def:
  source_transpose rows =
    GENLIST
      (\index.
         MAP (\row. EL index row)
           (FILTER (\row. index < LENGTH row) rows))
      (rich_list$MAX_LIST (MAP LENGTH rows))
End

Theorem source_nth_transpose:
  !rows : 'a list list.
    !index.
      index < LENGTH (source_transpose rows) ==>
      EL index (source_transpose rows) =
      MAP (\row. EL index row) (FILTER (\row. index < LENGTH row) rows)
Proof
  rw[source_transpose_def]
QED

Theorem source_length_insort_key:
  !le function value xs.
    LENGTH (source_insort_key le function value xs) =
    SUC (LENGTH xs)
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_insort_key_def]
  >> Cases_on `le (function value) (function h)`
  >> simp[]
QED

Theorem source_set_sort_key:
  !le function xs.
    LIST_TO_SET (source_sort_key le function xs) =
    LIST_TO_SET xs
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_sort_key_def, source_set_insort_key]
QED

Theorem source_length_sort_key:
  !le function xs.
    LENGTH (source_sort_key le function xs) = LENGTH xs
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_sort_key_def, source_length_insort_key]
QED

Theorem source_all_distinct_insort_key:
  !le function value xs.
    (ALL_DISTINCT (source_insort_key le function value xs) <=>
     value NOTIN LIST_TO_SET xs /\ ALL_DISTINCT xs)
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >- simp[source_insort_key_def]
  >> rw[source_insort_key_def]
  >> simp[source_set_insort_key]
  >> metis_tac[]
QED

Theorem source_all_distinct_sort_key:
  !le function xs.
    (ALL_DISTINCT (source_sort_key le function xs) <=>
     ALL_DISTINCT xs)
Proof
  rpt gen_tac
  >> Induct_on `xs`
  >> simp[source_sort_key_def,
          source_all_distinct_insort_key,
          source_set_sort_key]
QED

Theorem source_insort_key_not_nil:
  !le function value xs.
    source_insort_key le function value xs <> []
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >- simp[source_insort_key_def]
  >> (simp[source_insort_key_def]
      THEN IF_CASES_TAC
      THEN simp[])
QED

Theorem source_sort_key_eq_nil:
  !le function xs.
    (source_sort_key le function xs = [] <=> xs = [])
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >> simp[source_sort_key_def, source_insort_key_not_nil]
QED

(* src/HOL/List.thy:6614 and 6782 @ f7e02b7e.  Isabelle folds the
   key's insertion over the set with [Finite_Set.fold], which is the
   start value [[]] at an infinite set.  At a finite one the locale's
   commuting insertions make the order of the fold irrelevant, so it is
   the sort of any listing of the set. *)
Definition source_sorted_key_list_of_set_def:
  source_sorted_key_list_of_set le function domain =
    if FINITE domain then source_sort_key le function (SET_TO_LIST domain)
    else []
End

Definition source_sorted_list_of_set_def:
  source_sorted_list_of_set le domain =
    if FINITE domain then source_sort le (SET_TO_LIST domain) else []
End

Theorem source_set_sorted_key_list_of_set:
  !le function domain.
    FINITE domain ==>
    LIST_TO_SET
      (source_sorted_key_list_of_set le function domain) = domain
Proof
  simp[source_sorted_key_list_of_set_def,
       source_set_sort_key, listTheory.SET_TO_LIST_INV]
QED

Theorem source_length_sorted_key_list_of_set:
  !le function domain.
    FINITE domain ==>
    LENGTH (source_sorted_key_list_of_set le function domain) =
    CARD domain
Proof
  simp[source_sorted_key_list_of_set_def,
       source_length_sort_key, listTheory.SET_TO_LIST_CARD]
QED

Theorem source_all_distinct_sorted_key_list_of_set:
  !le function domain.
    ALL_DISTINCT
      (source_sorted_key_list_of_set le function domain)
Proof
  rw[source_sorted_key_list_of_set_def,
     source_all_distinct_sort_key,
     listTheory.ALL_DISTINCT_SET_TO_LIST]
QED

Theorem source_sorted_sorted_key_list_of_set:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function domain.
      source_sorted le
        (MAP function
          (source_sorted_key_list_of_set le function domain))
Proof
  rpt strip_tac
  >> rw[source_sorted_key_list_of_set_def]
  >- metis_tac[source_sorted_sort_key, source_sorted_def]
  >> simp[source_sorted_def, source_sorted_wrt_def]
QED

Theorem source_set_sorted_list_of_set:
  !le domain.
    FINITE domain ==>
    LIST_TO_SET (source_sorted_list_of_set le domain) = domain
Proof
  simp[source_sorted_list_of_set_def, source_sort_def,
       source_set_sort_key, listTheory.SET_TO_LIST_INV]
QED

Theorem source_length_sorted_list_of_set:
  !le domain.
    FINITE domain ==>
    LENGTH (source_sorted_list_of_set le domain) = CARD domain
Proof
  simp[source_sorted_list_of_set_def, source_sort_def,
       source_length_sort_key, listTheory.SET_TO_LIST_CARD]
QED

(* src/HOL/List.thy:6693 @ f7e02b7e [distinct_sorted_key_list_of_set]
   at the [sorted_list_of_set] interpretation (:6788), simp there. *)
Theorem source_all_distinct_sorted_list_of_set:
  !le domain.
    ALL_DISTINCT (source_sorted_list_of_set le domain)
Proof
  rw[source_sorted_list_of_set_def, source_sort_def,
     source_all_distinct_sort_key,
     listTheory.ALL_DISTINCT_SET_TO_LIST]
QED

Theorem source_sorted_sorted_list_of_set:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !domain. source_sorted le (source_sorted_list_of_set le domain)
Proof
  rpt strip_tac
  >> rw[source_sorted_list_of_set_def]
  >- metis_tac[source_sorted_sort, source_sorted_def]
  >> simp[source_sorted_def, source_sorted_wrt_def]
QED

Theorem source_sorted_list_of_set_unique:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !domain target.
      FINITE domain ==>
      source_sorted le target ==>
      ALL_DISTINCT target ==>
      LIST_TO_SET target = domain ==>
      source_sorted_list_of_set le domain = target
Proof
  metis_tac[source_sorted_bridge,
            source_weak_linear_transitive,
            source_weak_linear_antisymmetric,
            source_sorted_sorted_list_of_set,
            source_all_distinct_sorted_list_of_set,
            source_set_sorted_list_of_set,
            sortingTheory.SORTED_ALL_DISTINCT_LIST_TO_SET_EQ]
QED

Definition source_minimum_def:
  source_minimum le domain =
    HD (source_sorted_list_of_set le domain)
End

(* src/HOL/Lattices_Big.thy [Min_in]: a nonempty finite set contains
   its least element.  Isabelle states it for any linorder, where the
   order is the type's; HOL4's least element of a set is the head of
   its sorted listing, which is a member whatever the order. *)
Theorem source_Min_in:
  !le (items : 'a set).
    FINITE items ==> items <> EMPTY ==>
    source_minimum le items IN items
Proof
  rpt strip_tac
  >> `LIST_TO_SET (source_sorted_list_of_set le items) = items`
       by simp[source_set_sorted_list_of_set]
  >> simp[source_minimum_def]
  >> Cases_on `source_sorted_list_of_set le items`
  >> gvs[]
QED

(* The rest of what Isabelle declares simp about [Min] in
   src/HOL/Lattices_Big.thy @ f7e02b7e: the locale's [singleton] (:41),
   which the [Min] interpretation at :460 instantiates, [Min_const]
   (:571), [Min_le] (:574), [Min_ge_iff] (:629) and [Min_gr_iff]
   (:637).  The first two hold whatever the order, as [Min_in] does;
   the others are stated on the linorder premise, with Isabelle's [<]
   as STRORD of it. *)
Theorem source_Min_singleton:
  !le (item : 'a). source_minimum le {item} = item
Proof
  rpt gen_tac
  >> `LIST_TO_SET (source_sorted_list_of_set le {item}) = {item}`
       by simp[source_set_sorted_list_of_set]
  >> `LENGTH (source_sorted_list_of_set le {item}) = 1`
       by simp[source_length_sorted_list_of_set]
  >> simp[source_minimum_def]
  >> Cases_on `source_sorted_list_of_set le {item}`
  >> gvs[listTheory.LENGTH_NIL]
  >> fs[pred_setTheory.EXTENSION]
QED

Theorem source_Min_const:
  !le (items : 'b set) (value : 'a).
    FINITE items ==> items <> EMPTY ==>
    source_minimum le (IMAGE (\item. value) items) = value
Proof
  simp[pred_setTheory.IMAGE_CONST, source_Min_singleton]
QED

Theorem source_Min_le:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !items item.
      FINITE items ==> item IN items ==>
      le (source_minimum le items) item
Proof
  rpt strip_tac
  >> `source_sorted le (source_sorted_list_of_set le items)`
       by simp[source_sorted_sorted_list_of_set]
  >> `LIST_TO_SET (source_sorted_list_of_set le items) = items`
       by simp[source_set_sorted_list_of_set]
  >> simp[source_minimum_def]
  >> Cases_on `source_sorted_list_of_set le items`
  >> gvs[source_sorted_def, source_sorted_wrt_def]
  >> metis_tac[source_weak_linear_refl]
QED

Theorem source_Min_ge_iff:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !items bound.
      FINITE items ==> items <> EMPTY ==>
      (le bound (source_minimum le items) <=>
       !item. item IN items ==> le bound item)
Proof
  rpt strip_tac
  >> eq_tac
  >- metis_tac[source_Min_le, source_weak_linear_transitive,
               relationTheory.transitive_def]
  >> metis_tac[source_Min_in]
QED

Theorem source_Min_gr_iff:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !items bound.
      FINITE items ==> items <> EMPTY ==>
      (relation$STRORD le bound (source_minimum le items) <=>
       !item. item IN items ==> relation$STRORD le bound item)
Proof
  rpt strip_tac
  >> eq_tac
  >- (rw[relationTheory.STRORD]
      >- metis_tac[source_Min_le, source_weak_linear_transitive,
                   relationTheory.transitive_def]
      >> metis_tac[source_Min_le, source_weak_linear_antisymmetric,
                   relationTheory.antisymmetric_def])
  >> metis_tac[source_Min_in]
QED

(* src/HOL/List.thy:6770 [sorted_key_list_of_set_unique] at the
   [sorted_list_of_set] interpretation (:6817), whose key is the
   identity and whose carrier is the whole type, so its inclusion
   premise is trivial. *)
Theorem source_sorted_list_of_set_unique_iff:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !items target.
      FINITE items ==>
      (source_strict_sorted le (MAP (\x. x) target) /\
       LIST_TO_SET target = items /\
       LENGTH target = CARD items <=>
       source_sorted_list_of_set le items = target)
Proof
  rpt strip_tac
  >> `MAP (\x. x) target = target` by simp[listTheory.MAP_ID]
  >> simp[source_strict_sorted_iff]
  >> eq_tac
  >- (strip_tac
      >> irule source_sorted_list_of_set_unique
      >> simp[])
  >> strip_tac
  >> gvs[source_sorted_sorted_list_of_set,
         source_all_distinct_sorted_list_of_set,
         source_set_sorted_list_of_set]
  >> metis_tac[listTheory.ALL_DISTINCT_CARD_LIST_TO_SET,
               source_all_distinct_sorted_list_of_set,
               source_set_sorted_list_of_set]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:3581-3700.  Isabelle's internal numeral type
   denotes positive numerals; SUC is its total HOL4 representation.
   The inclusive integer interval is kept benchmark-local. *)
Definition source_numeral_def:
  source_numeral n = SUC n
End

Definition source_upto_def:
  source_upto (i : int) j =
    if j < i then [] else i :: source_upto (i + 1) j
Termination
  WF_REL_TAC `measure (\(i,j). Num (j - i + 1))`
  >> simp[]
  >> intLib.ARITH_TAC
End

Theorem source_upto_empty:
  !i j. j < i ==> source_upto i j = []
Proof
  rpt strip_tac
  >> rw[Once source_upto_def]
  >> intLib.ARITH_TAC
QED

Theorem source_upto_single:
  !i. source_upto i i = [i]
Proof
  rw[Once source_upto_def]
  >> simp[source_upto_empty]
QED

Theorem source_upto_nil:
  !i j. source_upto i j = [] <=> j < i
Proof
  rw[Once source_upto_def]
QED

(* List.thy:3644 @ f7e02b7e [upto_Nil2], declared simp, as are
   [upto_empty], [upto_single] and [upto_Nil] above. *)
Theorem source_upto_nil2:
  !i j. [] = source_upto i j <=> j < i
Proof
  metis_tac[source_upto_nil]
QED

(* List.thy:3622 @ f7e02b7e [upto.simps], in Isabelle's orientation. *)
Theorem source_upto_simps:
  !i j. source_upto i j = if i <= j then i :: source_upto (i + 1) j else []
Proof
  rw[Once source_upto_def]
  >> intLib.ARITH_TAC
QED

(* List.thy:3629 @ f7e02b7e [upto_rec_numeral], declared simp: the
   equation at the four numeral sign patterns. *)
Theorem source_upto_rec_numeral:
  (!m n.
     source_upto (&NUMERAL m) (&NUMERAL n) =
     if &NUMERAL m <= (&NUMERAL n : int) then
       &NUMERAL m :: source_upto (&NUMERAL m + 1) (&NUMERAL n)
     else []) /\
  (!m n.
     source_upto (&NUMERAL m) (-&NUMERAL n) =
     if &NUMERAL m <= (-&NUMERAL n : int) then
       &NUMERAL m :: source_upto (&NUMERAL m + 1) (-&NUMERAL n)
     else []) /\
  (!m n.
     source_upto (-&NUMERAL m) (&NUMERAL n) =
     if -&NUMERAL m <= (&NUMERAL n : int) then
       -&NUMERAL m :: source_upto (-&NUMERAL m + 1) (&NUMERAL n)
     else []) /\
  (!m n.
     source_upto (-&NUMERAL m) (-&NUMERAL n) =
     if -&NUMERAL m <= (-&NUMERAL n : int) then
       -&NUMERAL m :: source_upto (-&NUMERAL m + 1) (-&NUMERAL n)
     else [])
Proof
  rpt conj_tac
  >> rpt gen_tac
  >> MATCH_ACCEPT_TAC source_upto_simps
QED

Theorem source_upto_rec1:
  !i j. i <= j ==>
    source_upto i j = i :: source_upto (i + 1) j
Proof
  rpt strip_tac
  >> rw[Once source_upto_def]
  >> intLib.ARITH_TAC
QED

Theorem source_upto_rec2:
  !i j. i <= j ==>
    source_upto i j = source_upto i (j - 1) ++ [j]
Proof
  ho_match_mp_tac source_upto_ind
  >> rw[Once source_upto_def]
  >- (`i = j` by intLib.ARITH_TAC
      >> `source_upto i (j - 1) = []` by
           (irule source_upto_empty >> intLib.ARITH_TAC)
      >> fs[source_upto_single])
  >> `i + 1 <= j` by intLib.ARITH_TAC
  >> `~(j < i)` by intLib.ARITH_TAC
  >> `source_upto i (j - 1) =
      i :: source_upto (i + 1) (j - 1)` by
       (irule source_upto_rec1 >> intLib.ARITH_TAC)
  >> rw[Once source_upto_rec1]
  >> fs[]
  >> rw[Once source_upto_rec1]
  >> fs[]
QED

Theorem source_num_step:
  !i j : int. i < j ==>
    Num (j - i) = SUC (Num (j - (i + 1)))
Proof
  rpt strip_tac
  >> `0 <= j - i` by intLib.ARITH_TAC
  >> `0 <= j - (i + 1)` by intLib.ARITH_TAC
  >> `&(Num (j - i)) = j - i` by
       simp[integerTheory.INT_OF_NUM]
  >> `&(Num (j - (i + 1))) = j - (i + 1)` by
       simp[integerTheory.INT_OF_NUM]
  >> intLib.ARITH_TAC
QED

Theorem source_upto_closed:
  !i j.
    source_upto i j =
    if j < i then []
    else GENLIST (\n. i + &n) (SUC (Num (j - i)))
Proof
  ho_match_mp_tac source_upto_ind
  >> rw[Once source_upto_def]
  >> TRY (qpat_x_assum `j < i` mp_tac
          >> simp[source_upto_empty])
  >> TRY (`i = j` by intLib.ARITH_TAC
          >> fs[source_upto_single, listTheory.GENLIST_CONS])
  >> `i < j` by intLib.ARITH_TAC
  >> `Num (j - i) = SUC (Num (j - (i + 1)))` by
       metis_tac[source_num_step]
  >> `i + 1 <= j` by intLib.ARITH_TAC
  >> fs[listTheory.GENLIST_CONS, combinTheory.o_DEF]
  >> `source_upto (i + 1) j =
      (i + 1) :: source_upto (i + 1 + 1) j` by
       metis_tac[source_upto_rec1]
  >> `source_upto i j = i :: source_upto (i + 1) j` by
       (irule source_upto_rec1 >> intLib.ARITH_TAC)
  >> fs[]
  >> rw[listTheory.GENLIST_FUN_EQ]
  >> intLib.ARITH_TAC
QED

Theorem source_upto_split1:
  !i j. !k. i <= j ==> j <= k ==>
    source_upto i k =
    source_upto i (j - 1) ++ source_upto j k
Proof
  ho_match_mp_tac source_upto_ind
  >> rw[]
  >> Cases_on `i = j`
  >- (`source_upto i (j - 1) = []` by
        (irule source_upto_empty >> intLib.ARITH_TAC)
      >> fs[])
  >> `i + 1 <= j` by intLib.ARITH_TAC
  >> `~(j < i)` by intLib.ARITH_TAC
  >> `source_upto i k = i :: source_upto (i + 1) k` by
       (irule source_upto_rec1 >> intLib.ARITH_TAC)
  >> `source_upto i (j - 1) =
      i :: source_upto (i + 1) (j - 1)` by
       (irule source_upto_rec1 >> intLib.ARITH_TAC)
  >> `source_upto (i + 1) k =
      source_upto (i + 1) (j - 1) ++ source_upto j k` by
       metis_tac[]
  >> metis_tac[listTheory.APPEND]
QED

(* src/HOL/List.thy:1036 @ f7e02b7e.  [append_eq_appendI] is the
   introduction a proof uses to build an equation between two appends
   out of a cut of one side: the source's [append_listrel1I] names it,
   as the rule that lets the search choose where the shared part ends.
   HOL4 states the associativity it rests on and nothing of this
   shape. *)
Theorem source_append_eq_appendI:
  !xs middle zs ys us.
    xs ++ middle = zs ==> ys = middle ++ us ==> xs ++ ys = zs ++ us
Proof
  metis_tac[listTheory.APPEND_ASSOC]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:4241-4252 and 4314-4451. *)
Definition source_successively_def:
  source_successively relation xs =
    !left right. adjacent xs left right ==> relation left right
End

Definition source_distinct_adj_def:
  source_distinct_adj xs =
    source_successively (\left right. left <> right) xs
End

Definition source_inj_on_def:
  source_inj_on function set =
    !left right.
      left IN set ==> right IN set ==>
      function left = function right ==> left = right
End

(* src/HOL/Option.thy:46 @ f7e02b7e: [inj_Some], declared [simp]. *)
Theorem source_inj_Some:
  !domain. source_inj_on SOME domain
Proof
  simp[source_inj_on_def]
QED

(* src/HOL/Fun.thy:196 and :199 @ f7e02b7e: [inj_on_id] and
   [inj_on_id2], both [simp].  Isabelle's [id] is HOL4's [I]. *)
Theorem source_inj_on_id:
  !domain. source_inj_on I domain
Proof
  simp[source_inj_on_def]
QED

Theorem source_inj_on_id2:
  !domain. source_inj_on (\x. x) domain
Proof
  simp[source_inj_on_def]
QED

(* src/HOL/Fun.thy:248 @ f7e02b7e: [inj_singleton], declared [simp]. *)
Theorem source_inj_singleton:
  !domain. source_inj_on (\x. {x}) domain
Proof
  simp[source_inj_on_def]
QED

(* src/HOL/Fun.thy:251 and :257 @ f7e02b7e: [inj_on_empty] and
   [inj_on_insert], both [iff].  [f ` (A - {a})] is the image of the
   difference, as the translation writes it. *)
Theorem source_inj_on_empty:
  !function. source_inj_on function {}
Proof
  simp[source_inj_on_def]
QED

Theorem source_inj_on_insert:
  !function item set.
    source_inj_on function (item INSERT set) <=>
    source_inj_on function set /\
    function item NOTIN IMAGE function (set DIFF {item})
Proof
  rw[source_inj_on_def]
  >> metis_tac[]
QED

(* src/HOL/Fun.thy:190 @ f7e02b7e: [inj_eq], whose [inj f] abbreviates
   [inj_on f UNIV]. *)
Theorem source_inj_eq:
  !function x y.
    source_inj_on function UNIV ==>
    (function x = function y <=> x = y)
Proof
  rw[source_inj_on_def]
  >> metis_tac[]
QED

(* src/HOL/Fun.thy:143 @ f7e02b7e: [bij_betw_def].  Fun.thy:160
   abbreviates [bij f] as [bij_betw f UNIV UNIV] and Fun.thy:154-155
   [surj f] as [range f = UNIV], so those read
   [source_bij_betw f UNIV UNIV] and [IMAGE f UNIV = UNIV]. *)
Definition source_bij_betw_def:
  source_bij_betw function domain target <=>
    source_inj_on function domain /\ IMAGE function domain = target
End

(* src/HOL/Fun.thy:382 @ f7e02b7e: [bij_def]. *)
Theorem source_bij_def:
  !function.
    source_bij_betw function UNIV UNIV <=>
    source_inj_on function UNIV /\ IMAGE function UNIV = UNIV
Proof
  rw[source_bij_betw_def]
QED

(* src/HOL/Finite_Set.thy:310 @ f7e02b7e: [finite_imageD]. *)
Theorem source_finite_imageD:
  !function domain.
    FINITE (IMAGE function domain) ==>
    source_inj_on function domain ==>
    FINITE domain
Proof
  rw[source_inj_on_def]
  >> metis_tac[pred_setTheory.FINITE_IMAGE_INJ']
QED

(* src/HOL/List.thy:3826 @ f7e02b7e [distinct_map]:
   [distinct (map f xs) = (distinct xs & inj_on f (set xs))]. *)
Theorem source_distinct_map:
  !function xs.
    ALL_DISTINCT (MAP function xs) <=>
    ALL_DISTINCT xs /\ source_inj_on function (LIST_TO_SET xs)
Proof
  gen_tac
  >> Induct
  >> rw[source_inj_on_def, listTheory.MEM_MAP]
  >> metis_tac[]
QED

Theorem source_all_distinct_map_sorted_key_list_of_set:
  !le function source domain.
    source_inj_on function source ==>
    domain SUBSET source ==>
    FINITE domain ==>
    ALL_DISTINCT
      (MAP function
        (source_sorted_key_list_of_set le function domain))
Proof
  rpt strip_tac
  >> irule listTheory.ALL_DISTINCT_MAP_INJ
  >> conj_tac
  >- (rpt strip_tac
      >> fs[source_inj_on_def]
      >> first_x_assum irule
      >> fs[pred_setTheory.SUBSET_DEF]
      >> metis_tac[source_set_sorted_key_list_of_set])
  >> simp[source_all_distinct_sorted_key_list_of_set]
QED

Theorem source_map_sorted_distinct_set_unique:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !function xs ys.
      source_inj_on function
        (LIST_TO_SET xs UNION LIST_TO_SET ys) ==>
      source_sorted le (MAP function xs) ==>
      ALL_DISTINCT (MAP function xs) ==>
      source_sorted le (MAP function ys) ==>
      ALL_DISTINCT (MAP function ys) ==>
      LIST_TO_SET xs = LIST_TO_SET ys ==>
      xs = ys
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> irule listTheory.INJ_MAP_EQ
  >> qexists_tac `function`
  >> conj_tac
  >- (irule sortingTheory.SORTED_ALL_DISTINCT_LIST_TO_SET_EQ
      >> simp[listTheory.LIST_TO_SET_MAP]
      >> qexists_tac `le`
      >> fs[source_sorted_bridge,
            source_weak_linear_transitive,
            source_weak_linear_antisymmetric])
  >> fs[pred_setTheory.INJ_DEF, source_inj_on_def]
QED

Theorem source_inj_on_union_subset:
  !function source left right.
    source_inj_on function source ==>
    left SUBSET source ==>
    right SUBSET source ==>
    source_inj_on function (left UNION right)
Proof
  simp[source_inj_on_def, pred_setTheory.SUBSET_DEF]
  >> metis_tac[]
QED

Theorem source_sorted_key_list_of_set_eq:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function domain target.
      source_inj_on function source ==>
      domain SUBSET source ==>
      FINITE domain ==>
      source_sorted le (MAP function target) ==>
      ALL_DISTINCT (MAP function target) ==>
      LIST_TO_SET target = domain ==>
      source_sorted_key_list_of_set le function domain = target
Proof
  rpt strip_tac
  >> irule source_map_sorted_distinct_set_unique
  >> conj_tac
  >- metis_tac[source_set_sorted_key_list_of_set]
  >> qexists_tac `function`
  >> qexists_tac `le`
  >> metis_tac[source_inj_on_union_subset,
                source_all_distinct_map_sorted_key_list_of_set,
                source_sorted_sorted_key_list_of_set,
                source_set_sorted_key_list_of_set]
QED

(* src/HOL/List.thy:6636 @ f7e02b7e [idem_if_sorted_distinct], in
   the folding_insort_key locale, whose assumption [inj_on f S] is the
   leading premise. *)
Theorem source_idem_if_sorted_distinct:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function xs.
      source_inj_on function source ==>
      LIST_TO_SET xs SUBSET source ==>
      source_sorted le (MAP function xs) ==>
      ALL_DISTINCT xs ==>
      source_sorted_key_list_of_set le function (LIST_TO_SET xs) = xs
Proof
  rpt strip_tac
  >> irule source_sorted_key_list_of_set_eq
  >> rpt conj_tac
  >> simp[]
  >> TRY (qexists_tac `source` >> simp[])
  >> irule listTheory.ALL_DISTINCT_MAP_INJ
  >> fs[source_inj_on_def, pred_setTheory.SUBSET_DEF]
QED

(* src/HOL/Finite_Set.thy:1621 @ f7e02b7e [folding_on.remove], at its
   [fold_insort_key] interpretation (List.thy:6629): the fold is the
   key's insertion and the start value [[]]. *)
Theorem source_fold_insort_key_remove:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function items x.
      source_inj_on function source ==>
      items SUBSET source ==>
      FINITE items ==>
      x IN items ==>
      source_sorted_key_list_of_set le function items =
      source_insort_key le function x
        (source_sorted_key_list_of_set le function (items DIFF {x}))
Proof
  rpt strip_tac
  >> `items DIFF {x} SUBSET source /\ FINITE (items DIFF {x})` by
       fs[pred_setTheory.SUBSET_DEF]
  >> irule source_sorted_key_list_of_set_eq
  >> simp[source_set_insort_key, source_sorted_insort_key,
          source_sorted_sorted_key_list_of_set,
          source_set_sorted_key_list_of_set]
  >> rpt conj_tac
  >- (simp[source_map_insort_key, source_insort_def,
           source_all_distinct_insort_key]
      >> conj_tac
      >- (simp[listTheory.MEM_MAP, source_set_sorted_key_list_of_set]
          >> fs[source_inj_on_def, pred_setTheory.SUBSET_DEF]
          >> metis_tac[])
      >> metis_tac[source_all_distinct_map_sorted_key_list_of_set])
  >- (rw[pred_setTheory.EXTENSION] >> metis_tac[])
  >> metis_tac[]
QED

(* The folding_insort_key locale's simp declarations, List.thy:6618-6777
   @ f7e02b7e.  Each carries the locale's assumption [inj_on f S] as a
   premise, and its own [A <= S] where Isabelle states one; those that
   need the order carry the linorder premise.  HOL4's CARD says nothing
   of an infinite set, so [length_sorted_key_list_of_set] is stated at
   a finite one, as [source_card_image] is.

   Finite_Set.thy:1604 [empty], :1607 [infinite] and :1610 [insert],
   all [simp], as [fold_insort_key] interprets them at List.thy:6631. *)
Theorem source_fold_insort_key_empty:
  !le source function.
    source_inj_on function source ==>
    source_sorted_key_list_of_set le function {} = []
Proof
  simp[source_sorted_key_list_of_set_def, source_sort_key_def]
QED

Theorem source_fold_insort_key_infinite:
  !le source function items.
    source_inj_on function source ==>
    ~FINITE items ==>
    source_sorted_key_list_of_set le function items = []
Proof
  simp[source_sorted_key_list_of_set_def]
QED

Theorem source_fold_insort_key_insert:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function x items.
      source_inj_on function source ==>
      x INSERT items SUBSET source ==>
      FINITE items ==>
      x NOTIN items ==>
      source_sorted_key_list_of_set le function (x INSERT items) =
      source_insort_key le function x
        (source_sorted_key_list_of_set le function items)
Proof
  rpt strip_tac
  >> `(x INSERT items) DIFF {x} = items` by
       (rw[pred_setTheory.EXTENSION] >> metis_tac[])
  >> metis_tac[source_fold_insort_key_remove, pred_setTheory.FINITE_INSERT,
               pred_setTheory.IN_INSERT]
QED

(* List.thy:6663 @ f7e02b7e [sorted_key_list_of_set_insert_remove]. *)
Theorem source_sorted_key_list_of_set_insert_remove:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function x items.
      source_inj_on function source ==>
      x INSERT items SUBSET source ==>
      FINITE items ==>
      source_sorted_key_list_of_set le function (x INSERT items) =
      source_insort_key le function x
        (source_sorted_key_list_of_set le function (items DIFF {x}))
Proof
  rpt strip_tac
  >> `(x INSERT items) DIFF {x} = items DIFF {x}` by
       (rw[pred_setTheory.EXTENSION] >> metis_tac[])
  >> metis_tac[source_fold_insort_key_remove, pred_setTheory.FINITE_INSERT,
               pred_setTheory.IN_INSERT]
QED

(* List.thy:6669 @ f7e02b7e [sorted_key_list_of_set_eq_Nil_iff]. *)
Theorem source_sorted_key_list_of_set_eq_Nil_iff:
  !le source function items.
    source_inj_on function source ==>
    items SUBSET source ==>
    FINITE items ==>
    (source_sorted_key_list_of_set le function items = [] <=>
     items = {})
Proof
  simp[source_sorted_key_list_of_set_def, source_sort_key_eq_nil,
       listTheory.SET_TO_LIST_EMPTY_IFF]
QED

(* List.thy:6674 @ f7e02b7e [set_sorted_key_list_of_set]. *)
Theorem source_set_sorted_key_list_of_set_in_locale:
  !le source function items.
    source_inj_on function source ==>
    items SUBSET source ==>
    FINITE items ==>
    LIST_TO_SET (source_sorted_key_list_of_set le function items) = items
Proof
  simp[source_set_sorted_key_list_of_set]
QED

(* List.thy:6680 @ f7e02b7e [sorted_sorted_key_list_of_set]. *)
Theorem source_sorted_sorted_key_list_of_set_in_locale:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function items.
      source_inj_on function source ==>
      items SUBSET source ==>
      source_sorted le
        (MAP function (source_sorted_key_list_of_set le function items))
Proof
  simp[source_sorted_sorted_key_list_of_set]
QED

(* List.thy:6693 @ f7e02b7e [distinct_sorted_key_list_of_set]. *)
Theorem source_distinct_sorted_key_list_of_set:
  !le source function items.
    source_inj_on function source ==>
    items SUBSET source ==>
    ALL_DISTINCT
      (MAP function (source_sorted_key_list_of_set le function items))
Proof
  rpt strip_tac
  >> Cases_on `FINITE items`
  >- metis_tac[source_all_distinct_map_sorted_key_list_of_set]
  >> simp[source_sorted_key_list_of_set_def]
QED

(* List.thy:6703 @ f7e02b7e [length_sorted_key_list_of_set]. *)
Theorem source_length_sorted_key_list_of_set_in_locale:
  !le source function items.
    source_inj_on function source ==>
    items SUBSET source ==>
    FINITE items ==>
    LENGTH (source_sorted_key_list_of_set le function items) = CARD items
Proof
  simp[source_length_sorted_key_list_of_set]
QED

(* List.thy:6727 @ f7e02b7e [strict_sorted_key_list_of_set]. *)
Theorem source_strict_sorted_key_list_of_set:
  !le : 'b -> 'b -> bool.
    relation$WeakLinearOrder le ==>
    !source function items.
      source_inj_on function source ==>
      items SUBSET source ==>
      source_strict_sorted le
        (MAP function (source_sorted_key_list_of_set le function items))
Proof
  rpt strip_tac
  >> simp[source_strict_sorted_iff, source_sorted_sorted_key_list_of_set]
  >> metis_tac[source_distinct_sorted_key_list_of_set]
QED

(* The [sorted_list_of_set] interpretation of the locale, List.thy:6788
   @ f7e02b7e, at the identity key and the whole type, which declares
   the locale's simp facts there for every linorder.  Those true of
   any order are stated without the linorder premise, as the ones
   already above are ([source_set_sorted_list_of_set],
   [source_all_distinct_sorted_list_of_set],
   [source_length_sorted_list_of_set]); [source_sorted_sorted_list_of_set]
   carries it. *)
Theorem source_sorted_list_of_set_key:
  !le items.
    source_sorted_list_of_set le items =
    source_sorted_key_list_of_set le I items
Proof
  rw[source_sorted_list_of_set_def, source_sorted_key_list_of_set_def,
     source_sort_def]
QED

Theorem source_sorted_list_of_set_empty:
  !le. source_sorted_list_of_set le {} = []
Proof
  simp[source_sorted_list_of_set_def, source_sort_def, source_sort_key_def]
QED

Theorem source_sorted_list_of_set_infinite:
  !le items.
    ~FINITE items ==> source_sorted_list_of_set le items = []
Proof
  simp[source_sorted_list_of_set_def]
QED

Theorem source_sorted_list_of_set_insert:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !x items.
      FINITE items ==>
      x NOTIN items ==>
      source_sorted_list_of_set le (x INSERT items) =
      source_insort le x (source_sorted_list_of_set le items)
Proof
  rpt strip_tac
  >> simp[source_sorted_list_of_set_key, source_insort_def]
  >> irule source_fold_insort_key_insert
  >> simp[]
  >> qexists_tac `UNIV`
  >> simp[source_inj_on_def]
QED

Theorem source_sorted_list_of_set_insert_remove:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !x items.
      FINITE items ==>
      source_sorted_list_of_set le (x INSERT items) =
      source_insort le x (source_sorted_list_of_set le (items DIFF {x}))
Proof
  rpt strip_tac
  >> simp[source_sorted_list_of_set_key, source_insort_def]
  >> irule source_sorted_key_list_of_set_insert_remove
  >> simp[]
  >> qexists_tac `UNIV`
  >> simp[source_inj_on_def]
QED

Theorem source_sorted_list_of_set_eq_Nil_iff:
  !le items.
    FINITE items ==>
    (source_sorted_list_of_set le items = [] <=> items = {})
Proof
  rpt strip_tac
  >> simp[source_sorted_list_of_set_key]
  >> irule source_sorted_key_list_of_set_eq_Nil_iff
  >> simp[]
  >> qexists_tac `UNIV`
  >> simp[source_inj_on_def]
QED

Theorem source_strict_sorted_list_of_set:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !items. source_strict_sorted le (source_sorted_list_of_set le items)
Proof
  rpt strip_tac
  >> simp[source_strict_sorted_iff, source_sorted_sorted_list_of_set,
          source_all_distinct_sorted_list_of_set]
QED

Theorem source_successively_conv_nth:
  !relation xs.
    source_successively relation xs <=>
    !i. SUC i < LENGTH xs ==>
      relation (EL i xs) (EL (SUC i) xs)
Proof
  simp[source_successively_def, listTheory.adjacent_EL,
       arithmeticTheory.ADD1]
  >> metis_tac[]
QED

Theorem source_adjacent_append:
  !xs ys left right.
    adjacent (xs ++ ys) left right <=>
    adjacent xs left right \/ adjacent ys left right \/
    (xs <> [] /\ ys <> [] /\
     left = LAST xs /\ right = HD ys)
Proof
  Induct
  >- simp[]
  >> Cases_on `xs`
  >- (Cases_on `ys`
      >> simp[listTheory.adjacent_iff]
      >> metis_tac[])
  >> simp[listTheory.adjacent_iff]
  >> rpt gen_tac
  >> first_x_assum
       (qspecl_then [`ys`, `left`, `right`] mp_tac)
  >> simp[]
  >> metis_tac[]
QED

Theorem source_successively_append_iff:
  !relation xs ys.
    source_successively relation (xs ++ ys) <=>
    source_successively relation xs /\
    source_successively relation ys /\
    (xs = [] \/ ys = [] \/ relation (LAST xs) (HD ys))
Proof
  simp[source_successively_def, source_adjacent_append]
  >> metis_tac[]
QED

Theorem source_successively_map:
  !relation function xs.
    source_successively relation (MAP function xs) <=>
    !left right. adjacent xs left right ==>
      relation (function left) (function right)
Proof
  simp[source_successively_def, listTheory.adjacent_MAP]
  >> metis_tac[]
QED

Theorem source_distinct_adj_mapI:
  !function xs.
    source_distinct_adj xs ==>
    source_inj_on function (LIST_TO_SET xs) ==>
    source_distinct_adj (MAP function xs)
Proof
  simp[source_distinct_adj_def, source_successively_map,
       source_successively_def, source_inj_on_def]
  >> metis_tac[listTheory.adjacent_MEM]
QED

Theorem source_distinct_adj_mapD:
  !function xs.
    source_distinct_adj (MAP function xs) ==>
    source_distinct_adj xs
Proof
  simp[source_distinct_adj_def, source_successively_map,
       source_successively_def]
  >> metis_tac[]
QED

Theorem source_distinct_adj_conv_nth:
  !xs.
    source_distinct_adj xs <=>
    !i. SUC i < LENGTH xs ==> EL i xs <> EL (SUC i) xs
Proof
  simp[source_distinct_adj_def, source_successively_conv_nth]
QED

Theorem source_distinct_adj_append_iff:
  !xs ys.
    source_distinct_adj (xs ++ ys) <=>
    source_distinct_adj xs /\ source_distinct_adj ys /\
    (xs = [] \/ ys = [] \/ LAST xs <> HD ys)
Proof
  simp[source_distinct_adj_def, source_successively_append_iff]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:233-245 and 4654-4858. *)
Definition source_remove1_def:
  (source_remove1 value [] = []) /\
  (source_remove1 value (head::tail) =
     if value = head then tail
     else head::source_remove1 value tail)
End

Definition source_removeAll_def:
  (source_removeAll value [] = []) /\
  (source_removeAll value (head::tail) =
     if value = head then source_removeAll value tail
     else head::source_removeAll value tail)
End

Theorem source_removeAll_bridge:
  !value xs.
    source_removeAll value xs =
    rich_list$DELETE_ELEMENT value xs
Proof
  Induct_on `xs`
  >> simp[source_removeAll_def, rich_listTheory.DELETE_ELEMENT]
QED

Theorem source_remove1_mem:
  !removed xs value.
    MEM value (source_remove1 removed xs) ==>
    MEM value xs
Proof
  Induct_on `xs`
  >- simp[source_remove1_def]
  >> simp[source_remove1_def]
  >> rpt gen_tac
  >> Cases_on `removed = h`
  >> simp[]
  >> metis_tac[]
QED

Theorem source_sorted_map_remove1:
  !le : 'a -> 'a -> bool.
    relation$WeakLinearOrder le ==>
    !function value xs.
      source_sorted le (MAP function xs) ==>
      source_sorted le (MAP function (source_remove1 value xs))
Proof
  rpt strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> drule source_weak_linear_transitive
  >> strip_tac
  >> ntac 2 (pop_assum mp_tac)
  >> qid_spec_tac `xs`
  >> Induct
  >- simp[source_remove1_def]
  >> rpt strip_tac
  >> rw[source_remove1_def]
  >> fs[source_sorted_bridge, sortingTheory.SORTED_EQ, listTheory.MEM_MAP]
  >> metis_tac[source_remove1_mem]
QED

Theorem source_removeAll_filter:
  !value xs.
    source_removeAll value xs = FILTER ((<>) value) xs
Proof
  simp[source_removeAll_bridge,
       rich_listTheory.DELETE_ELEMENT_FILTER]
QED

Theorem source_remove1_commute:
  !left right xs.
    source_remove1 left (source_remove1 right xs) =
    source_remove1 right (source_remove1 left xs)
Proof
  Induct_on `xs`
  >> rw[source_remove1_def]
  >> metis_tac[]
QED

Theorem source_removeAll_commute:
  !left right xs.
    source_removeAll left (source_removeAll right xs) =
    source_removeAll right (source_removeAll left xs)
Proof
  Induct_on `xs`
  >> rw[source_removeAll_def]
  >> metis_tac[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:113-115.  [foldr] is a primrec there, so what its
   simpset carries is the recursion, not an equation collapsing the
   constant into another combinator: a goal stated at [foldr] over a
   variable list stays at [foldr], which is what lets a cited
   [foldr_fold] reach it.  [source_foldr_FOLDR] is the characterisation
   the results below are proved through. *)
Definition source_foldr_def:
  source_foldr operation [] initial = initial /\
  source_foldr operation (value :: values) initial =
    operation value (source_foldr operation values initial)
End

Theorem source_foldr_FOLDR:
  !operation xs initial.
    source_foldr operation xs initial = FOLDR operation initial xs
Proof
  gen_tac >> Induct >> simp[source_foldr_def]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:109-111.  [fold] is a primrec there, which is why
   [foldl_conv_fold] can be simp alongside it: the equation that
   rewrites a foldl into a fold meets a constant that unfolds down the
   list rather than back into a foldl.  Stating it by its own recursion
   keeps that, and [source_fold_FOLDL] is the characterisation the
   results below are proved through. *)
Definition source_fold_def:
  source_fold operation [] initial = initial /\
  source_fold operation (value :: values) initial =
    source_fold operation values (operation value initial)
End

Theorem source_fold_FOLDL:
  !operation xs initial.
    source_fold operation xs initial =
    FOLDL (\current element. operation element current) initial xs
Proof
  gen_tac >> Induct >> simp[source_fold_def]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:3400-3438. *)
Theorem source_foldr_conv_fold:
  !operation xs initial.
    FOLDR operation initial xs =
    source_fold operation (REVERSE xs) initial
Proof
  simp[source_fold_FOLDL,
       rich_listTheory.FOLDR_FOLDL_REVERSE]
QED

Theorem source_foldl_conv_fold:
  !operation xs initial.
    FOLDL operation initial xs =
    source_fold
      (\value current. operation current value) xs initial
Proof
  rpt gen_tac
  >> rw[source_fold_FOLDL]
  >> `(\current value. operation current value) = operation` by
       simp[FUN_EQ_THM]
  >> simp[]
QED

Theorem source_fold_append:
  !operation xs ys initial.
    source_fold operation (xs ++ ys) initial =
    source_fold operation ys (source_fold operation xs initial)
Proof
  simp[source_fold_FOLDL, rich_listTheory.FOLDL_APPEND]
QED

(* src/HOL/List.thy:3283-3287, fold_Cons_rev. *)
Theorem source_fold_Cons_rev:
  !xs initial.
    source_fold CONS xs initial = REVERSE xs ++ initial
Proof
  `(\element current. element::current) = CONS` by
    simp[FUN_EQ_THM]
  >> simp[source_fold_FOLDL,
          rich_listTheory.FOLDL_FOLDR_REVERSE,
          rich_listTheory.APPEND_FOLDR]
QED

(* List.thy:3274 [fold_filter], an equation between functions as
   Isabelle states it; its [id] is [I]. *)
Theorem source_fold_filter:
  !operation predicate xs.
    source_fold operation (FILTER predicate xs) =
    source_fold (\value. if predicate value then operation value else I) xs
Proof
  rw[FUN_EQ_THM, source_fold_FOLDL, rich_listTheory.FOLDL_FILTER]
  >> irule listTheory.FOLDL_CONG
  >> rw[]
QED

(* src/HOL/List.thy:3243 @ f7e02b7e: [fold_cong], declared
   [fundef_cong]. *)
Theorem source_fold_cong:
  !initial initial' xs ys function function'.
    initial = initial' ==> xs = ys ==>
    (!x. MEM x xs ==> function x = function' x) ==>
    source_fold function xs initial = source_fold function' ys initial'
Proof
  rw[source_fold_FOLDL]
  >> irule listTheory.FOLDL_CONG
  >> simp[]
QED

(* src/HOL/List.thy:3289 @ f7e02b7e: [fold_append_concat_rev], stated
   between functions as the source states it. *)
Theorem source_fold_append_concat_rev:
  !xss. source_fold APPEND xss = APPEND (FLAT (REVERSE xss))
Proof
  simp[FUN_EQ_THM]
  >> Induct
  >> simp[source_fold_def, listTheory.FLAT_APPEND]
QED

Definition source_INF_def:
  source_INF aggregate function domain =
    aggregate (IMAGE function domain)
End

Definition source_SUP_def:
  source_SUP aggregate function domain =
    aggregate (IMAGE function domain)
End

(* List.thy:3271 [fold_map], an equation between functions as Isabelle
   states it. *)
Theorem source_fold_map:
  !operation function xs.
    source_fold operation (MAP function xs) =
    source_fold (operation o function) xs
Proof
  rw[FUN_EQ_THM, source_fold_FOLDL, rich_listTheory.FOLDL_MAP,
     combinTheory.o_DEF]
QED

Theorem source_fold_commute:
  !operation xs value.
    (!element current.
       MEM element xs ==>
       operation element (operation value current) =
       operation value (operation element current)) ==>
    !current.
      source_fold operation xs (operation value current) =
      operation value (source_fold operation xs current)
Proof
  gen_tac
  >> Induct
  >> rpt strip_tac
  >> fs[source_fold_FOLDL]
  >> `operation h (operation value current) =
      operation value (operation h current)`
       by (first_assum irule >> simp[])
  >> pop_assum SUBST1_TAC
  >> first_x_assum irule
  >> rpt strip_tac
  >> first_x_assum irule
  >> simp[]
QED

Theorem source_foldr_fold:
  !operation xs.
    (!left right.
       MEM left xs ==> MEM right xs ==>
       operation right o operation left =
       operation left o operation right) ==>
    source_foldr operation xs = source_fold operation xs
Proof
  gen_tac
  >> Induct
  >- simp[source_foldr_def, source_fold_FOLDL, FUN_EQ_THM]
  >> rpt strip_tac
  >> `!element current.
        MEM element xs ==>
        operation element (operation h current) =
        operation h (operation element current)`
       by (rpt strip_tac
           >> qpat_assum `!left right. MEM left (h::xs) ==> _`
                (qspecl_then [`h`, `element`] mp_tac)
           >> simp[FUN_EQ_THM]
           >> disch_then (qspec_then `current` ACCEPT_TAC))
  >> `!left right.
        MEM left xs ==> MEM right xs ==>
        operation right o operation left =
        operation left o operation right`
       by (rpt strip_tac
           >> qpat_assum `!left right. MEM left (h::xs) ==> _` irule
           >> simp[])
  >> fs[]
  >> rw[FUN_EQ_THM]
  >> `source_foldr operation (h::xs) x =
      operation h (source_foldr operation xs x)`
       by simp[source_foldr_def]
  >> `source_fold operation (h::xs) x =
      source_fold operation xs (operation h x)`
       by simp[source_fold_FOLDL]
  >> ASM_REWRITE_TAC []
  >> irule EQ_SYM
  >> irule source_fold_commute
  >> first_assum ACCEPT_TAC
QED

Definition source_minus_list_mset_def:
  source_minus_list_mset xs ys =
    source_foldr source_remove1 ys xs
End

Definition source_minus_list_set_def:
  source_minus_list_set xs ys =
    source_foldr source_removeAll ys xs
End

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:226-231.  The source decomposes the list with
   dropWhile and takeWhile, and the results about extract are proved by
   rewriting with those two; a paraphrase in terms of any other
   decomposition, such as SPLITP, states the same function but leaves
   the source's own proofs without their rewrites. *)
Definition source_extract_def:
  source_extract predicate xs =
    case dropWhile ($~ o predicate) xs of
      [] => NONE
    | head::tail =>
        SOME (takeWhile ($~ o predicate) xs, head, tail)
End

(* Isabelle/HOL src/HOL/List.thy:194 @ f7e02b7e: [primrec upt], the
   half-open interval [[i..<j]], with its two equations [upt_0] and
   [upt_Suc]. *)
Definition source_upt_def:
  (source_upt (start : num) 0 = []) /\
  (source_upt start (SUC finish) =
     if start <= finish then source_upt start finish ++ [finish] else [])
End

(* The interval as HOL4's list library writes it, which is what the
   proofs below reason about. *)
Theorem source_upt_genlist:
  !start finish.
    source_upt start finish = GENLIST ($+ start) (finish - start)
Proof
  gen_tac
  >> Induct
  >- simp[source_upt_def]
  >> rw[source_upt_def]
  >- (`SUC finish - start = SUC (finish - start)` by decide_tac
      >> simp[listTheory.GENLIST, listTheory.SNOC_APPEND])
  >> `SUC finish - start = 0` by decide_tac
  >> simp[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:247-248 and 5125-5182. *)
Definition source_indexed_from_def:
  (source_indexed_from (start : num) [] = []) /\
  (source_indexed_from (start : num) (head::tail) =
     (start, head)::source_indexed_from (start + 1) tail)
End

Theorem source_indexed_from_bridge:
  !start xs.
    source_indexed_from start xs =
    ZIP (GENLIST (\offset. start + offset) (LENGTH xs), xs)
Proof
  Induct_on `xs`
  >> simp[source_indexed_from_def, listTheory.GENLIST_CONS,
          combinTheory.o_DEF]
  >> gen_tac
  >> AP_TERM_TAC
  >> simp[]
  >> rw[listTheory.GENLIST_FUN_EQ]
  >> decide_tac
QED

(* src/HOL/List.thy:283 @ f7e02b7e: [indexed_from_eq_zip], the
   definition of [indexed_from]. *)
Theorem source_indexed_from_eq_zip:
  !start xs.
    source_indexed_from start xs =
    ZIP (source_upt start (start + LENGTH xs), xs)
Proof
  rpt gen_tac
  >> `start + LENGTH xs - start = LENGTH xs` by decide_tac
  >> `(\offset. start + offset) = $+ start` by simp[FUN_EQ_THM]
  >> asm_simp_tac bool_ss [source_upt_genlist, source_indexed_from_bridge]
QED

(* src/HOL/List.thy:176 [zip_Cons], the second equation of [primrec
   zip] and simp until :2743 [declare zip_Cons [simp del]].  HOL4's
   ZIP is the same truncating zip, and its simpset has the first
   equation and the cons-cons case, but not this one, which recurses
   on the second list and leaves the first to a case split. *)
Theorem source_zip_Cons:
  !xs (y : 'b) ys.
    ZIP (xs : 'a list, y :: ys) =
    list_CASE xs [] (\z zs. (z, y) :: ZIP (zs, ys))
Proof
  Cases >> simp[listTheory.ZIP_def]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy, [zip_append1] and [zip_append2].  Isabelle's [zip]
   truncates against the shorter list and so does HOL4's -- ZIP is
   specified by [ZIP ([], l) = []], [ZIP (l, []) = []] and the cons
   clause -- so the two lemmas translate as stated.  The equal-length
   [zip_append] they are cited to prove is the goal of
   [list_L2786_zip_append]; stating either of these as that one would
   hand the goal back to itself as a fact. *)
Theorem source_zip_append1:
  !xs ys zs.
    ZIP (xs ++ ys, zs) =
    ZIP (xs, TAKE (LENGTH xs) zs) ++ ZIP (ys, DROP (LENGTH xs) zs)
Proof
  Induct
  >> rpt gen_tac
  >> Cases_on `zs`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_zip_append2:
  !ys xs zs.
    ZIP (xs, ys ++ zs) =
    ZIP (TAKE (LENGTH ys) xs, ys) ++ ZIP (DROP (LENGTH ys) xs, zs)
Proof
  Induct
  >> rpt gen_tac
  >> Cases_on `xs`
  >> simp[listTheory.ZIP_def]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy:2794-2804.  The following zip-map lemmas use this
   independently proved, more general result through a `using` fact. *)
(* Isabelle writes the image as the paired abstraction
   [%(x, y). (f x, g y)], which the translation spells UNCURRY, as
   [source_zip_map1] and [source_zip_map2] below already do.  Stated
   with FST and SND instead it is the same theorem in a spelling no
   translated goal arrives in. *)
Theorem source_zip_map_map:
  !xs ys f g.
    ZIP (MAP f xs, MAP g ys) =
    MAP (UNCURRY (\x y. (f x, g y))) (ZIP (xs, ys))
Proof
  Induct_on `xs`
  >- simp[listTheory.ZIP_def]
  >> Cases_on `ys`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_zip_map1:
  !xs ys f.
    ZIP (MAP f xs, ys) =
    MAP (UNCURRY (\x y. (f x, y))) (ZIP (xs, ys))
Proof
  Induct_on `xs`
  >- simp[listTheory.ZIP_def]
  >> Cases_on `ys`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_zip_map2:
  !xs ys f.
    ZIP (xs, MAP f ys) =
    MAP (UNCURRY (\x y. (x, f y))) (ZIP (xs, ys))
Proof
  Induct_on `xs`
  >- simp[listTheory.ZIP_def]
  >> Cases_on `ys`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_el_zip_min:
  !xs ys index.
    index < MIN (LENGTH xs) (LENGTH ys) ==>
    EL index (ZIP (xs, ys)) = (EL index xs, EL index ys)
Proof
  Induct_on `xs`
  >- simp[]
  >> Cases_on `ys`
  >- simp[]
  >> Cases_on `index`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_fst_el_zip_min:
  !xs ys index.
    index < LENGTH xs /\ index < LENGTH ys ==>
    FST (EL index (ZIP (xs, ys))) = EL index xs
Proof
  rpt strip_tac
  >> `index < MIN (LENGTH xs) (LENGTH ys)` by simp[]
  >> simp[source_el_zip_min]
QED

Theorem source_snd_el_zip_min:
  !xs ys index.
    index < LENGTH xs /\ index < LENGTH ys ==>
    SND (EL index (ZIP (xs, ys))) = EL index ys
Proof
  rpt strip_tac
  >> `index < MIN (LENGTH xs) (LENGTH ys)` by simp[]
  >> simp[source_el_zip_min]
QED

(* Isabelle/HOL src/HOL/List.thy:2826 [nth_zip], declared [simp]: the
   simpset takes an index through a zip with no method naming it.
   Stated with two bounds, as Isabelle states it -- HOL4's [EL_ZIP]
   asks instead for equal lengths, which the truncating ZIP does not
   need. *)
Theorem source_nth_zip:
  !xs ys index.
    index < LENGTH xs ==> index < LENGTH ys ==>
    EL index (ZIP (xs, ys)) = (EL index xs, EL index ys)
Proof
  rpt strip_tac
  >> `index < MIN (LENGTH xs) (LENGTH ys)` by simp[]
  >> simp[source_el_zip_min]
QED

(* Stated as membership rather than as the set applied to a point.
   Isabelle's [set_conv_nth] is a rewrite the source proofs hand to
   [auto]; a set-applied statement matches nothing in a goal that says
   [MEM], so the citation would be carried and never fire. *)
(* src/HOL/List.thy:1907 @ f7e02b7e [set_conv_nth], the set equation
   [set xs = {xs!i | i. i < length xs}]. *)
Theorem source_set_conv_nth:
  !xs. LIST_TO_SET xs = {EL index xs | index | index < LENGTH xs}
Proof
  simp[pred_setTheory.EXTENSION, listTheory.MEM_EL]
  >> metis_tac[]
QED

(* Membership in a list read off its indices, which the proofs below
   take apart. *)
val mem_conv_nth =
  PURE_ONCE_REWRITE_RULE [boolTheory.CONJ_COMM] listTheory.MEM_EL

Theorem source_update_zip:
  !xs ys index pair.
    LUPDATE pair index (ZIP (xs, ys)) =
    ZIP (LUPDATE (FST pair) index xs,
         LUPDATE (SND pair) index ys)
Proof
  Induct_on `ys`
  >> Cases_on `xs`
  >> Cases_on `index`
  >> Cases_on `pair`
  >> simp[listTheory.ZIP_def, listTheory.LUPDATE_def]
QED

Theorem source_set_zip_leftD:
  !xs ys left right.
    (left, right) IN LIST_TO_SET (ZIP (xs, ys)) ==>
    left IN LIST_TO_SET xs
Proof
  simp[mem_conv_nth]
  >> rpt gen_tac
  >> strip_tac
  >> qexists_tac `n`
  >> fs[]
  >> `EL n (ZIP (xs, ys)) =
      (EL n xs, EL n ys)` by
       (irule source_el_zip_min >> simp[])
  >> fs[]
QED

Theorem source_set_zip_rightD:
  !xs ys left right.
    (left, right) IN LIST_TO_SET (ZIP (xs, ys)) ==>
    right IN LIST_TO_SET ys
Proof
  simp[mem_conv_nth]
  >> rpt gen_tac
  >> strip_tac
  >> qexists_tac `n`
  >> fs[]
  >> `EL n (ZIP (xs, ys)) =
      (EL n xs, EL n ys)` by
       (irule source_el_zip_min >> simp[])
  >> fs[]
QED

(* src/HOL/Groups.thy:60 @ f7e02b7e: [left_commute] of a commutative
   semigroup, which [ac_simps] collects, at [nat]'s addition. *)
Theorem source_add_left_commute:
  !a b c : num. b + (a + c) = a + (b + c)
Proof
  simp[]
QED

(* src/HOL/List.thy:3586 @ f7e02b7e: [nth_Cons']. *)
Theorem source_nth_Cons':
  !x xs index.
    EL index (x::xs) = if index = 0 then x else EL (index - 1) xs
Proof
  Cases_on `index`
  >> simp[]
QED

(* src/HOL/List.thy:3898 @ f7e02b7e: [distinct_conv_nth]. *)
Theorem source_distinct_conv_nth:
  !xs.
    ALL_DISTINCT xs <=>
    !i. i < LENGTH xs ==>
        !j. j < LENGTH xs ==> i <> j ==> EL i xs <> EL j xs
Proof
  rw[listTheory.EL_ALL_DISTINCT_EL_EQ]
  >> metis_tac[]
QED

(* src/HOL/List.thy:3916 @ f7e02b7e: [inj_on_nth]. *)
Theorem source_inj_on_nth:
  !xs indices.
    ALL_DISTINCT xs ==>
    (!index. index IN indices ==> index < LENGTH xs) ==>
    source_inj_on (\index. EL index xs) indices
Proof
  simp[source_inj_on_def]
  >> metis_tac[listTheory.ALL_DISTINCT_EL_IMP]
QED

Theorem source_nth_eq_iff_index_eq:
  !xs first second.
    ALL_DISTINCT xs ==>
    first < LENGTH xs ==>
    second < LENGTH xs ==>
    (EL first xs = EL second xs <=> first = second)
Proof
  metis_tac[listTheory.ALL_DISTINCT_EL_IMP]
QED

Theorem source_set_update_subset_insert:
  !xs index replacement value.
    value IN LIST_TO_SET (LUPDATE replacement index xs) ==>
    value = replacement \/ value IN LIST_TO_SET xs
Proof
  metis_tac[listTheory.MEM_LUPDATE_E]
QED

Theorem source_subsetD:
  !source target value.
    source SUBSET target ==>
    value IN source ==>
    value IN target
Proof
  simp[pred_setTheory.SUBSET_DEF]
QED

(* List.thy:5992 @ f7e02b7e [sorted_wrt_upto], declared simp, and the
   membership fact [set_upto] it rests on. *)
Theorem source_set_upto:
  !i j x. MEM x (source_upto i j) <=> i <= x /\ x <= j
Proof
  ho_match_mp_tac source_upto_ind
  >> rw[]
  >> rw[Once source_upto_def]
  >> fs[]
  >> intLib.ARITH_TAC
QED

Theorem source_sorted_wrt_upto:
  !i j. source_sorted_wrt ($<) (source_upto i j)
Proof
  ho_match_mp_tac source_upto_ind
  >> rw[]
  >> rw[Once source_upto_def, source_sorted_wrt_def, source_set_upto]
  >> fs[]
  >> intLib.ARITH_TAC
QED

(* Isabelle cites [sorted_wrt_mono_rel] with its second premise already
   discharged by [sorted_wrt_upto].  An instance reached that way is its
   own citation, so it is stated as its own theorem rather than left to
   be recombined. *)
Theorem source_sorted_wrt_mono_rel_upto:
  !relation lower upper.
    (!left right.
       MEM left (source_upto lower upper) ==>
       MEM right (source_upto lower upper) ==>
       left < right ==> relation left right) ==>
    source_sorted_wrt relation (source_upto lower upper)
Proof
  rpt strip_tac
  >> irule source_sorted_wrt_mono_rel
  >> qexists_tac `$<`
  >> simp[source_sorted_wrt_upto]
QED

(* Isabelle/HOL src/HOL/List.thy:5185-5327. *)
Definition source_rotate1_def:
  (source_rotate1 ([] : 'a list) = []) /\
  (source_rotate1 (head::tail) = tail ++ [head])
End

Definition source_rotate_def:
  source_rotate count (xs : 'a list) =
    FUNPOW source_rotate1 count xs
End

(* List.thy:289 @ f7e02b7e: [rotate n = rotate1 ^^ n], the definition
   as Isabelle states it, between functions. *)
Theorem source_rotate_funpow:
  !count. source_rotate count = FUNPOW source_rotate1 count
Proof
  simp[FUN_EQ_THM, source_rotate_def]
QED

(* List.thy:5191 and 5194 @ f7e02b7e [rotate0] and [rotate_Suc], both
   declared simp; [id] is [I]. *)
Theorem source_rotate0:
  source_rotate 0 = I
Proof
  simp[FUN_EQ_THM, source_rotate_def]
QED

Theorem source_rotate_Suc:
  !count xs.
    source_rotate (SUC count) xs = source_rotate1 (source_rotate count xs)
Proof
  simp[source_rotate_def, arithmeticTheory.FUNPOW_SUC]
QED

(* Nat.thy:1506 @ f7e02b7e [funpow_add], between functions as Isabelle
   states it. *)
Theorem source_funpow_add:
  !function left right.
    FUNPOW function (left + right) =
    FUNPOW function left o FUNPOW function right
Proof
  simp[FUN_EQ_THM, arithmeticTheory.FUNPOW_ADD]
QED

(* Nat.thy:1513 @ f7e02b7e [funpow_swap1]. *)
Theorem source_funpow_swap1:
  !function count value.
    function (FUNPOW function count value) =
    FUNPOW function count (function value)
Proof
  metis_tac[arithmeticTheory.FUNPOW, arithmeticTheory.FUNPOW_SUC]
QED

(* Isabelle/HOL src/HOL/List.thy:5197 [rotate_add].  Stated on
   [source_rotate], as Isabelle states it: a method citing it reads a
   fact about rotation, not one about FUNPOW that only reaches the
   goal once the definition is unfolded. *)
Theorem source_rotate_add:
  !left right.
    source_rotate (left + right) =
    source_rotate left o source_rotate right
Proof
  simp[FUN_EQ_THM, source_rotate_def, arithmeticTheory.FUNPOW_ADD]
QED

Theorem source_funpow_rotate1_swap:
  !count xs.
    source_rotate1 (FUNPOW source_rotate1 count xs) =
    FUNPOW source_rotate1 count (source_rotate1 xs)
Proof
  Induct
  >> simp[arithmeticTheory.FUNPOW_SUC]
QED

Theorem source_rotate_split_period:
  !left right.
    source_rotate (LENGTH left) (left ++ right) = right ++ left
Proof
  Induct
  >- simp[source_rotate_def]
  >> rpt gen_tac
  >> simp[source_rotate_def, arithmeticTheory.FUNPOW_SUC,
          source_funpow_rotate1_swap, source_rotate1_def]
  >> first_x_assum
       (qspec_then `right ++ [h]` mp_tac)
  >> simp[source_rotate_def, listTheory.APPEND_ASSOC]
QED

Theorem source_rotate_period:
  !xs. source_rotate (LENGTH xs) xs = xs
Proof
  gen_tac
  >> qspecl_then [`xs`, `[]`] mp_tac source_rotate_split_period
  >> simp[]
QED

Theorem source_rotate_conv_mod:
  !count xs.
    source_rotate count xs =
    source_rotate (count MOD LENGTH xs) xs
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >- simp[source_rotate_def, source_rotate1_def]
  >> fs[source_rotate_def]
  >> irule numberTheory.FUNPOW_MOD
  >> conj_tac
  >- simp[]
  >> qspec_then `h::t` mp_tac source_rotate_period
  >> simp[source_rotate_def]
QED

(* Rotating the empty list is the identity however often it is done,
   which is what makes [source_rotate_drop_take] unconditional: the
   modulus below is taken by a length that can be zero. *)
Theorem source_rotate_nil:
  !steps. source_rotate steps ([] : 'a list) = []
Proof
  Induct
  >- simp[source_rotate_def]
  >> simp[source_rotate_def, arithmeticTheory.FUNPOW_SUC]
  >> fs[source_rotate_def]
  >> simp[source_rotate1_def]
QED

Theorem source_rotate_drop_take_bounded:
  !steps xs.
    steps <= LENGTH xs ==>
    source_rotate steps xs = DROP steps xs ++ TAKE steps xs
Proof
  rpt strip_tac
  >> qspecl_then [`TAKE steps xs`, `DROP steps xs`] mp_tac
       source_rotate_split_period
  >> simp[]
QED

Theorem source_rotate_drop_take:
  !steps xs.
    source_rotate steps xs =
    DROP (steps MOD LENGTH xs) xs ++ TAKE (steps MOD LENGTH xs) xs
Proof
  rpt strip_tac
  >> Cases_on `xs`
  >- simp[source_rotate_nil]
  >> qabbrev_tac `ys = h::t`
  >> `0 < LENGTH ys` by simp[Abbr `ys`]
  >> `steps MOD LENGTH ys < LENGTH ys` by simp[]
  >> ONCE_REWRITE_TAC [source_rotate_conv_mod]
  >> irule source_rotate_drop_take_bounded
  >> simp[]
QED

Theorem source_nth_rotate:
  !steps xs index.
    index < LENGTH xs ==>
    EL index (source_rotate steps xs) =
    EL ((steps + index) MOD LENGTH xs) xs
Proof
  rpt strip_tac
  >> `0 < LENGTH xs` by simp[]
  >> `steps MOD LENGTH xs < LENGTH xs` by simp[]
  >> `(steps + index) MOD LENGTH xs =
      (steps MOD LENGTH xs + index) MOD LENGTH xs`
       by metis_tac[arithmeticTheory.MOD_PLUS, arithmeticTheory.LESS_MOD]
  >> qabbrev_tac `offset = steps MOD LENGTH xs`
  >> simp[source_rotate_drop_take]
  >> Cases_on `index < LENGTH xs - offset`
  >- simp[rich_listTheory.EL_APPEND1, listTheory.EL_DROP]
  >> simp[rich_listTheory.EL_APPEND2, listTheory.EL_TAKE]
  >> `LENGTH xs <= index + offset` by simp[]
  >> `index + offset - LENGTH xs < LENGTH xs` by simp[]
  >> `(index + offset) MOD LENGTH xs = index + offset - LENGTH xs`
       by metis_tac[arithmeticTheory.SUB_MOD, arithmeticTheory.LESS_MOD]
  >> simp[]
QED

Definition source_unrotate1_def:
  source_unrotate1 (xs : 'a list) =
    if NULL xs then [] else LAST xs :: FRONT xs
End

Theorem source_rotate1_inverse:
  !xs.
    source_rotate1 (source_unrotate1 xs) = xs /\
    source_unrotate1 (source_rotate1 xs) = xs
Proof
  Cases
  >> simp[source_rotate1_def, source_unrotate1_def,
          listTheory.APPEND_FRONT_LAST,
          GSYM listTheory.SNOC_APPEND]
QED

(* src/HOL/List.thy:5305 and 5311 @ f7e02b7e: [inj_rotate1] and
   [surj_rotate1], of Isabelle's [inj] and [surj], which abbreviate
   [inj_on f UNIV] and [range f = UNIV].  A [blast] that is handed the
   two of them and [bijI] matches atoms, exactly as the source method's
   does. *)
Theorem source_rotate1_inj:
  source_inj_on source_rotate1 UNIV
Proof
  simp[source_inj_on_def]
  >> metis_tac[source_rotate1_inverse]
QED

Theorem source_rotate1_surj:
  IMAGE source_rotate1 UNIV = UNIV
Proof
  simp[pred_setTheory.EXTENSION]
  >> metis_tac[source_rotate1_inverse]
QED

(* src/HOL/Fun.thy:385 @ f7e02b7e: [bijI]. *)
Theorem source_bijI:
  !function.
    source_inj_on function UNIV ==>
    IMAGE function UNIV = UNIV ==>
    source_bij_betw function UNIV UNIV
Proof
  simp[source_bij_betw_def]
QED

(* Isabelle/HOL src/HOL/List.thy:292-293 (the definition) and
   5329-5411. *)
Definition source_nths_def:
  source_nths (xs : 'a list) (indices : num set) =
    MAP FST
      (FILTER (\pair. SND pair IN indices)
        (ZIP (xs, source_upt 0 (LENGTH xs))))
End

Theorem source_nths_index_zip:
  !xs : 'a list.
    ZIP (xs, source_upt 0 (LENGTH xs)) =
    MAP (\index. (EL index xs, index))
      (GENLIST (\index. index) (LENGTH xs))
Proof
  simp[source_upt_genlist, listTheory.LIST_EQ_REWRITE,
       listTheory.LENGTH_ZIP, listTheory.EL_ZIP, listTheory.EL_MAP,
       listTheory.EL_GENLIST]
QED

Theorem source_nths_filter_bridge:
  !xs indices.
    source_nths xs indices =
    MAP (\index. EL index xs)
      (FILTER (\index. index IN indices)
        (rich_list$COUNT_LIST (LENGTH xs)))
Proof
  simp[source_nths_def, source_nths_index_zip,
       rich_listTheory.FILTER_MAP, listTheory.MAP_MAP_o,
       combinTheory.o_DEF, rich_listTheory.COUNT_LIST_GENLIST,
       combinTheory.I_DEF, combinTheory.S_DEF, combinTheory.K_DEF]
QED

(* The recursion Isabelle does not state.  It is where the primitive
   equations went: consumers that take a [nths] apart one element at a
   time use this, and the definition stays the one the source writes. *)
Theorem source_nths_recursion:
  (!indices. source_nths ([] : 'a list) indices = []) /\
  (!head tail indices.
     source_nths (head::tail) indices =
     (if 0 IN indices then [head] else []) ++
     source_nths tail {index | SUC index IN indices})
Proof
  conj_tac
  >- simp[source_nths_filter_bridge, rich_listTheory.COUNT_LIST_def]
  >> rpt gen_tac
  >> Cases_on `0 IN indices`
  >> simp[source_nths_filter_bridge, rich_listTheory.COUNT_LIST_def,
          rich_listTheory.FILTER_MAP, listTheory.MAP_MAP_o,
          combinTheory.o_DEF, listTheory.EL]
QED

Theorem source_set_nths:
  !xs indices.
    LIST_TO_SET (source_nths xs indices) =
    {value | ?index. index < LENGTH xs /\ index IN indices /\
                     value = EL index xs}
Proof
  rw[source_nths_filter_bridge, pred_setTheory.EXTENSION,
     listTheory.MEM_MAP, listTheory.MEM_FILTER,
     rich_listTheory.MEM_COUNT_LIST]
  >> metis_tac[]
QED

Theorem source_card_less_suc[local]:
  !indices bound.
    CARD {index | index IN indices /\ index < SUC bound} =
    (if 0 IN indices then 1 else 0) +
    CARD {index | SUC index IN indices /\ index < bound}
Proof
  rpt gen_tac
  >> `{index | index IN indices /\ index < SUC bound} =
      (if 0 IN indices then {0} else {}) UNION
      IMAGE SUC {index | SUC index IN indices /\ index < bound}`
       by (rw[pred_setTheory.EXTENSION]
           >> Cases_on `x`
           >> simp[]
           >> metis_tac[])
  >> pop_assum SUBST1_TAC
  >> `FINITE {index | SUC index IN indices /\ index < bound}`
       by (irule pred_setTheory.SUBSET_FINITE_I
           >> qexists_tac `count bound`
           >> simp[pred_setTheory.SUBSET_DEF])
  >> `CARD (IMAGE SUC {index | SUC index IN indices /\ index < bound}) =
      CARD {index | SUC index IN indices /\ index < bound}`
       by (irule pred_setTheory.CARD_IMAGE_INJ >> simp[])
  >> rw[]
  >> simp[pred_setTheory.CARD_UNION_EQN, pred_setTheory.IMAGE_FINITE]
  >> `{0} INTER
      IMAGE SUC {index | SUC index IN indices /\ index < bound} = {}`
       by rw[pred_setTheory.EXTENSION]
  >> simp[]
QED

(* src/HOL/List.thy:5403 @ f7e02b7e [nths_nths].  The set of earlier
   indices is bounded, so its [card] is HOL4's [CARD] without a
   finiteness premise.  The comprehensions are set-builder terms, as in
   [source_nths_recursion]: written as bare predicates, HOL4's simpset
   eta-reduces [\index. n <= index] to [$<= n], where membership no
   longer reads the condition. *)
Theorem source_nths_nths:
  !xs indices selection.
    source_nths (source_nths xs indices) selection =
    source_nths xs
      {index | index IN indices /\
               ?position. position IN selection /\
                 CARD {earlier | earlier IN indices /\ earlier < index} =
                 position}
Proof
  Induct
  >- simp[source_nths_recursion]
  >> rpt gen_tac
  >> `{earlier : num | F} = {}` by simp[pred_setTheory.EXTENSION]
  >> Cases_on `0 IN indices`
  >> simp[source_nths_recursion, source_card_less_suc]
  >> AP_TERM_TAC
  >> simp[pred_setTheory.EXTENSION, arithmeticTheory.ADD1]
QED

(* src/HOL/List.thy:5406 @ f7e02b7e [drop_eq_nths]. *)
Theorem source_drop_eq_nths:
  !n xs. DROP n xs = source_nths xs {index | n <= index}
Proof
  Induct_on `xs`
  >- simp[source_nths_recursion]
  >> rpt gen_tac
  >> Cases_on `n`
  >| [first_x_assum (qspec_then `0` assume_tac),
      first_x_assum (qspec_then `n'` assume_tac)]
  >> simp[source_nths_recursion]
  >> `{index : num | 0 <= index} = UNIV` by simp[pred_setTheory.EXTENSION]
  >> fs[]
QED

(* src/HOL/HOL.thy:311 @ f7e02b7e [arg_cong2]. *)
Theorem source_arg_cong2:
  !f a b c d. a = b ==> c = d ==> f a c = f b d
Proof
  simp[]
QED

(* The index-list case, from which the general statement below follows. *)
Theorem source_length_filter_count_index:
  !predicate size.
    LENGTH
      (FILTER predicate (rich_list$COUNT_LIST size)) =
    CARD {index | index < size /\ predicate index}
Proof
  rpt gen_tac
  >> qabbrev_tac
       `selected = FILTER predicate (rich_list$COUNT_LIST size)`
  >> `ALL_DISTINCT selected`
       by simp[Abbr `selected`, listTheory.FILTER_ALL_DISTINCT,
               rich_listTheory.all_distinct_count_list]
  >> drule listTheory.ALL_DISTINCT_CARD_LIST_TO_SET
  >> strip_tac
  >> fs[Abbr `selected`, listTheory.LIST_TO_SET_FILTER,
        rich_listTheory.COUNT_LIST_COUNT]
  >> `{index | predicate index} INTER count size =
      {index | index < size /\ predicate index}`
       by (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_COUNT]
           >> metis_tac[])
  >> fs[]
QED

(* src/HOL/List.thy: length_filter_conv_card.  Isabelle states it for
   any list; the index list is the special case above. *)
Theorem source_length_filter_count:
  !predicate xs : 'a list.
    LENGTH (FILTER predicate xs) =
    CARD {index | index < LENGTH xs /\ predicate (EL index xs)}
Proof
  rpt gen_tac
  >> `LENGTH (FILTER predicate xs) =
      LENGTH (FILTER (\index. predicate (EL index xs))
                (rich_list$COUNT_LIST (LENGTH xs)))`
       by (Induct_on `xs`
           >> simp[rich_listTheory.COUNT_LIST_def,
                   rich_listTheory.FILTER_MAP, listTheory.EL,
                   combinTheory.o_DEF]
           >> rw[])
  >> simp[source_length_filter_count_index]
QED

(* src/HOL/List.thy:1713 @ f7e02b7e: [length_filter_less].  HOL4's
   rich_listTheory.LENGTH_FILTER_LESS carries the same content with the
   premise packed as an EXISTS over the negated predicate; Isabelle
   names the element the predicate fails at, and states the two
   premises as a meta-implication chain rather than a conjunction, so a
   destruction rule built from it matches the membership alone. *)
Theorem source_length_filter_less:
  !value xs predicate.
    MEM value xs ==>
    ~predicate value ==>
    LENGTH (FILTER predicate xs) < LENGTH xs
Proof
  rpt strip_tac
  >> irule rich_listTheory.LENGTH_FILTER_LESS
  >> simp[listTheory.EXISTS_MEM, combinTheory.o_THM]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:8287-8321. *)
Definition source_atMost_def:
  source_atMost le bound = {value | le value bound}
End

Definition source_lessThan_def:
  source_lessThan lt bound = {value | lt value bound}
End

Definition source_atLeast_def:
  source_atLeast le bound = {value | le bound value}
End

Definition source_greaterThan_def:
  source_greaterThan lt bound = {value | lt bound value}
End

Definition source_greaterThanLessThan_def:
  source_greaterThanLessThan lt lower upper =
    {value | lt lower value /\ lt value upper}
End

Definition source_atLeastAtMost_def:
  source_atLeastAtMost le lower upper =
    {value | le lower value /\ le value upper}
End

Definition source_greaterThanAtMost_def:
  source_greaterThanAtMost le lt lower upper =
    {value | lt lower value /\ le value upper}
End

Definition source_atLeastLessThan_def:
  source_atLeastLessThan le lt lower upper =
    {value | le lower value /\ lt value upper}
End

(* src/HOL/Set_Interval.thy:198 @ f7e02b7e [atLeastLessThan_iff]. *)
Theorem source_atLeastLessThan_iff:
  !le lt lower upper value.
    value IN source_atLeastLessThan le lt lower upper <=>
    le lower value /\ lt value upper
Proof
  simp[source_atLeastLessThan_def]
QED

(* src/HOL/Set_Interval.thy:1467 @ f7e02b7e [card_atLeastLessThan], at
   nat. *)
Theorem source_card_atLeastLessThan:
  !lower upper.
    CARD (source_atLeastLessThan ($<=) ($<) lower upper) = upper - lower
Proof
  rpt gen_tac
  >> `source_atLeastLessThan ($<=) ($<) lower upper =
      IMAGE (\offset. lower + offset) (count (upper - lower))`
       by (rw[source_atLeastLessThan_def, pred_setTheory.EXTENSION,
              EQ_IMP_THM]
           >> simp[]
           >> qexists_tac `x - lower`
           >> simp[])
  >> pop_assum SUBST1_TAC
  >> irule EQ_TRANS
  >> qexists_tac `CARD (count (upper - lower))`
  >> conj_tac >- (irule pred_setTheory.CARD_IMAGE_INJ >> simp[])
  >> simp[]
QED

(* src/HOL/Set_Interval.thy:1461 @ f7e02b7e [card_lessThan], declared
   simp, at [nat]. *)
Theorem source_card_lessThan:
  !upper. CARD (source_lessThan ($<) upper) = upper
Proof
  rw[source_lessThan_def, GSYM pred_setTheory.count_def]
QED

(* src/HOL/Set_Interval.thy:1464 @ f7e02b7e [card_atMost], declared
   simp, at [nat]. *)
Theorem source_card_atMost:
  !upper. CARD (source_atMost ($<=) upper) = SUC upper
Proof
  gen_tac
  >> `source_atMost ($<=) upper = count (SUC upper)`
       by rw[source_atMost_def, pred_setTheory.EXTENSION]
  >> simp[]
QED

(* src/HOL/Nat.thy:388 and src/HOL/Int.thy:84 @ f7e02b7e: [nat] and
   [int] are instances of [linorder], whose <= and < the translation
   renders as a WeakLinearOrder and a StrongLinearOrder. *)
Theorem source_num_weak_linear_order:
  relation$WeakLinearOrder ($<= : num -> num -> bool)
Proof
  simp[relationTheory.WeakLinearOrder,
       relationTheory.WeakOrder,
       relationTheory.reflexive_def,
       relationTheory.transitive_def,
       relationTheory.antisymmetric_def,
       relationTheory.trichotomous]
QED

Theorem source_int_weak_linear_order:
  relation$WeakLinearOrder ($<= : int -> int -> bool)
Proof
  simp[relationTheory.WeakLinearOrder,
       relationTheory.WeakOrder,
       relationTheory.reflexive_def,
       relationTheory.transitive_def,
       relationTheory.antisymmetric_def,
       relationTheory.trichotomous]
  >> intLib.ARITH_TAC
QED

Theorem source_num_strong_linear_order:
  relation$StrongLinearOrder ($< : num -> num -> bool)
Proof
  simp[relationTheory.StrongLinearOrder,
       relationTheory.StrongOrder,
       relationTheory.irreflexive_def,
       relationTheory.transitive_def,
       relationTheory.trichotomous]
QED

Theorem source_int_strong_linear_order:
  relation$StrongLinearOrder ($< : int -> int -> bool)
Proof
  simp[relationTheory.StrongLinearOrder,
       relationTheory.StrongOrder,
       relationTheory.irreflexive_def,
       relationTheory.transitive_def,
       relationTheory.trichotomous]
  >> intLib.ARITH_TAC
QED
(* src/HOL/List.thy:6167 @ f7e02b7e [filter_equals_takeWhile_sorted_rev],
   stated in linorder.  The class's [<] is [lt], tied to its [<=] by
   the axiom [less_le_not_le] (Orderings.thy:116). *)
Theorem source_filter_equals_takeWhile_sorted_rev:
  !le lt.
    relation$WeakLinearOrder le ==>
    (!x y. lt x y <=> le x y /\ ~le y x) ==>
    !(function : 'b -> 'a) xs threshold.
      source_sorted le (REVERSE (MAP function xs)) ==>
      FILTER (\x. lt threshold (function x)) xs =
      takeWhile (\x. lt threshold (function x)) xs
Proof
  rpt gen_tac >> rpt disch_tac
  >> drule source_weak_linear_transitive >> strip_tac
  >> `!a b. le a b \/ le b a`
       by gvs[relationTheory.WeakLinearOrder_dichotomy]
  >> gen_tac
  >> Induct >- simp[listTheory.takeWhile_def]
  >> rpt gen_tac
  >> simp[source_sorted_bridge, sortingTheory.SORTED_APPEND,
          listTheory.MEM_REVERSE, listTheory.MEM_MAP, PULL_EXISTS,
          listTheory.takeWhile_def]
  >> strip_tac
  >> Cases_on `le threshold (function h) /\ ~le (function h) threshold`
  >> simp[]
  >> Cases_on `xs` >> gvs[listTheory.takeWhile_def]
  >> `le (function h) threshold` by metis_tac[]
  >> metis_tac[relationTheory.transitive_def]
QED

(* src/HOL/Orderings.thy:116 @ f7e02b7e [less_le_not_le], the order
   class's axiom, at [nat]. *)
Theorem source_less_le_not_le:
  !x y : num. x < y <=> x <= y /\ ~(y <= x)
Proof
  DECIDE_TAC
QED

Theorem source_less_than_count:
  !bound.
    source_lessThan ($<) bound = pred_set$count bound
Proof
  simp[source_lessThan_def, pred_setTheory.count_def,
       pred_setTheory.EXTENSION]
QED

(* src/HOL/Set_Interval.thy: lessThan_atLeast0. *)
Theorem source_lessThan_atLeast0:
  !bound : num.
    source_lessThan ($< : num -> num -> bool) bound =
    source_atLeastLessThan ($<= : num -> num -> bool)
      ($< : num -> num -> bool) 0 bound
Proof
  simp[source_lessThan_def, source_atLeastLessThan_def,
       pred_setTheory.EXTENSION]
QED

(* src/HOL/List.thy:6831 @ f7e02b7e.  [sorted_list_of_set_range] is simp
   there.  Its three side conditions -- the interval is finite, the
   interval list is sorted and repeats nothing, and it enumerates the
   interval -- are what the uniqueness theorem asks for, and are stated
   separately here because each is about the interval alone. *)
Theorem source_atLeastLessThan_finite:
  !lower upper : num.
    FINITE (source_atLeastLessThan ($<=) ($<) lower upper)
Proof
  rw[source_atLeastLessThan_def]
  >> irule pred_setTheory.SUBSET_FINITE
  >> qexists `pred_set$count upper`
  >> rw[pred_setTheory.SUBSET_DEF, pred_setTheory.count_def]
QED

(* The results src/HOL/List.thy @ f7e02b7e declares simp about
   [upt]. *)

(* List.thy:1381 [set_upt]. *)
Theorem source_set_upt:
  !lower upper.
    LIST_TO_SET (source_upt lower upper) =
    source_atLeastLessThan ($<=) ($<) lower upper
Proof
  rw[source_upt_genlist, source_atLeastLessThan_def,
     pred_setTheory.EXTENSION, listTheory.MEM_GENLIST]
  >> eq_tac
  >- (strip_tac >> simp[])
  >> strip_tac >> qexists_tac `x - lower` >> simp[]
QED

(* List.thy:3467 [upt_conv_Nil]. *)
Theorem source_upt_conv_Nil:
  !start finish. finish <= start ==> source_upt start finish = []
Proof
  rw[source_upt_genlist]
  >> `finish - start = 0` by decide_tac
  >> simp[]
QED

(* List.thy:3470 [upt_eq_Nil_conv]. *)
Theorem source_upt_eq_Nil_conv:
  !start finish.
    (source_upt start finish = []) <=> finish = 0 \/ finish <= start
Proof
  rw[source_upt_genlist, listTheory.GENLIST_EQ_NIL]
  >> decide_tac
QED

(* List.thy:3500 [length_upt]. *)
Theorem source_length_upt:
  !start finish. LENGTH (source_upt start finish) = finish - start
Proof
  simp[source_upt_genlist]
QED

(* List.thy:3503 [nth_upt]. *)
Theorem source_nth_upt:
  !start offset finish.
    start + offset < finish ==>
    EL offset (source_upt start finish) = start + offset
Proof
  simp[source_upt_genlist, listTheory.EL_GENLIST]
QED

(* List.thy:3461 [upt_rec], cited rather than declared. *)
Theorem source_upt_rec:
  !start finish.
    source_upt start finish =
    if start < finish then start :: source_upt (SUC start) finish
    else []
Proof
  rw[source_upt_genlist]
  >- (`finish - start = SUC (finish - SUC start)` by decide_tac
      >> simp[listTheory.GENLIST_CONS, listTheory.GENLIST_FUN_EQ,
              combinTheory.o_DEF])
  >> `finish - start = 0` by decide_tac
  >> simp[]
QED

(* List.thy:3465 [upt_rec_numeral], declared simp: [upt_rec] at two
   numerals. *)
Theorem source_upt_rec_numeral:
  !m n.
    source_upt (NUMERAL m) (NUMERAL n) =
    if NUMERAL m < NUMERAL n then
      NUMERAL m :: source_upt (SUC (NUMERAL m)) (NUMERAL n)
    else []
Proof
  rpt gen_tac
  >> MATCH_ACCEPT_TAC source_upt_rec
QED

(* List.thy:3506 [hd_upt]. *)
Theorem source_hd_upt:
  !start finish. start < finish ==> HD (source_upt start finish) = start
Proof
  rw[Once source_upt_rec]
QED

(* List.thy:3509 [tl_upt]. *)
Theorem source_tl_upt:
  !start finish.
    TL (source_upt start finish) = source_upt (SUC start) finish
Proof
  rw[Once source_upt_rec]
  >> rw[source_upt_conv_Nil]
QED

(* List.thy:3512 [last_upt]. *)
Theorem source_last_upt:
  !start finish.
    start < finish ==> LAST (source_upt start finish) = finish - 1
Proof
  rpt strip_tac
  >> Cases_on `finish`
  >- fs[]
  >> rw[source_upt_def, listTheory.LAST_APPEND_CONS, listTheory.LAST_DEF]
QED

(* List.thy:3515 [take_upt]. *)
Theorem source_take_upt:
  !start amount finish.
    start + amount <= finish ==>
    TAKE amount (source_upt start finish) =
    source_upt start (start + amount)
Proof
  rw[source_upt_genlist, listTheory.TAKE_GENLIST]
  >> `MIN amount (finish - start) = amount`
       by (rw[arithmeticTheory.MIN_DEF] >> decide_tac)
  >> simp[]
QED

(* List.thy:3522 [drop_upt]. *)
Theorem source_drop_upt:
  !amount start finish.
    DROP amount (source_upt start finish) =
    source_upt (start + amount) finish
Proof
  rw[source_upt_genlist, listTheory.DROP_GENLIST, combinTheory.o_DEF,
     listTheory.GENLIST_FUN_EQ]
  >> decide_tac
QED

(* List.thy:3837 [distinct_upt]. *)
Theorem source_distinct_upt:
  !start finish. ALL_DISTINCT (source_upt start finish)
Proof
  rw[source_upt_genlist, listTheory.ALL_DISTINCT_GENLIST]
QED

(* List.thy:4294 [remdups_upt]. *)
Theorem source_remdups_upt:
  !start finish. nub (source_upt start finish) = source_upt start finish
Proof
  simp[source_distinct_upt, listTheory.all_distinct_nub_id]
QED

(* List.thy:5989 [sorted_wrt_upt]. *)
Theorem source_sorted_wrt_upt:
  !start finish. source_sorted_wrt ($<) (source_upt start finish)
Proof
  rpt gen_tac
  >> `relation$transitive ($< : num -> num -> bool)`
       by simp[relationTheory.transitive_def]
  >> simp[source_sorted_wrt_bridge, source_upt_genlist,
          sortingTheory.SORTED_GENLIST_PLUS]
QED

(* List.thy:6208 [sorted_upt], [sorted [m..<n]]: Isabelle's [sorted]
   abbreviates [sorted_wrt (<=)], so that is the statement. *)
Theorem source_sorted_upt:
  !start finish. source_sorted_wrt ($<=) (source_upt start finish)
Proof
  rpt gen_tac
  >> `relation$transitive ($<= : num -> num -> bool)`
       by simp[relationTheory.transitive_def]
  >> simp[source_sorted_wrt_bridge, source_upt_genlist]
  >> irule sortingTheory.SORTED_weaken
  >> qexists_tac `$<`
  >> simp[sortingTheory.SORTED_GENLIST_PLUS]
QED

(* List.thy:6412 [sort_upt], [sort [m..<n] = [m..<n]]: [sort] abbreviates
   [sort_key (%x. x)]. *)
Theorem source_sort_upt:
  !start finish.
    source_sort_key ($<=) I (source_upt start finish) =
    source_upt start finish
Proof
  rpt gen_tac
  >> irule source_sort_key_id_if_sorted
  >> simp[source_num_weak_linear_order, source_sorted_def,
          source_sorted_upt]
QED

(* List.thy:3481 [upt_Suc_append], cited. *)
Theorem source_upt_Suc_append:
  !start finish.
    start <= finish ==>
    source_upt start (SUC finish) = source_upt start finish ++ [finish]
Proof
  simp[source_upt_def]
QED

(* List.thy:3485 [upt_conv_Cons], cited. *)
Theorem source_upt_conv_Cons:
  !start finish.
    start < finish ==>
    source_upt start finish = start :: source_upt (SUC start) finish
Proof
  metis_tac[source_upt_rec]
QED

(* List.thy:3557 [map_nth_upt], cited: [map (nth xs) [m..<n]]. *)
Theorem source_map_nth_upt:
  !xs start finish.
    finish <= LENGTH xs ==>
    MAP (\index. EL index xs) (source_upt start finish) =
    TAKE (finish - start) (DROP start xs)
Proof
  rw[source_upt_genlist, listTheory.LIST_EQ_REWRITE, listTheory.EL_MAP,
     listTheory.EL_GENLIST, listTheory.EL_TAKE, listTheory.EL_DROP]
  >> rw[arithmeticTheory.MIN_DEF]
  >> decide_tac
QED

(* Isabelle cites [sorted_wrt_mono_rel] with its second premise already
   discharged by List.thy:5989 [sorted_wrt_upt].  An instance reached
   that way is its own citation, so it is stated as its own theorem
   rather than left to be recombined. *)
Theorem source_sorted_wrt_mono_rel_upt:
  !relation start finish.
    (!left right.
       MEM left (source_upt start finish) ==>
       MEM right (source_upt start finish) ==>
       left < right ==> relation left right) ==>
    source_sorted_wrt relation (source_upt start finish)
Proof
  rpt strip_tac
  >> irule source_sorted_wrt_mono_rel
  >> qexists_tac `$<`
  >> simp[source_sorted_wrt_upt]
  >> metis_tac[]
QED

(* List.thy:6831 [sorted_list_of_set_range], declared simp. *)
Theorem source_sorted_list_of_set_range:
  !lower upper : num.
    source_sorted_list_of_set ($<=)
      (source_atLeastLessThan ($<=) ($<) lower upper) =
    source_upt lower upper
Proof
  rpt gen_tac
  >> irule source_sorted_list_of_set_unique
  >> simp[source_atLeastLessThan_finite, source_set_upt,
          source_num_weak_linear_order, source_distinct_upt,
          source_sorted_def, source_sorted_upt]
QED

(* List.thy:3658 @ f7e02b7e [length_upto], declared simp.  Isabelle's
   [nat] is [Num] of the integer clamped at zero, as the corpus writes
   it elsewhere. *)
Theorem source_length_upto:
  !i j. LENGTH (source_upto i j) = Num (int_max (j - i + 1) 0)
Proof
  rw[source_upto_closed, integerTheory.INT_MAX]
  >> intLib.ARITH_TAC
QED

(* List.thy:3668 @ f7e02b7e [nth_upto], declared simp. *)
Theorem source_nth_upto:
  !i j k. i + &k <= j ==> EL k (source_upto i j) = i + &k
Proof
  rpt strip_tac
  >> `~(j < i) /\ k < SUC (Num (j - i))` by intLib.ARITH_TAC
  >> simp[source_upto_closed, listTheory.EL_GENLIST]
QED

(* List.thy:3661 @ f7e02b7e [set_upto], declared simp. *)
Theorem source_set_upto_interval:
  !i j. LIST_TO_SET (source_upto i j) = source_atLeastAtMost ($<=) i j
Proof
  rw[pred_setTheory.EXTENSION, source_atLeastAtMost_def, source_set_upto]
QED

(* List.thy:3840 @ f7e02b7e [distinct_upto], declared simp. *)
Theorem source_distinct_upto:
  !i j. ALL_DISTINCT (source_upto i j)
Proof
  rw[source_upto_closed, listTheory.ALL_DISTINCT_GENLIST]
  >> intLib.ARITH_TAC
QED

(* List.thy:6211 @ f7e02b7e [sorted_upto], declared simp. *)
Theorem source_sorted_upto:
  !m n. source_sorted_wrt ($<=) (source_upto m n)
Proof
  rpt gen_tac
  >> `relation$transitive ($<= : int -> int -> bool) /\
      relation$transitive ($< : int -> int -> bool)`
       by (simp[relationTheory.transitive_def] >> intLib.ARITH_TAC)
  >> `sorting$SORTED ($<) (source_upto m n)`
       by metis_tac[source_sorted_wrt_upto, source_sorted_wrt_bridge]
  >> simp[source_sorted_wrt_bridge]
  >> irule sortingTheory.SORTED_weaken
  >> qexists_tac `$<`
  >> simp[]
  >> intLib.ARITH_TAC
QED

(* List.thy:6415 @ f7e02b7e [sort_upto], [sort [i..j] = [i..j]],
   declared simp: [sort] abbreviates [sort_key (%x. x)]. *)
Theorem source_sort_upto:
  !i j. source_sort_key ($<=) I (source_upto i j) = source_upto i j
Proof
  rpt gen_tac
  >> irule source_sort_key_id_if_sorted
  >> simp[source_int_weak_linear_order, source_sorted_def,
          source_sorted_upto]
QED

(* List.thy:6843 @ f7e02b7e [sorted_lift_of_set_eq_upto], declared
   simp. *)
Theorem source_sorted_lift_of_set_eq_upto:
  !k l.
    source_sorted_list_of_set ($<=) (source_atLeastAtMost ($<=) k l) =
    source_upto k l
Proof
  rpt gen_tac
  >> `source_atLeastAtMost ($<=) k l = LIST_TO_SET (source_upto k l)`
       by simp[source_set_upto_interval]
  >> pop_assum SUBST1_TAC
  >> irule source_sorted_list_of_set_unique
  >> simp[source_int_weak_linear_order, source_sorted_def,
          source_sorted_upto, source_distinct_upto]
QED

(* Set_Interval.thy:56 [greaterThanAtMost_def], Isabelle's defining
   equation: the translation defines the constant by its membership
   reading, [greaterThanAtMost_iff]. *)
Theorem source_greaterThanAtMost_inter:
  !le lt lower upper.
    source_greaterThanAtMost le lt lower upper =
    source_greaterThan lt lower INTER source_atMost le upper
Proof
  rw[source_greaterThanAtMost_def, source_greaterThan_def,
     source_atMost_def, pred_setTheory.EXTENSION]
QED

(* Set_Interval.thy:211 [greaterThanLessThan_eq]. *)
Theorem source_greaterThanLessThan_eq:
  !lt lower upper.
    source_greaterThanLessThan lt lower upper =
    source_greaterThan lt lower INTER source_lessThan lt upper
Proof
  rw[source_greaterThanLessThan_def, source_greaterThan_def,
     source_lessThan_def, pred_setTheory.EXTENSION]
QED

(* List.thy:6869 @ f7e02b7e [nth_sorted_list_of_set_greaterThanLessThan]
   at [of n "Suc j" i]. *)
Theorem source_nth_sorted_list_of_set_greaterThanLessThan_Suc:
  !index lower upper.
    index < SUC upper - SUC lower ==>
    EL index
      (source_sorted_list_of_set ($<=)
        (source_greaterThanLessThan ($<) lower (SUC upper))) =
    SUC (lower + index)
Proof
  rpt strip_tac
  >> `source_greaterThanLessThan ($<) lower (SUC upper) =
      source_atLeastLessThan ($<=) ($<) (SUC lower) (SUC upper)`
       by rw[source_greaterThanLessThan_def, source_atLeastLessThan_def,
             pred_setTheory.EXTENSION]
  >> simp[source_sorted_list_of_set_range, source_nth_upt]
QED

Theorem source_lessThan_Suc_atMost:
  !bound.
    source_lessThan ($<) (SUC bound) = source_atMost ($<=) bound
Proof
  rw[source_lessThan_def, source_atMost_def, pred_setTheory.EXTENSION]
QED

Theorem source_sorted_list_of_count:
  !bound.
    source_sorted_list_of_set ($<=) (pred_set$count bound) =
    rich_list$COUNT_LIST bound
Proof
  gen_tac
  >> irule source_sorted_list_of_set_unique
  >> simp[source_num_weak_linear_order,
          source_sorted_bridge,
          sortingTheory.sorted_count_list,
          rich_listTheory.all_distinct_count_list,
          rich_listTheory.COUNT_LIST_COUNT]
QED

Theorem source_sorted_list_of_set_less_than_suc:
  !bound.
    source_sorted_list_of_set ($<=)
      (source_lessThan ($<) (SUC bound)) =
    source_sorted_list_of_set ($<=)
      (source_lessThan ($<) bound) ++ [bound]
Proof
  simp[source_less_than_count,
       source_sorted_list_of_count,
       rich_listTheory.COUNT_LIST_SNOC,
       listTheory.SNOC_APPEND]
QED

(* Isabelle/HOL src/HOL/List.thy:8527-8548. *)
Definition source_map_filter_def:
  source_map_filter function xs =
    MAP (THE o function)
      (FILTER (\value. function value <> NONE) xs)
End

(* Isabelle/HOL src/HOL/List.thy:8199-8206, 8673-8694. *)
Definition source_can_select_def:
  source_can_select predicate domain <=>
    ?value.
      value IN domain /\ predicate value /\
      !other.
        other IN domain /\ predicate other ==> other = value
End

Definition source_list_ex1_def:
  source_list_ex1 predicate xs <=>
    source_can_select predicate (LIST_TO_SET xs)
End

Definition source_list_all_def:
  source_list_all predicate xs <=> EVERY predicate xs
End

(* src/HOL/Option.thy:277 @ f7e02b7e, Isabelle's own definition:
   [these A = the ` {x : A. x ~= None}].  Isabelle's [the] is option's
   THE. *)
Definition source_these_def:
  source_these domain = IMAGE THE {value | value IN domain /\ value <> NONE}
End

(* The membership reading, Isabelle's [in_these_eq] (Option.thy:301),
   which no corpus method cites and Isabelle does not declare simp; the
   proofs below read the constant through it. *)
Theorem source_in_these_eq:
  !domain value. value IN source_these domain <=> SOME value IN domain
Proof
  rw[source_these_def, EQ_IMP_THM]
  >- (Cases_on `x` >> fs[])
  >> qexists_tac `SOME value`
  >> simp[]
QED

(* src/HOL/Option.thy:280 @ f7e02b7e [these_eq], with [Set.filter P A]
   read as the set former [{x | x IN A /\ P x}]. *)
Theorem source_these_eq:
  !domain.
    source_these domain =
    IMAGE THE {value | value IN domain /\ ($~ o IS_NONE) value}
Proof
  simp[source_these_def, optionTheory.IS_NONE_EQ_NONE]
QED

(* src/HOL/Option.thy:288, 291, 294 and 311 @ f7e02b7e: [these_empty],
   [these_insert_None], [these_insert_Some] and [these_image_Some_eq],
   all declared simp. *)
Theorem source_these_empty:
  source_these ({} : 'a option set) = {}
Proof
  simp[pred_setTheory.EXTENSION, source_in_these_eq]
QED

Theorem source_these_insert_None:
  !domain. source_these (NONE INSERT domain) = source_these domain
Proof
  simp[pred_setTheory.EXTENSION, source_in_these_eq]
QED

Theorem source_these_insert_Some:
  !value domain.
    source_these (SOME value INSERT domain) =
    value INSERT source_these domain
Proof
  simp[pred_setTheory.EXTENSION, source_in_these_eq]
QED

Theorem source_these_image_Some_eq:
  !domain. source_these (IMAGE SOME domain) = domain
Proof
  simp[pred_setTheory.EXTENSION, source_in_these_eq]
QED

(* src/HOL/Relation.thy:1090 @ f7e02b7e: [Id_on A] is the union over
   [A] of the singleton diagonals. *)
Definition source_Id_on_def:
  source_Id_on domain = BIGUNION (IMAGE (\value. {(value, value)}) domain)
End

(* Isabelle/HOL src/HOL/List.thy:7790-7870.  A set of pairs is
   represented as its curried membership predicate.

   The equation is stated at the argument the source's own definition
   is stated at -- [listrel1 r = {(xs, ys). ...}] names the set, not
   its membership -- and not at the two points the membership adds.  A
   citation of it is an [unfolding], which rewrites the goal before the
   search sees it, and a goal that equates two relations has no
   occurrence of the constant applied to a point for a pointwise
   equation to meet: [list_L7861_listrel1_converse] is
   [source_listrel1 (\left right. relation right left) = _], where the
   pointwise form rewrites nothing at all and the search is then left
   with an opaque constant on both sides. *)
Definition source_listrel1_def:
  source_listrel1 relation =
    \xs ys.
      ?prefix left right suffix.
        xs = prefix ++ left::suffix /\
        relation left right /\
        ys = prefix ++ right::suffix
End

(* src/HOL/List.thy: listrel1E.  The definition is an equivalence, which
   the claset cannot take as the elimination the method asks for. *)
Theorem source_listrel1E:
  !relation xs ys conclusion.
    source_listrel1 relation xs ys ==>
    (!prefix left right suffix.
       xs = prefix ++ left::suffix ==>
       ys = prefix ++ right::suffix ==>
       relation left right ==>
       conclusion) ==>
    conclusion
Proof
  metis_tac[source_listrel1_def]
QED

(* src/HOL/List.thy:7806 [not_Nil_listrel1] and :7809
   [not_listrel1_Nil], both declared [iff].  A one-step rewrite of a
   list is a rewrite of one of its positions, so neither end of it can
   be empty. *)
Theorem source_not_Nil_listrel1:
  !relation ys. ~source_listrel1 relation [] ys
Proof
  rpt gen_tac
  >> simp[source_listrel1_def]
  >> rpt strip_tac
  >> Cases_on `prefix`
  >> fs[]
QED

Theorem source_not_listrel1_Nil:
  !relation xs. ~source_listrel1 relation xs []
Proof
  rpt gen_tac
  >> simp[source_listrel1_def]
  >> rpt strip_tac
  >> Cases_on `prefix`
  >> fs[]
QED

(* src/HOL/List.thy:7812 [Cons_listrel1_Cons], declared [iff]: the step
   is either at the head or inside the tail. *)
Theorem source_Cons_listrel1_Cons:
  !relation x xs y ys.
    source_listrel1 relation (x::xs) (y::ys) <=>
    relation x y /\ xs = ys \/ x = y /\ source_listrel1 relation xs ys
Proof
  rpt gen_tac
  >> eq_tac
  >- (strip_tac
      >> fs[source_listrel1_def]
      >> Cases_on `prefix`
      >> fs[]
      >> metis_tac[])
  >> strip_tac
  >> fs[source_listrel1_def]
  >- (map_every qexists_tac [`[]`, `x`, `y`, `ys`] >> simp[])
  >> map_every qexists_tac [`y::prefix`, `left`, `right`, `suffix`]
  >> simp[]
QED

(* src/HOL/List.thy:7829 [Cons_listrel1E1] and :7836 [Cons_listrel1E2],
   both declared [elim!]: the two case splits the equivalence above
   supports when only one side is known to be a cons. *)
Theorem source_Cons_listrel1E1:
  !relation x xs ys conclusion.
    source_listrel1 relation (x::xs) ys ==>
    (!y. ys = y::xs ==> relation x y ==> conclusion) ==>
    (!zs. ys = x::zs ==> source_listrel1 relation xs zs ==> conclusion) ==>
    conclusion
Proof
  rpt gen_tac
  >> Cases_on `ys`
  >> fs[source_not_listrel1_Nil, source_Cons_listrel1_Cons]
  >> rpt strip_tac
  >> fs[]
  >> metis_tac[]
QED

Theorem source_Cons_listrel1E2:
  !relation xs y ys conclusion.
    source_listrel1 relation xs (y::ys) ==>
    (!x. xs = x::ys ==> relation x y ==> conclusion) ==>
    (!zs. xs = y::zs ==> source_listrel1 relation zs ys ==> conclusion) ==>
    conclusion
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >> fs[source_not_Nil_listrel1, source_Cons_listrel1_Cons]
  >> rpt strip_tac
  >> fs[]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7111 @ f7e02b7e: [primrec lexn], the
   lexicographic order on lists of one given length, read as a relation:
   a pair in [map_prod (%(x, xs). x#xs) (%(x, xs). x#xs) ` (r <*lex*>
   lexn r n)] is two conses whose heads and tails are related by the
   pair order. *)
Definition source_lexn_def:
  (source_lexn relation 0 (xs : 'a list) ys <=> F) /\
  (source_lexn relation (SUC n) xs ys <=>
     (?x xs' y ys'.
        xs = x::xs' /\ ys = y::ys' /\
        pair$LEX relation (source_lexn relation n) (x, xs') (y, ys')) /\
     LENGTH xs = SUC n /\ LENGTH ys = SUC n)
End

(* List.thy:7149 [lexn_conv]. *)
Theorem source_lexn_conv:
  !relation n xs ys.
    source_lexn relation n xs ys <=>
    LENGTH xs = n /\ LENGTH ys = n /\
    ?prefix left right xs' ys'.
      xs = prefix ++ (left::xs') /\
      ys = prefix ++ (right::ys') /\
      relation left right
Proof
  gen_tac
  >> Induct
  >- (rw[source_lexn_def]
      >> spose_not_then strip_assume_tac
      >> fs[])
  >> rw[source_lexn_def, pairTheory.LEX_DEF]
  >> eq_tac
  >- (rw[]
      >- (map_every qexists_tac [`[]`, `x`, `y`, `xs'`, `ys'`] >> simp[])
      >> map_every qexists_tac [`x::prefix`, `left`, `right`, `xs''`, `ys''`]
      >> simp[])
  >> rw[]
  >> Cases_on `prefix`
  >- simp[]
  >> fs[]
  >> metis_tac[]
QED

(* List.thy:7117: [lex r = (UN n. lexn r n)], the equal-length
   lexicographic order.  [lenlex] is shortlex, and [lexord] is the
   prefix-aware lexicographic order. *)
Definition source_lex_def:
  source_lex relation xs ys <=> ?n. source_lexn relation n xs ys
End

(* List.thy:7247 [lex_conv]. *)
Theorem source_lex_conv:
  !relation xs ys.
    source_lex relation xs ys <=>
    LENGTH xs = LENGTH ys /\
    ?prefix left right xs' ys'.
      xs = prefix ++ (left::xs') /\
      ys = prefix ++ (right::ys') /\
      relation left right
Proof
  rw[source_lex_def, source_lexn_conv]
  >> metis_tac[]
QED

(* The same order as HOL4's library states it. *)
Theorem source_lex_llex:
  !relation xs ys.
    source_lex relation xs ys <=>
    LENGTH xs = LENGTH ys /\ list$LLEX relation xs ys
Proof
  rpt gen_tac
  >> rw[source_lex_conv, listTheory.LLEX_EL_THM]
  >> eq_tac
  >- (rw[]
      >> qexists_tac `LENGTH prefix`
      >> simp[listTheory.EL_APPEND_EQN,
              rich_listTheory.TAKE_APPEND1,
              rich_listTheory.TAKE_LENGTH_APPEND])
  >> rw[]
  >> `n < LENGTH xs` by fs[]
  >> map_every qexists_tac
       [`TAKE n xs`, `EL n xs`, `EL n ys`,
        `DROP (SUC n) xs`, `DROP (SUC n) ys`]
  >> simp[rich_listTheory.TAKE_DROP_SUC]
QED

(* Isabelle/HOL src/HOL/List.thy:7120.  [lenlex] composes there -- two
   lists are compared by their lengths and, at equal length, by [lex]
   -- and every source result about it is proved by unfolding this one
   definition.  Stated as SHORTLEX -- the same order -- the citation
   those proofs name would have nothing to unfold: the length
   comparison would be HOL4's recursion instead. *)
Definition source_lenlex_def:
  source_lenlex relation =
    relation$inv_image
      (pair$LEX (($<) : num -> num -> bool) (source_lex relation))
      (\xs. (LENGTH xs, xs))
End

Definition source_lexord_def:
  source_lexord relation xs ys <=> list$LLEX relation xs ys
End

(* Isabelle/HOL src/HOL/List.thy:7361.  Isabelle introduces [lexord] by
   this comprehension; HOL4 already has the relation as [LLEX], so the
   closed form is a theorem here rather than the definition. *)
Theorem source_lexord_conv:
  !relation xs ys.
    (source_lexord relation xs ys <=>
     (?item rest. ys = xs ++ item::rest) \/
     (?prefix left right xs' ys'.
        relation left right /\
        xs = prefix ++ left::xs' /\
        ys = prefix ++ right::ys'))
Proof
  simp[source_lexord_def]
  >> gen_tac
  >> Induct
  >- (Cases >> rw[listTheory.LLEX_def] >> metis_tac[listTheory.APPEND])
  >> rpt gen_tac
  >> Cases_on `ys`
  >> rw[listTheory.LLEX_def, listTheory.APPEND_EQ_CONS]
  >> metis_tac[listTheory.APPEND, listTheory.CONS_11]
QED

(* Isabelle/HOL src/HOL/List.thy:7478, by Rene Thiemann.  Transitivity
   is required only at the elements of [xs].  The form with a global
   [transitive] premise is the corpus goal at line 7508. *)
Theorem source_lexord_partial_trans:
  !relation xs ys zs.
    (!x y z. MEM x xs /\ relation x y /\ relation y z ==> relation x z) ==>
    source_lexord relation xs ys ==>
    source_lexord relation ys zs ==>
    source_lexord relation xs zs
Proof
  simp[source_lexord_def]
  >> gen_tac
  >> Induct
  >- (rw[]
      >> Cases_on `ys`
      >> Cases_on `zs`
      >> fs[listTheory.LLEX_def])
  >> rpt gen_tac
  >> Cases_on `ys`
  >> Cases_on `zs`
  >> rw[listTheory.LLEX_def]
  >> gvs[]
  >> metis_tac[listTheory.MEM]
QED

(* Isabelle/HOL src/HOL/List.thy:7612, by Andreas Lochbihler.  The
   predicate form of the lexicographic order, defined inductively; the
   equations below are Isabelle's [lexordp_simps], which it marks [simp].
   Where the set form compares equal heads with [x = y], this one asks
   [~relation y x]; the two agree only in the linear order this is
   stated in, so results relating the two carry that premise. *)
Definition source_lexordp_def:
  (source_lexordp relation [] ys <=> ys <> []) /\
  (source_lexordp relation (x::xs) [] <=> F) /\
  (source_lexordp relation (x::xs) (y::ys) <=>
     relation x y \/ (~relation y x /\ source_lexordp relation xs ys))
End

(* Isabelle/HOL src/HOL/List.thy:7627.  The reflexive closure, likewise
   inductive rather than [xs = ys \/ source_lexordp relation xs ys]. *)
Definition source_lexordp_eq_def:
  (source_lexordp_eq relation [] ys <=> T) /\
  (source_lexordp_eq relation (x::xs) [] <=> F) /\
  (source_lexordp_eq relation (x::xs) (y::ys) <=>
     relation x y \/ (~relation y x /\ source_lexordp_eq relation xs ys))
End

(* Isabelle/HOL src/HOL/List.thy:7703.  The closed form of the predicate
   order.  Isabelle proves it inside [context linorder]; the premise here
   is what that context supplies. *)
Theorem source_lexordp_iff:
  !relation xs ys.
    relation$StrongLinearOrder relation ==>
    (source_lexordp relation xs ys <=>
     (?item rest. ys = xs ++ item::rest) \/
     (?prefix left right xs' ys'.
        relation left right /\
        xs = prefix ++ left::xs' /\
        ys = prefix ++ right::ys'))
Proof
  rpt gen_tac
  >> strip_tac
  >> `!x y. ~relation x y /\ ~relation y x <=> x = y`
       by (fs[relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
              relationTheory.irreflexive_def, relationTheory.trichotomous]
           >> metis_tac[])
  >> qid_spec_tac `ys`
  >> Induct_on `xs`
  >- (Cases >> rw[source_lexordp_def] >> metis_tac[listTheory.APPEND])
  >> rpt gen_tac
  >> Cases_on `ys`
  >> rw[source_lexordp_def, listTheory.APPEND_EQ_CONS]
  >> metis_tac[listTheory.APPEND, listTheory.CONS_11]
QED

(* Isabelle/HOL src/HOL/List.thy:7644.  No order is needed: the equal-heads
   clause of [source_lexordp_eq] holds whatever [relation] does at [x]. *)
Theorem source_lexordp_eq_refl:
  !relation xs. source_lexordp_eq relation xs xs
Proof
  gen_tac >> Induct >> rw[source_lexordp_eq_def]
QED

(* Isabelle/HOL src/HOL/List.thy:7775. *)
Theorem source_lexordp_eq_antisym:
  !relation xs ys.
    relation$StrongLinearOrder relation ==>
    source_lexordp_eq relation xs ys ==>
    source_lexordp_eq relation ys xs ==>
    xs = ys
Proof
  rpt gen_tac
  >> strip_tac
  >> `(!x y. ~relation x y /\ ~relation y x <=> x = y) /\
      (!x y. relation x y ==> ~relation y x)`
       by (fs[relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
              relationTheory.irreflexive_def, relationTheory.trichotomous,
              relationTheory.transitive_def]
           >> metis_tac[])
  >> qid_spec_tac `ys`
  >> Induct_on `xs`
  >- (Cases >> rw[source_lexordp_eq_def])
  >> rpt gen_tac
  >> Cases_on `ys`
  >> rw[source_lexordp_eq_def]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7740. *)
Theorem source_lexordp_conv_lexordp_eq:
  !relation xs ys.
    relation$StrongLinearOrder relation ==>
    (source_lexordp relation xs ys <=>
     source_lexordp_eq relation xs ys /\
     ~source_lexordp_eq relation ys xs)
Proof
  rpt gen_tac
  >> strip_tac
  >> `(!x y. ~relation x y /\ ~relation y x <=> x = y) /\
      (!x y. relation x y ==> ~relation y x)`
       by (fs[relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
              relationTheory.irreflexive_def, relationTheory.trichotomous,
              relationTheory.transitive_def]
           >> metis_tac[])
  >> qid_spec_tac `ys`
  >> Induct_on `xs`
  >- (Cases >> rw[source_lexordp_def, source_lexordp_eq_def])
  >> rpt gen_tac
  >> Cases_on `ys`
  >> rw[source_lexordp_def, source_lexordp_eq_def]
  >> metis_tac[]
QED

Theorem source_shortlex_equal_length:
  !relation xs ys.
    LENGTH xs = LENGTH ys ==>
    (list$SHORTLEX relation xs ys <=> list$LLEX relation xs ys)
Proof
  gen_tac
  >> Induct
  >> Cases_on `ys`
  >> simp[listTheory.SHORTLEX_def, listTheory.LLEX_def]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7283, 7286, 7289 and 7351.  Everything
   Isabelle's ambient context carries about [lex]: two [iff] rules, a
   [simp] rule taking a pair of conses apart, and the irreflexive
   reading.  HOL4 has no equal-length lexicographic order for them to
   be stated about, so they are stated here, as [source_wf_lex] is. *)
Theorem source_Nil_notin_lex:
  !relation ys. ~source_lex relation [] ys
Proof
  rpt gen_tac
  >> Cases_on `ys`
  >> simp[source_lex_llex]
QED

Theorem source_Nil2_notin_lex:
  !relation xs. ~source_lex relation xs []
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >> simp[source_lex_llex]
QED

Theorem source_Cons_in_lex:
  !relation left lefts right rights.
    source_lex relation (left::lefts) (right::rights) <=>
    (relation left right /\ LENGTH lefts = LENGTH rights) \/
    (left = right /\ source_lex relation lefts rights)
Proof
  rw[source_lex_llex]
  >> metis_tac[]
QED

Theorem source_lexl_not_refl:
  !relation xs.
    relation$irreflexive relation ==> ~source_lex relation xs xs
Proof
  rpt gen_tac
  >> strip_tac
  >> simp[source_lex_llex]
  >> Induct_on `xs`
  >> fs[relationTheory.irreflexive_def, listTheory.LLEX_THM]
QED

(* Isabelle/HOL src/HOL/List.thy:7139 [wf_lex], a safe introduction
   there.  HOL4 has no equal-length lexicographic order of its own to
   carry the rule, so the translation states it about [source_lex];
   SHORTLEX is the same order once the lengths agree. *)
Theorem source_wf_lex:
  !relation.
    relation$WF relation ==> relation$WF (source_lex relation)
Proof
  rpt strip_tac
  >> irule relationTheory.WF_SUBSET
  >> qexists_tac `list$SHORTLEX relation`
  >> simp[listTheory.WF_SHORTLEX, source_lex_llex]
  >> metis_tac[source_shortlex_equal_length]
QED

Theorem source_lenlex_conv:
  !relation xs ys.
    source_lenlex relation xs ys <=>
    LENGTH xs < LENGTH ys \/
    (LENGTH xs = LENGTH ys /\ source_lex relation xs ys)
Proof
  simp[source_lenlex_def, relationTheory.inv_image_def,
       pairTheory.LEX_DEF_THM]
QED

(* Isabelle/HOL src/HOL/List.thy:7242 [lex_transI], which carries no
   attribute there: it is what [lenlex_transI] below is proved from. *)
Theorem source_lex_transI:
  !relation.
    relation$transitive relation ==>
    relation$transitive (source_lex relation)
Proof
  rpt strip_tac
  >> `relation$transitive (list$LLEX relation)` by
       simp[listTheory.LLEX_transitive]
  >> fs[relationTheory.transitive_def, source_lex_llex]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7253 [wf_lenlex], a safe introduction
   there, and :7279 [lenlex_transI], an unsafe one. *)
Theorem source_wf_lenlex:
  !relation.
    relation$WF relation ==> relation$WF (source_lenlex relation)
Proof
  rpt strip_tac
  >> simp[source_lenlex_def]
  >> irule relationTheory.WF_inv_image
  >> irule pairTheory.WF_LEX
  >> simp[prim_recTheory.WF_LESS, source_wf_lex]
QED

Theorem source_lenlex_transI:
  !relation.
    relation$transitive relation ==>
    relation$transitive (source_lenlex relation)
Proof
  rpt strip_tac
  >> simp[source_lenlex_def]
  >> irule relationTheory.transitive_inv_image
  >> irule pairTheory.transitive_LEX
  >> simp[source_lex_transI, relationTheory.transitive_def]
QED

(* Isabelle/HOL src/HOL/List.thy:7300 and :7301, both simp. *)
Theorem source_Nil_lenlex_iff1:
  !relation xs. source_lenlex relation [] xs <=> xs <> []
Proof
  rpt gen_tac
  >> Cases_on `xs`
  >> simp[source_lenlex_conv, source_Nil_notin_lex]
QED

Theorem source_Nil_lenlex_iff2:
  !relation xs. ~source_lenlex relation xs []
Proof
  simp[source_lenlex_conv, source_Nil2_notin_lex]
QED

Definition source_asym_def:
  source_asym relation <=>
    !left right. relation left right ==> ~relation right left
End

(* Isabelle/HOL src/HOL/Relation.thy:1677 [asym_inv_image],
   src/HOL/Wellfounded.thy:987 [asym_less_than] and
   src/HOL/List.thy:7567 [asym_lex] -- the three facts the source
   proves [asym_lenlex] from, none of them attributed there -- and
   src/HOL/Wellfounded.thy:1318 [asym_lex_prod], which is simp and is
   what carries those three across the pair product [lenlex] composes
   over. *)
Theorem source_asym_inv_image:
  !relation function.
    source_asym relation ==>
    source_asym (relation$inv_image relation function)
Proof
  simp[source_asym_def, relationTheory.inv_image_def]
QED

Theorem source_asym_less_than:
  source_asym (($<) : num -> num -> bool)
Proof
  simp[source_asym_def]
QED

Theorem source_asym_lex:
  !relation.
    source_asym relation ==> source_asym (source_lex relation)
Proof
  simp[source_asym_def, source_lex_llex]
  >> gen_tac
  >> strip_tac
  >> Induct_on `left`
  >> Cases_on `right`
  >> simp[listTheory.LLEX_THM]
  >> metis_tac[]
QED

Theorem source_asym_lex_prod:
  !left right.
    source_asym left ==> source_asym right ==>
    source_asym (pair$LEX left right)
Proof
  simp[source_asym_def, pairTheory.FORALL_PROD, pairTheory.LEX_DEF_THM]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7385.  Unconditional: reflexivity of
   [relation] somewhere in the prefix is a disjunct, not a premise.  The
   form that assumes irreflexivity is the corpus goal at line 7387. *)
Theorem source_lexord_same_prefix_iff:
  !relation prefix xs ys.
    (source_lexord relation (prefix ++ xs) (prefix ++ ys) <=>
     (?item. MEM item prefix /\ relation item item) \/
     source_lexord relation xs ys)
Proof
  simp[source_lexord_def]
  >> gen_tac
  >> Induct
  >> rw[listTheory.LLEX_def]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7474.  Pointwise: no list is below
   itself when no element is.  That [source_lexord] preserves
   irreflexivity is the corpus goal at line 7537. *)
Theorem source_lexord_irreflexive:
  !relation xs.
    (!x. ~relation x x) ==> ~source_lexord relation xs xs
Proof
  simp[source_lexord_def]
  >> gen_tac
  >> Induct
  >> rw[listTheory.LLEX_def]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7769.  The source composes: a list of
   measure functions is read off a value and the readings are compared
   by [lex less_than], so what settles the well-foundedness of
   [measures] is the ambient [wf_inv_image], [wf_lex] and
   [wf_less_than], each stated about one of the three constants. *)
Definition source_measures_def:
  source_measures (functions : ('a -> num) list) =
    relation$inv_image (source_lex (($<) : num -> num -> bool))
      (\value. MAP (\function. function value) functions)
End

(* Isabelle/HOL src/HOL/List.thy:7775 [in_measures], declared simp:
   the recursion clauses are a consequence of the composite and not
   the definition. *)
Theorem source_in_measures:
  (!left right. ~source_measures [] left right) /\
  (!function functions left right.
     source_measures (function::functions) left right <=>
     function left < function right \/
     (function left = function right /\
      source_measures functions left right))
Proof
  simp[source_measures_def, relationTheory.inv_image_def,
       source_lex_llex, listTheory.LLEX_THM]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/List.thy:7954-8275. *)
Definition source_rel_image_def:
  source_rel_image relation domain =
    {right | ?left. left IN domain /\ relation left right}
End

(* Isabelle/HOL src/HOL/Relation.thy:1572 [Image_singleton_iff],
   declared [iff]: the simpset takes a relational image of a singleton
   apart without being told, though [Image] itself stays folded. *)
Theorem source_rel_image_singleton:
  !relation left right.
    right IN source_rel_image relation {left} <=> relation left right
Proof
  simp[source_rel_image_def]
QED

Definition source_set_Cons_def:
  source_set_Cons heads tails =
    {result |
       ?head tail.
         head IN heads /\ tail IN tails /\ result = head::tail}
End

Definition source_superset_def:
  source_superset xs ys <=>
    LIST_TO_SET ys SUBSET LIST_TO_SET xs
End

(* Isabelle/HOL src/HOL/Relation.thy, [refl_on_def].  It carries no
   range condition; [equiv] states [r SUBSET A * A] as a conjunct of
   its own. *)
Definition source_refl_on_def:
  source_refl_on domain relation <=>
    !value. value IN domain ==> relation value value
End

(* Isabelle/HOL src/HOL/Relation.thy:456, [sym_def].  Isabelle states
   symmetry as an implication where HOL4's [symmetric_def] states it as
   an equivalence.  The two predicates agree, but a method that rewrites
   with the equivalence gets a goal whose two sides are one statement
   under two spellings, and no simplifier reads one side of an
   equivalence as context for the other; an implication hands its
   antecedent to its consequent, which both do.  So the citation is
   rendered as the source states it rather than as HOL4 defines the
   predicate. *)
Theorem source_sym_def:
  !relation.
    relation$symmetric relation <=>
    !left right. relation left right ==> relation right left
Proof
  simp[relationTheory.symmetric_def]
  >> metis_tac[]
QED

(* Isabelle/HOL src/HOL/Equiv_Relations.thy, [equiv_def]. *)
Definition source_equiv_def:
  source_equiv domain relation <=>
    (!left right.
       relation left right ==>
       left IN domain /\ right IN domain) /\
    source_refl_on domain relation /\
    relation$symmetric relation /\
    relation$transitive relation
End

Definition source_lists_def:
  source_lists domain =
    {xs | EVERY (\value. value IN domain) xs}
End

(* Isabelle introduces [lists] as an inductive set and declares what its
   simpset and claset carry about it separately from the definition,
   which stays folded: the clauses below are those declarations, stated
   over the translation's encoding. *)

(* src/HOL/List.thy:6861, [lists.Nil], declared [intro!, simp]. *)
Theorem source_lists_Nil:
  !domain. [] IN source_lists domain
Proof
  simp[source_lists_def]
QED

(* src/HOL/List.thy:6948, [Cons_in_lists_iff], declared [simp]; its two
   halves are src/HOL/List.thy:6918 [lists.Cons], declared [intro!], and
   src/HOL/List.thy:6920 [listsE], declared [elim!]. *)
Theorem source_Cons_in_lists_iff:
  !item items domain.
    item::items IN source_lists domain <=>
    item IN domain /\ items IN source_lists domain
Proof
  simp[source_lists_def] >> metis_tac[]
QED

(* src/HOL/List.thy:6954, [append_in_lists_conv], declared [iff]. *)
Theorem source_append_in_lists_conv:
  !left right domain.
    left ++ right IN source_lists domain <=>
    left IN source_lists domain /\ right IN source_lists domain
Proof
  simp[source_lists_def] >> metis_tac[]
QED

(* src/HOL/List.thy:6965, [in_listsD], declared [dest!]. *)
Theorem source_in_listsD:
  !domain items.
    items IN source_lists domain ==>
    !item. MEM item items ==> item IN domain
Proof
  simp[source_lists_def, listTheory.EVERY_MEM]
QED

(* src/HOL/List.thy:6970, [in_listsI], declared [intro!]. *)
Theorem source_in_listsI:
  !domain items.
    (!item. MEM item items ==> item IN domain) ==>
    items IN source_lists domain
Proof
  simp[source_lists_def, listTheory.EVERY_MEM]
QED

(* src/HOL/List.thy:6946, [lists_Int_eq], declared [simp]. *)
Theorem source_lists_Int_eq:
  !left right.
    source_lists (left INTER right) =
    source_lists left INTER source_lists right
Proof
  simp[source_lists_def, pred_setTheory.EXTENSION,
       listTheory.EVERY_MEM]
  >> metis_tac[]
QED

(* src/HOL/List.thy:6978, [lists_empty], declared [simp]. *)
Theorem source_lists_empty:
  source_lists {} = {[]}
Proof
  simp[source_lists_def, pred_setTheory.EXTENSION]
  >> Cases
  >> simp[]
  >> metis_tac[]
QED

(* src/HOL/List.thy:6981, [lists_UNIV], declared [simp]. *)
Theorem source_lists_UNIV:
  source_lists UNIV = UNIV
Proof
  simp[source_lists_def, pred_setTheory.EXTENSION]
QED

(* src/HOL/Wellfounded.thy:1004 @ f7e02b7e, [acc], an inductive set:
   the accessible part of a relation.  [relationTheory.WFP] is the same
   notion as a predicate -- both read as "every predecessor is
   accessible" -- so the set is WFP's.  The source's [acc r] is a
   constant its simplifier leaves in place, and its lemmas are about
   membership in it, so it is a constant here too: spelt as the set
   former, a membership in it would be reduced to WFP's predicate, where
   the source keeps [x : acc r]. *)
Definition source_acc_def:
  source_acc relation = {value | relation$WFP relation value}
End

(* Wellfounded.thy:1127 [wf_iff_acc], attributed to no set: HOL4's
   [WF_EQ_WFP] over that set. *)
Theorem source_wf_iff_acc:
  !relation. relation$WF relation <=> !value. value IN source_acc relation
Proof
  simp[source_acc_def, relationTheory.WF_EQ_WFP]
QED

(* Isabelle/HOL src/HOL/List.thy:7831, "Accessible part and
   wellfoundedness".  The three results below are stated in the source
   over its [lists] set, and the pointwise [source_lists] is that set. *)

(* src/HOL/List.thy:7890 [Cons_acc_listrel1I], declared [intro!]. *)
Theorem source_Cons_acc_listrel1I:
  !relation item items.
    item IN source_acc relation ==>
    items IN source_acc (source_listrel1 relation) ==>
    item::items IN source_acc (source_listrel1 relation)
Proof
  simp[source_acc_def]
  >> gen_tac
  >> `!item.
        relation$WFP relation item ==>
        !items.
          relation$WFP (source_listrel1 relation) items ==>
          relation$WFP (source_listrel1 relation) (item::items)`
       suffices_by metis_tac[]
  >> ho_match_mp_tac relationTheory.WFP_INDUCT
  >> rpt strip_tac
  >> qpat_x_assum `relation$WFP (source_listrel1 relation) items` mp_tac
  >> qid_spec_tac `items`
  >> ho_match_mp_tac relationTheory.WFP_STRONG_INDUCT
  >> rpt strip_tac
  >> irule relationTheory.WFP_RULES
  >> rpt strip_tac
  >> rename1 `source_listrel1 relation candidate (item::_)`
  >> Cases_on `candidate`
  >> fs[source_not_Nil_listrel1, source_Cons_listrel1_Cons]
  >> metis_tac[]
QED

(* src/HOL/List.thy:7902 [lists_accD], attributed to no set. *)
Theorem source_lists_accD:
  !relation items.
    items IN source_lists (source_acc relation) ==>
    items IN source_acc (source_listrel1 relation)
Proof
  gen_tac
  >> Induct
  >- (strip_tac
      >> simp[source_acc_def]
      >> irule relationTheory.WFP_RULES
      >> simp[source_not_listrel1_Nil])
  >> rpt strip_tac
  >> fs[source_Cons_in_lists_iff]
  >> irule source_Cons_acc_listrel1I
  >> fs[]
QED

(* src/HOL/List.thy:7913 [lists_accI], attributed to no set.  A
   predecessor of a list under [listrel1] is that list with one member
   replaced by something the relation puts below it, so the induction
   hypothesis reaches every member. *)
Theorem source_lists_accI_lists:
  !relation items.
    items IN source_acc (source_listrel1 relation) ==>
    items IN source_lists (source_acc relation)
Proof
  simp[source_acc_def]
  >> gen_tac
  >> ho_match_mp_tac relationTheory.WFP_INDUCT
  >> rpt strip_tac
  >> simp[source_lists_def, listTheory.EVERY_MEM]
  >> rpt strip_tac
  >> irule relationTheory.WFP_RULES
  >> rpt strip_tac
  >> rename1 `relation lower element`
  >> rename1 `MEM element collection`
  >> `?prefix suffix. collection = prefix ++ element::suffix`
       by metis_tac[listTheory.MEM_SPLIT]
  >> `source_listrel1 relation (prefix ++ lower::suffix) collection`
       by (simp[source_listrel1_def] >> metis_tac[])
  >> first_x_assum drule
  >> simp[source_lists_def, listTheory.EVERY_MEM]
  >> disch_then (qspec_then `lower` mp_tac)
  >> simp[]
QED

(* [lists_accI] resolved through :6892 [Cons_in_lists_iff], which is
   how src/HOL/List.thy:7922 [wf_listrel1_iff] cites it: read at a cons,
   it says the head of an accessible list is itself accessible. *)
Theorem source_lists_accI:
  !relation item items.
    item::items IN source_acc (source_listrel1 relation) ==>
    item IN source_acc relation
Proof
  rpt strip_tac
  >> drule source_lists_accI_lists
  >> simp[source_Cons_in_lists_iff]
QED

(* src/HOL/List.thy:7961 @ f7e02b7e: [listrel_subset], [r <= A <*> A ==>
   listrel r <= lists A <*> lists A].  A relation is its curried
   predicate here, and [source_equiv_def] states its [r <= A <*> A]
   pointwise, so both inclusions are stated that way.  The pointwise
   rendering of the conclusion is membership: the applied form
   [source_lists carrier xs] is the same term through [IN_DEF] but is not
   the one [source_equiv_def] and [source_LIST_REL_refl_on] spell, so no
   goal stated in this theory's own vocabulary ever met it. *)
Theorem source_listrel_subset:
  !carrier relation xs ys.
    (!left right.
       relation left right ==>
       left IN carrier /\ right IN carrier) ==>
    LIST_REL relation xs ys ==>
    xs IN source_lists carrier /\ ys IN source_lists carrier
Proof
  simp[source_lists_def, listTheory.LIST_REL_EL_EQN,
       listTheory.EVERY_EL]
  >> metis_tac[]
QED

Theorem source_LIST_REL_refl_on:
  !carrier relation xs.
    (!value. value IN carrier ==> relation value value) ==>
    xs IN source_lists carrier ==>
    LIST_REL relation xs xs
Proof
  rpt gen_tac
  >> strip_tac
  >> Induct_on `xs`
  >> simp[source_lists_def]
QED

Theorem source_LIST_REL_refl_on_preserve:
  !carrier relation.
    source_refl_on carrier relation ==>
    source_refl_on (source_lists carrier) (LIST_REL relation)
Proof
  simp[source_refl_on_def]
  >> rpt strip_tac
  >> irule source_LIST_REL_refl_on
  >> qexists_tac `carrier`
  >> fs[source_lists_def]
QED

(* Isabelle cites [listrel_refl_on] at [UNIV] with its premise already
   discharged by [refl_rtrancl].  An instance reached that way is its
   own citation, so it is stated as its own theorem rather than left to
   be recombined: the carrier the instantiation fixes occurs in neither
   side of the conclusion, so nothing in a goal determines it. *)
Theorem source_LIST_REL_rtrancl_refl_on:
  !relation.
    source_refl_on (source_lists UNIV)
      (LIST_REL (relation$RTC relation))
Proof
  gen_tac
  >> irule source_LIST_REL_refl_on_preserve
  >> simp[source_refl_on_def, relationTheory.RTC_REFL]
QED

Theorem source_LIST_REL_symmetric:
  !relation.
    relation$symmetric relation ==>
    relation$symmetric (LIST_REL relation)
Proof
  simp[relationTheory.symmetric_def]
  >> metis_tac[listTheory.LIST_REL_sym]
QED

Theorem source_LIST_REL_transitive:
  !relation.
    relation$transitive relation ==>
    relation$transitive (LIST_REL relation)
Proof
  simp[relationTheory.transitive_def]
  >> metis_tac[listTheory.LIST_REL_trans_same]
QED

(* src/HOL/BNF_Def.thy:27 @ f7e02b7e: [rel_fun_def], the relator
   itself, as the source defines it; HOL4's is transfer's [===>]. *)
Theorem source_rel_fun_def:
  !left right.
    (left ===> right) =
    (\function function'.
       !x y. left x y ==> right (function x) (function' y))
Proof
  simp[FUN_EQ_THM, transferTheory.FUN_REL_def]
QED

(* src/HOL/BNF_Def.thy:50 @ f7e02b7e: [rel_set_def], the relator
   itself. *)
Theorem source_rel_set_def:
  !relation.
    list$SET_REL relation =
    (\left right.
       (!x. x IN left ==> ?y. y IN right /\ relation x y) /\
       (!y. y IN right ==> ?x. x IN left /\ relation x y))
Proof
  simp[FUN_EQ_THM, listTheory.SET_REL_THM]
QED

(* Isabelle/HOL src/HOL/List.thy:8709-8711. *)
Theorem source_finite_wf_acyclic:
  !pairs : ('a # 'a) set.
    FINITE pairs ==>
    (relation$WF (set_relation$reln_to_rel pairs) <=>
     set_relation$acyclic pairs)
Proof
  rpt strip_tac
  >> eq_tac
  >- metis_tac[set_relationTheory.WF_acyclic]
  >> strip_tac
  >> irule set_relationTheory.acyclic_WF
  >> conj_tac
  >- simp[]
  >> qexists_tac `IMAGE FST pairs UNION IMAGE SND pairs`
  >> simp[set_relationTheory.domain_def,
          set_relationTheory.range_def,
          pred_setTheory.SUBSET_DEF]
  >> conj_tac
  >- (rpt strip_tac
      >> disj1_tac
      >> qexists_tac `(x,y)`
      >> simp[])
  >> rpt strip_tac
  >> disj2_tac
  >> qexists_tac `(x',x)`
  >> simp[]
QED

(* Isabelle/HOL src/HOL/List.thy:7052-7055. *)
Definition source_trans_list_step_def:
  source_trans_list_step pairs =
    FLAT
      (MAP
        (\left.
           MAP (\right. (FST left, SND right))
             (FILTER (\right. SND left = FST right) pairs))
        pairs)
End

(* Isabelle/HOL src/HOL/List.thy:313-318.  The source introduces
   [shuffles] by a [function] and proves its termination in the same
   block, so these three equations are what its simpset carries. *)
Definition source_shuffles_def:
  (source_shuffles [] ys = {ys}) /\
  (source_shuffles (left::xs) [] = {left::xs}) /\
  (source_shuffles (left::xs) (right::ys) =
     IMAGE (CONS left) (source_shuffles xs (right::ys)) UNION
     IMAGE (CONS right) (source_shuffles (left::xs) ys))
Termination
  WF_REL_TAC `measure (\(xs,ys). LENGTH xs + LENGTH ys)`
  >> simp[]
End

(* src/HOL/List.thy:315, the second of those equations.  The source
   states it at a list variable, and HOL4 takes the rows apart to make
   them disjoint, so the equation it keeps is the cons case and the
   variable case is a consequence. *)
Theorem source_shuffles_nil_right:
  !xs. source_shuffles xs [] = {xs}
Proof
  Cases >> simp[source_shuffles_def]
QED

(* Isabelle/HOL src/HOL/List.thy:5415-5480. *)
Definition source_subseqs_def:
  (source_subseqs ([] : 'a list) = [[]]) /\
  (source_subseqs (head::tail) =
     source_subseqs tail ++
     MAP (CONS head) (source_subseqs tail))
End

Theorem source_subseqs_member_subset:
  !xs ys.
    MEM ys (source_subseqs xs) ==>
    LIST_TO_SET ys SUBSET LIST_TO_SET xs
Proof
  Induct
  >> simp[source_subseqs_def, pred_setTheory.SUBSET_DEF,
          listTheory.MEM_MAP]
  >> rpt strip_tac
  >> Cases_on `ys`
  >> fs[]
  >> first_x_assum drule
  >> simp[pred_setTheory.SUBSET_DEF]
  >> metis_tac[]
QED

Theorem source_subset_subseqs:
  !xs subset.
    subset SUBSET LIST_TO_SET xs ==>
    subset IN IMAGE LIST_TO_SET (LIST_TO_SET (source_subseqs xs))
Proof
  Induct
  >- simp[source_subseqs_def, pred_setTheory.SUBSET_EMPTY]
  >> rpt strip_tac
  >> Cases_on `h IN subset`
  >- (qpat_x_assum `subset SUBSET LIST_TO_SET (h::xs)`
        mp_tac
      >> simp[pred_setTheory.SUBSET_DEF]
      >> strip_tac
      >> `subset DELETE h SUBSET LIST_TO_SET xs` by
           (rw[pred_setTheory.SUBSET_DEF,
               pred_setTheory.IN_DELETE]
            >> metis_tac[])
      >> qpat_x_assum
           `!candidate. candidate SUBSET LIST_TO_SET xs ==> _`
           (qspec_then `subset DELETE h` mp_tac)
      >> simp[]
      >> strip_tac
      >> qexists_tac `h::x`
      >> simp[source_subseqs_def, listTheory.MEM_MAP,
              pred_setTheory.EXTENSION]
      >> gen_tac
      >> eq_tac
      >> strip_tac
      >> fs[pred_setTheory.EXTENSION,
            pred_setTheory.IN_DELETE]
      >> metis_tac[])
  >> `subset SUBSET LIST_TO_SET xs` by
       (rw[pred_setTheory.SUBSET_DEF]
        >> fs[pred_setTheory.SUBSET_DEF]
        >> metis_tac[])
  >> first_x_assum drule
  >> simp[source_subseqs_def]
  >> metis_tac[]
QED

Theorem source_subseqs_powset:
  !xs.
    IMAGE LIST_TO_SET (LIST_TO_SET (source_subseqs xs)) =
    POW (LIST_TO_SET xs)
Proof
  rw[pred_setTheory.EXTENSION]
  >> eq_tac
  >- (strip_tac
      >> fs[]
      >> rw[pred_setTheory.IN_POW, pred_setTheory.SUBSET_DEF]
      >> metis_tac[source_subseqs_member_subset,
                   pred_setTheory.SUBSET_DEF])
  >> strip_tac
  >> fs[pred_setTheory.IN_POW]
  >> drule source_subset_subseqs
  >> simp[pred_setTheory.IN_IMAGE]
  >> metis_tac[pred_setTheory.EXTENSION]
QED

Theorem source_length_subseqs:
  !xs. LENGTH (source_subseqs xs) = 2 EXP LENGTH xs
Proof
  Induct
  >> simp[source_subseqs_def, arithmeticTheory.EXP]
QED

Definition source_upto_aux_def:
  source_upto_aux i j js = source_upto i j ++ js
End

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/Product_Type.thy:135-147.  HOL4 deliberately has no global
   order instance for unit; these operations are the benchmark-local
   interpretation of that source instance. *)
Definition source_unit_le_def:
  source_unit_le (_ : unit) (_ : unit) = T
End

Definition source_unit_lt_def:
  source_unit_lt (_ : unit) (_ : unit) = F
End

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/Set.thy:456-473 and 967-975.  Isabelle's [=simp=>]
   connective has ordinary implication as its logical content.  Its
   operational congruence role is represented by invocation-local Cong
   recipe arguments, not by an additional Boolean connective. *)
Definition source_ball_def:
  source_ball (set : 'a set) predicate =
    !x. x IN set ==> predicate x
End

Definition source_bex_def:
  source_bex (set : 'a set) predicate =
    ?x. x IN set /\ predicate x
End

Definition source_image_alias_def:
  source_image (function : 'a -> 'b) set = IMAGE function set
End

(* Isabelle/HOL src/HOL/Set.thy:883 @ f7e02b7e: [image_def], at the
   translation's [IMAGE].  Isabelle's image definition exposes the
   bounded-domain premise before the value equality. *)
Theorem source_image_def:
  !function set.
    IMAGE function set =
    (\value. ?argument. argument IN set /\ value = function argument)
Proof
  simp[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
       boolTheory.CONJ_COMM]
QED

(* src/HOL/Set.thy:733 @ f7e02b7e: [insert_def], whose
   [{x. x = a}] is the predicate itself, as the translation reads
   [Collect]. *)
Theorem source_insert_def:
  !item rest. item INSERT rest = (\x. x = item) UNION rest
Proof
  rw[pred_setTheory.EXTENSION, pred_setTheory.IN_ABS]
QED

(* src/HOL/Set.thy:785 @ f7e02b7e: [subset_insert_iff]. *)
Theorem source_subset_insert_iff:
  !A x B.
    A SUBSET x INSERT B <=>
    if x IN A then A DIFF {x} SUBSET B else A SUBSET B
Proof
  rpt gen_tac
  >> Cases_on `x IN A`
  >> rw[pred_setTheory.SUBSET_DEF]
  >> metis_tac[]
QED

(* src/HOL/Set.thy:1297 @ f7e02b7e: [disjoint_iff]. *)
Theorem source_disjoint_iff:
  !A B. A INTER B = {} <=> !x. x IN A ==> x NOTIN B
Proof
  rw[pred_setTheory.EXTENSION]
  >> metis_tac[]
QED

(* src/HOL/Lattices.thy:686 @ f7e02b7e: [fun_Compl_def], the complement
   of a function into a boolean algebra, taken at [bool], whose
   complement is [Not] (Boolean_Algebras.thy:410). *)
Definition source_fun_Compl_def:
  source_fun_Compl (predicate : 'a -> bool) = \x. ~predicate x
End

(* src/HOL/Lattices.thy:688 @ f7e02b7e [uminus_apply], declared simp:
   [(- A) x = - (A x)], whose complement at [bool] is [Not]. *)
Theorem source_uminus_apply:
  !predicate x. source_fun_Compl predicate x = ~predicate x
Proof
  rw[source_fun_Compl_def]
QED

(* src/HOL/Set.thy:136 @ f7e02b7e: [uminus_set_def], [- A] being
   [Collect (- (\x. member x A))]; [Collect] is the identity on the
   translation's sets. *)
Theorem source_uminus_set_def:
  !set. COMPL set = source_fun_Compl (\x. x IN set)
Proof
  rw[pred_setTheory.EXTENSION, source_fun_Compl_def, pred_setTheory.IN_ABS]
QED

(* src/HOL/Set.thy:1865 @ f7e02b7e: [Set.bind], a plain definition;
   its [Collect] is the predicate itself. *)
Definition source_set_bind_def:
  source_set_bind (set : 'a set) (function : 'a -> 'b set) =
    \x. ?part. part IN IMAGE function set /\ x IN part
End

(* src/HOL/Set.thy:1874 @ f7e02b7e [empty_bind], declared simp. *)
Theorem source_empty_bind:
  !function. source_set_bind {} function = {}
Proof
  rw[source_set_bind_def, pred_setTheory.EXTENSION, pred_setTheory.IN_ABS]
QED

Theorem source_ball_cong_simp:
  !left right predicate predicate'.
    left = right ==>
    (!x. x IN right ==> (predicate x <=> predicate' x)) ==>
    (source_ball left predicate <=> source_ball right predicate')
Proof
  simp[source_ball_def]
QED

Theorem source_bex_cong_simp:
  !left right predicate predicate'.
    left = right ==>
    (!x. x IN right ==> (predicate x <=> predicate' x)) ==>
    (source_bex left predicate <=> source_bex right predicate')
Proof
  rw[source_bex_def]
  >> metis_tac[]
QED

(* src/HOL/Set.thy:968 @ f7e02b7e: image_cong, curried as Isabelle
   states it; pred_set's IMAGE_CONG conjoins the two premises. *)
Theorem source_image_cong:
  !left right function function'.
    left = right ==>
    (!x. x IN right ==> function x = function' x) ==>
    IMAGE function left = IMAGE function' right
Proof
  rw[] >> irule pred_setTheory.IMAGE_CONG >> simp[]
QED

Theorem source_image_cong_simp:
  !left right function function'.
    left = right ==>
    (!x. x IN right ==> function x = function' x) ==>
    source_image function left = source_image function' right
Proof
  rw[source_image_alias_def]
  >> irule pred_setTheory.IMAGE_CONG
  >> simp[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/Set.thy:994-995.  The source type class comm_monoid_add is
   interpreted by HOL4's explicit AbelianMonoid record whose carrier is
   the whole type: a type class constrains a type, and every element of
   the type is in its structure. *)
Definition source_add_image_def:
  source_add_image (g : 'a monoid) set =
    IMAGE (g.op g.id) set
End

(* src/HOL/Groups.thy:293: [comm_monoid_add] is a subclass of
   [monoid_add], whose simp rules (the neutral law [add_0_left] among
   them, through [sublocale add: monoid] at :281) every
   [comm_monoid_add] therefore has. *)
Theorem source_abelian_monoid_is_monoid:
  !g : 'a monoid. AbelianMonoid g ==> Monoid g
Proof
  simp[monoidTheory.AbelianMonoid_def]
QED

Theorem source_image_add_zero:
  !g : 'a monoid.
    AbelianMonoid g /\ g.carrier = UNIV ==>
    !set. source_add_image g set = set
Proof
  rw[source_add_image_def, pred_setTheory.EXTENSION,
     pred_setTheory.IN_IMAGE]
  >> metis_tac[monoidTheory.AbelianMonoid_def,
               monoidTheory.monoid_lid,
               pred_setTheory.IN_UNIV]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/String.thy:24-137 and 366-730.  Isabelle's char is an
   eight-bit datatype.  HOL4's char is the isomorphic subtype of
   naturals below 256, so the source operations stay local to this
   translation boundary. *)
Definition source_bool_num_def:
  source_bool_num bit : num = if bit then 1 else 0
End

Definition source_horner8_def:
  source_horner8 b0 b1 b2 b3 b4 b5 b6 b7 =
    source_bool_num b0 +
    2 * (source_bool_num b1 +
    2 * (source_bool_num b2 +
    2 * (source_bool_num b3 +
    2 * (source_bool_num b4 +
    2 * (source_bool_num b5 +
    2 * (source_bool_num b6 +
    2 * source_bool_num b7))))))
End

Theorem source_horner8_bound:
  !b0 b1 b2 b3 b4 b5 b6 b7.
    source_horner8 b0 b1 b2 b3 b4 b5 b6 b7 < 256
Proof
  rpt Cases
  >> simp[source_horner8_def, source_bool_num_def]
QED

(* src/HOL/String.thy:24 [datatype char], whose constructor [Char]
   is rendered through HOL4's char.  Isabelle's simpset has no equation
   for the constructor; it has the datatype's [char.inject] and
   [char.sel], stated below. *)
Definition source_Char_def:
  source_Char b0 b1 b2 b3 b4 b5 b6 b7 =
    CHR (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7)
End

(* src/HOL/Bit_Operations.thy:426 [bit_nat_def]. *)
Definition source_bit_def:
  source_bit (number : num) index <=> ODD (number DIV 2 ** index)
End

Theorem source_bit_BIT:
  !number index. source_bit number index <=> BIT index number
Proof
  simp[source_bit_def, bitTheory.BIT_def, bitTheory.BITS_THM,
       bitTheory.ODD_MOD2_LEM]
QED

Theorem source_horner8_bits:
  !b0 b1 b2 b3 b4 b5 b6 b7.
    BIT 0 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b0 /\
    BIT 1 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b1 /\
    BIT 2 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b2 /\
    BIT 3 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b3 /\
    BIT 4 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b4 /\
    BIT 5 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b5 /\
    BIT 6 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b6 /\
    BIT 7 (source_horner8 b0 b1 b2 b3 b4 b5 b6 b7) = b7
Proof
  rpt Cases
  >> simp[source_horner8_def, source_bool_num_def, bitTheory.BIT_def,
          bitTheory.BITS_THM]
QED

Theorem source_bool_num_odd:
  !number. source_bool_num (ODD number) = number MOD 2
Proof
  gen_tac
  >> Cases_on `ODD number`
  >> simp[source_bool_num_def]
  >- fs[bitTheory.ODD_MOD2_LEM]
  >> fs[arithmeticTheory.ODD_EVEN, arithmeticTheory.EVEN_MOD2]
QED

Theorem source_mod_double:
  !k number.
    0 < k ==>
    number MOD (2 * k) =
    source_bool_num (ODD number) + 2 * ((number DIV 2) MOD k)
Proof
  rpt strip_tac
  >> `(number DIV 2) MOD k = (number MOD (2 * k)) DIV 2`
       by (irule arithmeticTheory.DIV_MOD_MOD_DIV >> fs[])
  >> `(number MOD (2 * k)) MOD 2 = number MOD 2`
       by (irule arithmeticTheory.MOD_MULT_MOD >> fs[])
  >> REWRITE_TAC [source_bool_num_odd]
  >> qpat_x_assum `_ DIV 2 MOD k = _` SUBST1_TAC
  >> qpat_x_assum `_ MOD 2 = number MOD 2` (SUBST1_TAC o SYM)
  >> CONV_TAC
       (LAND_CONV
          (REWR_CONV
             (CONJUNCT1
                (Q.SPEC `number MOD (2 * k)`
                   (MP (Q.SPEC `2` arithmeticTheory.DIVISION)
                      (DECIDE ``0n < 2``))))))
  >> simp[]
QED

(* The low byte of a number is the Horner sum of its low eight bits. *)
Theorem source_horner8_bit:
  !number.
    number MOD 256 =
    source_horner8
      (source_bit number 0) (source_bit number 1)
      (source_bit number 2) (source_bit number 3)
      (source_bit number 4) (source_bit number 5)
      (source_bit number 6) (source_bit number 7)
Proof
  gen_tac
  >> REWRITE_TAC [source_horner8_def, source_bit_def]
  >> CONV_TAC numLib.REDUCE_CONV
  >> REWRITE_TAC [arithmeticTheory.DIV_1]
  >> REWRITE_TAC
       (map (fn k => REWRITE_RULE []
                       (numLib.REDUCE_RULE (Q.SPEC k source_mod_double)))
            [`128`, `64`, `32`, `16`, `8`, `4`, `2`, `1`])
  >> simp[arithmeticTheory.DIV_DIV_DIV_MULT, arithmeticTheory.MOD_1]
QED

(* src/HOL/String.thy:24: the selectors [digit0] .. [digit7] of
   [datatype char]; [digitN c] is [source_digit N c]. *)
Definition source_digit_def:
  source_digit index character = source_bit (ORD character) index
End

(* src/HOL/String.thy:24 [char.sel], simp. *)
Theorem source_char_sel:
  !b0 b1 b2 b3 b4 b5 b6 b7.
    source_digit 0 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b0 /\
    source_digit 1 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b1 /\
    source_digit 2 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b2 /\
    source_digit 3 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b3 /\
    source_digit 4 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b4 /\
    source_digit 5 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b5 /\
    source_digit 6 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b6 /\
    source_digit 7 (source_Char b0 b1 b2 b3 b4 b5 b6 b7) = b7
Proof
  simp[source_digit_def, source_Char_def, source_bit_BIT,
       stringTheory.ORD_CHR_RWT, source_horner8_bound,
       source_horner8_bits]
QED

(* src/HOL/String.thy:24 [char.inject], simp. *)
Theorem source_char_inject:
  !b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7.
    source_Char b0 b1 b2 b3 b4 b5 b6 b7 =
    source_Char c0 c1 c2 c3 c4 c5 c6 c7 <=>
    b0 = c0 /\ b1 = c1 /\ b2 = c2 /\ b3 = c3 /\
    b4 = c4 /\ b5 = c5 /\ b6 = c6 /\ b7 = c7
Proof
  rpt gen_tac
  >> eq_tac
  >- (strip_tac >> metis_tac[source_char_sel])
  >> rw[]
QED

Definition source_of_char_def:
  source_of_char (character : char) = ORD character
End

(* src/HOL/String.thy:72 @ f7e02b7e: [inj_of_char]. *)
Theorem source_inj_of_char:
  source_inj_on source_of_char UNIV
Proof
  simp[source_inj_on_def, source_of_char_def, stringTheory.ORD_11]
QED

(* src/HOL/String.thy:31 [of_char_def]: [of_char c] is the Horner sum
   of [c]'s eight digits. *)
Theorem source_of_char_digits:
  !character.
    source_of_char character =
    source_horner8
      (source_digit 0 character) (source_digit 1 character)
      (source_digit 2 character) (source_digit 3 character)
      (source_digit 4 character) (source_digit 5 character)
      (source_digit 6 character) (source_digit 7 character)
Proof
  simp[source_of_char_def, source_digit_def, GSYM source_horner8_bit,
       stringTheory.ORD_BOUND, arithmeticTheory.LESS_MOD]
QED

(* src/HOL/String.thy:57 [char_of_def], at nat. *)
Definition source_char_of_def:
  source_char_of number =
    source_Char
      (source_bit number 0) (source_bit number 1)
      (source_bit number 2) (source_bit number 3)
      (source_bit number 4) (source_bit number 5)
      (source_bit number 6) (source_bit number 7)
End

Theorem source_char_of_mod:
  !number. source_char_of number = CHR (number MOD 256)
Proof
  simp[source_char_of_def, source_Char_def, GSYM source_horner8_bit]
QED

Definition source_take_bit_def:
  source_take_bit width number = number MOD (2 ** width)
End

(* src/HOL/Bit_Operations.thy:969 [bit_take_bit_iff], at nat. *)
Theorem source_bit_take_bit_iff:
  !width number index.
    source_bit (source_take_bit width number) index <=>
    index < width /\ source_bit number index
Proof
  REWRITE_TAC [source_bit_BIT, source_take_bit_def]
  >> rpt gen_tac
  >> Cases_on `width`
  >- simp[bitTheory.BIT_ZERO]
  >> REWRITE_TAC [GSYM bitTheory.BITS_ZERO3]
  >> Cases_on `index < SUC n`
  >- (ASM_REWRITE_TAC []
      >> qspecl_then [`index`, `n`, `0`, `number`] mp_tac
           bitTheory.BIT_OF_BITS_THM
      >> simp[])
  >> ASM_REWRITE_TAC []
  >> irule bitTheory.BIT_OF_BITS_THM2
  >> fs[]
QED

Definition source_ascii_of_def:
  source_ascii_of character = CHR (ORD character MOD 128)
End

Theorem source_char_roundtrip:
  !character. source_char_of (source_of_char character) = character
Proof
  simp[source_char_of_mod, source_of_char_def,
       arithmeticTheory.LESS_MOD, stringTheory.ORD_BOUND]
QED

Theorem source_code_roundtrip:
  !number. source_of_char (source_char_of number) = number MOD 256
Proof
  simp[source_char_of_mod, source_of_char_def,
       stringTheory.ORD_CHR_RWT, arithmeticTheory.MOD_LESS]
QED

Theorem source_of_char_eqI:
  !left right.
    source_of_char left = source_of_char right ==> left = right
Proof
  simp[source_of_char_def, stringTheory.ORD_11]
QED

Definition source_of_nat_def:
  source_of_nat number = number
End

Definition source_literal_valid_def:
  source_literal_valid characters =
    EVERY (\character. ORD character < 128) characters
End

val source_literal_tydef = new_type_definition
  ("source_literal",
   prove(``?characters : char list. source_literal_valid characters``,
         qexists_tac `[]` >> simp[source_literal_valid_def]))

val source_literal_bij = define_new_type_bijections
  {ABS = "source_literal_abs", REP = "source_literal_explode",
   name = "source_literal_bij", tyax = source_literal_tydef}

Definition source_literal_implode_def:
  source_literal_implode characters =
    source_literal_abs (MAP source_ascii_of characters)
End

Definition source_literal_empty_def:
  source_literal_empty = source_literal_abs []
End

Definition source_Literal_def:
  source_Literal b0 b1 b2 b3 b4 b5 b6 literal =
    source_literal_abs
      (source_Char b0 b1 b2 b3 b4 b5 b6 F ::
       source_literal_explode literal)
End

Definition source_Literal_prime_def:
  source_Literal_prime = source_Literal
End

Definition source_literal_append_def:
  source_literal_append left right =
    source_literal_abs
      (source_literal_explode left ++ source_literal_explode right)
End

(* src/HOL/Parity.thy:720 [div_mult2_numeral_eq] is stated for every
   euclidean semiring with numerals; its num instance is arithmetic's
   DIV_DIV_DIV_MULT, and this is its int instance.  A numeral is
   positive, which is the premise both state. *)
Theorem source_int_div_bound[local]:
  !r1 r2 (k : int) l.
    0 <= r1 /\ r1 < k /\ 0 <= r2 /\ r2 < l ==>
    0 <= r2 * k + r1 /\ r2 * k + r1 < k * l
Proof
  rpt gen_tac >> strip_tac
  >> `0 < k /\ 0 <= k /\ r2 + 1 <= l` by
       (rpt (qpat_x_assum `_` mp_tac) >> intLib.ARITH_TAC)
  >> `0 <= r2 * k` by metis_tac[integerTheory.INT_LE_MUL]
  >> `r2 * k + r1 < r2 * k + k` by simp[integerTheory.INT_LT_LADD]
  >> `(r2 + 1) * k <= l * k` by
       metis_tac[integerTheory.INT_LE_MONO, integerTheory.INT_MUL_COMM]
  >> `r2 * k + k = (r2 + 1) * k` by simp[integerTheory.INT_RDISTRIB]
  >> conj_tac
  >- metis_tac[integerTheory.INT_LE_ADD]
  >> metis_tac[integerTheory.INT_LTE_TRANS, integerTheory.INT_MUL_COMM]
QED

Theorem source_int_div_ring[local]:
  !a q1 r1 q r2 (k : int) l.
    a = q1 * k + r1 ==> q1 = q * l + r2 ==>
    a = q * (k * l) + (r2 * k + r1)
Proof
  rpt strip_tac >> rw[] >> intLib.INT_RING_TAC
QED

Theorem source_div_mult2_numeral_eq_int:
  !a (k : int) l. 0 < k /\ 0 < l ==> a / k / l = a / (k * l)
Proof
  rpt strip_tac
  >> `k <> 0` by (strip_tac >> fs[])
  >> `l <> 0` by (strip_tac >> fs[])
  >> `0 < k * l` by
       metis_tac[REWRITE_RULE [integerTheory.INT_0] integerTheory.INT_LT_MUL]
  >> CONV_TAC (REWR_CONV EQ_SYM_EQ)
  >> irule integerTheory.INT_DIV_UNIQUE
  >> `~(k * l < 0)` by metis_tac[integerTheory.INT_LT_ANTISYM]
  >> simp[]
  >> qexists_tac `int_mod (int_div a k) l * k + int_mod a k`
  >> `~(k < 0) /\ ~(l < 0)` by metis_tac[integerTheory.INT_LT_ANTISYM]
  >> qspec_then `k` mp_tac integerTheory.INT_DIVISION >> simp[]
  >> disch_then (qspec_then `a` strip_assume_tac)
  >> qspec_then `l` mp_tac integerTheory.INT_DIVISION >> simp[]
  >> disch_then (qspec_then `a / k` strip_assume_tac)
  >> rpt conj_tac
  >- (irule source_int_div_ring >> qexists_tac `a / k` >> metis_tac[])
  >> qspecl_then [`int_mod a k`, `int_mod (int_div a k) l`, `k`, `l`]
       mp_tac source_int_div_bound
  >> simp[]
QED

(* The source code-generator integer is represented by HOL4's signed
   integers.  Euclidean division by two exposes one low bit at a time,
   including for negative inputs. *)
Definition source_bit_cut_integer_def:
  source_bit_cut_integer (number : int) =
    (number / 2, number % 2 = 1)
End

(* src/HOL/Bit_Operations.thy:561 [bit_int_def], with [odd] read as
   a remainder of one, as [source_bit_cut_integer] reads it. *)
Definition source_int_bit_def:
  source_int_bit (number : int) index <=>
    (number / &(2 ** index)) % 2 = 1
End

(* src/HOL/Bit_Operations.thy:1845 [drop_bit_int_def]. *)
Definition source_drop_bit_def:
  source_drop_bit index (number : int) = number / &(2 ** index)
End

(* src/HOL/Bit_Operations.thy:631 [drop_bit_eq_div], an axiom of class
   [semiring_bits], at int: there it is what [drop_bit_int_def] says. *)
Theorem source_drop_bit_eq_div:
  !index (number : int). source_drop_bit index number = number / &(2 ** index)
Proof
  simp[source_drop_bit_def]
QED

(* src/HOL/Bit_Operations.thy:651 [bit_iff_odd_drop_bit], at int. *)
Theorem source_bit_iff_odd_drop_bit:
  !number index.
    source_int_bit number index <=> source_drop_bit index number % 2 = 1
Proof
  simp[source_int_bit_def, source_drop_bit_def]
QED

(* src/HOL/String.thy:57 [char_of_def], at int, the type the source's
   code-generator integer is rendered as. *)
Definition source_char_of_int_def:
  source_char_of_int number =
    source_Char
      (source_int_bit number 0) (source_int_bit number 1)
      (source_int_bit number 2) (source_int_bit number 3)
      (source_int_bit number 4) (source_int_bit number 5)
      (source_int_bit number 6) (source_int_bit number 7)
End

(* src/HOL/String.thy:338 [char_of_integer_def]:
   [char_of_integer = char_of]. *)
Definition source_char_of_integer_def:
  source_char_of_integer = source_char_of_int
End

(* src/HOL/String.thy:341 @ f7e02b7e [integer_of_char_def]:
   [integer_of_char = of_char], [of_char] taken at [integer]; the
   translation's [of_char] is the natural-number one, and its integer
   instance is that number's embedding. *)
Definition source_integer_of_char_def:
  source_integer_of_char character = &(source_of_char character)
End

Definition source_int_horner8_def:
  source_int_horner8 r0 r1 r2 r3 r4 r5 r6 r7 =
    r0 + 2 * (r1 + 2 * (r2 + 2 * (r3 + 2 *
      (r4 + 2 * (r5 + 2 * (r6 + 2 * r7))))))
End

Definition source_literal_asciis_def:
  source_literal_asciis literal =
    MAP source_integer_of_char (source_literal_explode literal)
End

Definition source_literal_of_asciis_def:
  source_literal_of_asciis numbers =
    source_literal_abs
      (MAP (source_ascii_of o source_char_of_integer) numbers)
End

(* Isabelle/HOL src/HOL/String.thy:914-921.  Code.abort has this
   ordinary logical meaning; the target-language exception hook is not
   part of the theorem statement. *)
Definition source_abort_def:
  source_abort (_ : source_literal) (function : unit -> 'a) = function ()
End

(* Isabelle/HOL src/HOL/List.thy:3345-3351.  The code-abort declaration
   affects extraction only; logically this is application to EMPTY. *)
Definition source_abort_empty_set_def:
  source_abort_empty_set (function : 'a set -> 'a) = function EMPTY
End

(* Isabelle/HOL src/HOL/List.thy:2088.  Isabelle's partial list selectors
   use the same polymorphic undefined value on the empty list, whereas
   HOL4's independently specified HD and LAST need not agree there. *)
Definition source_hd_def:
  source_hd ([] : 'a list) = ARB /\
  source_hd (head::tail) = head
End

Definition source_last_def:
  source_last ([] : 'a list) = ARB /\
  source_last (head::tail) =
    if tail = [] then head else source_last tail
End

(* Isabelle/HOL src/HOL/List.thy:994-1011. *)
Theorem source_hd_append:
  !xs ys : 'a list.
    HD (xs ++ ys) = if xs = [] then HD ys else HD xs
Proof
  Cases
  >> simp[]
QED

Theorem source_last_append:
  !xs ys : 'a list.
    LAST (xs ++ ys) = if ys = [] then LAST xs else LAST ys
Proof
  Cases_on `ys`
  >> simp[listTheory.LAST_APPEND_CONS]
QED

Theorem source_mem_front:
  !value (items : 'a list).
    MEM value (FRONT items) ==> MEM value items
Proof
  Cases_on `items` THENL
    [simp[], metis_tac[rich_listTheory.MEM_FRONT]]
QED

Theorem source_front_by_take:
  !items : 'a list.
    FRONT items = TAKE (LENGTH items - 1) items
Proof
  Cases_on `items`
  >> simp[rich_listTheory.FRONT_BY_TAKE]
QED

Theorem source_zip_map_fst_snd:
  !pairs : ('a # 'b) list.
    ZIP (MAP FST pairs, MAP SND pairs) = pairs
Proof
  REWRITE_TAC
    [GSYM listTheory.UNZIP_MAP, listTheory.ZIP_UNZIP]
QED

Theorem source_count_list_zero:
  !value (items : 'a list).
    LIST_ELEM_COUNT value items = 0 <=> ~MEM value items
Proof
  ONCE_REWRITE_TAC
    [GSYM arithmeticTheory.NOT_LT_ZERO_EQ_ZERO]
  >> REWRITE_TAC
       [REWRITE_RULE [arithmeticTheory.GREATER_DEF]
          rich_listTheory.LIST_ELEM_COUNT_MEM]
QED

(* src/HOL/List.thy @ f7e02b7e states [takeWhile] as the primrec that
   keeps a head its predicate holds of and stops at the first it does
   not, which is HOL4's [takeWhile_def] clause for clause.  Naming
   that constant, rather than restating its clauses, is what lets the
   library's results about the walk meet a goal posed over the source
   one: a second copy of the equations would put every such result on
   the far side of a spelling difference. *)
Definition source_takeWhile_def[simp]:
  source_takeWhile = takeWhile
End

(* src/HOL/List.thy: set_takeWhileD.  HOL4 states the two conclusions
   apart, and neither half has the shape of the destruction rule the
   method names. *)
Theorem source_set_takeWhileD:
  !predicate xs item.
    MEM item (takeWhile predicate xs) ==> MEM item xs /\ predicate item
Proof
  metis_tac[listTheory.MEM_takeWhile_IMP, listTheory.EVERY_takeWhile,
            listTheory.EVERY_MEM]
QED

(* src/HOL/List.thy: dropWhile_eq_Cons_conv.  HOL4 states dropWhile_eq_nil
   for the empty result and dropWhile_eq_DROP for the index, and nothing
   that reads a nonempty result back as a decomposition of the list, which
   is the step the extract results are proved by. *)
Theorem source_dropWhile_eq_cons_conv:
  !predicate (xs : 'a list) head tail.
    dropWhile predicate xs = head::tail <=>
    xs = takeWhile predicate xs ++ head::tail /\ ~predicate head
Proof
  gen_tac
  >> Induct
  >> rw[listTheory.takeWhile_def]
  >> metis_tac[]
QED

(* Stated over HOL4's HD, as its [takeWhile] counterpart above is: the
   empty disjunct covers the list on which the two heads differ, so the
   source's [hd] reading is kept whole, and a library result about a
   head can meet the other disjunct. *)
Theorem source_dropWhile_eq_self_iff:
  !predicate (items : 'a list).
    dropWhile predicate items = items <=>
    items = [] \/ ~predicate (HD items)
Proof
  gen_tac
  >> Cases
  >> simp[listTheory.dropWhile_id]
QED

(* Isabelle/HOL src/HOL/List.thy:2529-2553. *)
Theorem source_takeWhile_dropWhile_id:
  !predicate (items : 'a list).
    takeWhile predicate items ++ dropWhile predicate items = items
Proof
  gen_tac
  >> Induct
  >> simp[listTheory.takeWhile_def]
  >> rw[]
QED

Theorem source_takeWhile_append1:
  !predicate (items : 'a list) suffix item.
    MEM item items ==>
    ~predicate item ==>
    takeWhile predicate (items ++ suffix) =
    takeWhile predicate items
Proof
  gen_tac
  >> Induct_on `items`
  >- simp[]
  >> rpt gen_tac
  >> Cases_on `predicate h`
  >> simp[listTheory.takeWhile_def]
  >> metis_tac[]
QED

Theorem source_takeWhile_append2:
  !predicate (items : 'a list) suffix.
    EVERY predicate items ==>
    takeWhile predicate (items ++ suffix) =
    items ++ takeWhile predicate suffix
Proof
  gen_tac
  >> Induct_on `items`
  >> simp[listTheory.takeWhile_def]
QED

Theorem source_takeWhile_eq_nil_iff:
  !predicate (items : 'a list).
    takeWhile predicate items = [] <=>
    items = [] \/ ~predicate (HD items)
Proof
  rpt gen_tac
  >> Cases_on `items`
  >> simp[listTheory.takeWhile_def]
  >> Cases_on `predicate h`
  >> simp[]
QED

(* Isabelle/HOL src/HOL/List.thy:2603-2611. *)
Theorem source_dropWhile_append1:
  !predicate (items : 'a list) suffix item.
    MEM item items ==>
    ~predicate item ==>
    dropWhile predicate (items ++ suffix) =
    dropWhile predicate items ++ suffix
Proof
  rpt strip_tac
  >> irule listTheory.dropWhile_APPEND_EXISTS
  >> simp[listTheory.EXISTS_MEM, combinTheory.o_DEF]
  >> metis_tac[]
QED

Theorem source_dropWhile_append2:
  !predicate (items : 'a list) suffix.
    EVERY predicate items ==>
    dropWhile predicate (items ++ suffix) =
    dropWhile predicate suffix
Proof
  metis_tac[listTheory.dropWhile_APPEND_EVERY]
QED

(* Isabelle/HOL src/HOL/Fun.thy:840 [fun_upd], a plain definition, and
   the whole of a maplet: src/HOL/Map.thy:74 makes [m(a |-> b)] syntax
   for it.  It is a constant there -- a method reaches its body only by
   naming [fun_upd_def] -- and Map.thy states result after result of the
   unapplied constant simp: [map_add_upd] at :369, [restrict_fun_upd] at
   :441, [dom_fun_upd] at :581, [fun_upd_None_if_notin_dom] at :727.
   Against the body none of them can be stated at all: the body is a
   conditional, and the weak conditional congruence Isabelle and this
   layer both keep leaves a branch alone, so no rewrite reaches the map
   the update is built on. *)
Definition source_fun_upd_def:
  source_fun_upd func key value =
    \query. if query = key then value else func query
End

(* src/HOL/Fun.thy:881 [fun_upd_apply], declared [simp] -- the equation
   that takes the constant apart again wherever a method reaches a
   point; :892 [fun_upd_upd], also [simp]; and :878 [fun_upd_triv],
   declared [iff].  Between them they are the whole of what Isabelle's
   simpset reads about an update whose definition it withholds. *)
Theorem source_fun_upd_apply:
  !func key value query.
    source_fun_upd func key value query =
    if query = key then value else func query
Proof
  rw[source_fun_upd_def]
QED

Theorem source_fun_upd_upd:
  !func key value replacement.
    source_fun_upd (source_fun_upd func key value) key replacement =
    source_fun_upd func key replacement
Proof
  rw[source_fun_upd_def, boolTheory.FUN_EQ_THM]
QED

Theorem source_fun_upd_triv:
  !func key. source_fun_upd func key (func key) = func
Proof
  rw[source_fun_upd_def, boolTheory.FUN_EQ_THM]
  >> COND_CASES_TAC
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:193-845. *)
Definition source_alookup_def[simp]:
  (source_alookup ([] : ('a # 'b) list) key = NONE) /\
  (source_alookup ((stored_key,value)::rest) key =
     if key = stored_key then SOME value
     else source_alookup rest key)
End

Overload ALOOKUP = “source_alookup”

Theorem source_alookup_append:
  !left right key.
    source_alookup (left ++ right) key =
    option_CASE (source_alookup left key)
      (source_alookup right key) SOME
Proof
  Induct
  >- simp[source_alookup_def]
  >> Cases_on `h`
  >> rpt gen_tac
  >> simp[source_alookup_def]
  >> Cases_on `key = q`
  >> simp[]
QED

Theorem source_alookup_some_mem:
  !pairs key value.
    source_alookup pairs key = SOME value ==>
    MEM (key,value) pairs
Proof
  rpt gen_tac
  >> Induct_on `pairs`
  >- simp[source_alookup_def]
  >> Cases_on `h`
  >> Cases_on `key = q`
  >> fs[source_alookup_def]
QED

Theorem source_mem_alookup_some:
  !pairs key value.
    MEM (key,value) pairs ==>
    ?result. source_alookup pairs key = SOME result
Proof
  rpt gen_tac
  >> Induct_on `pairs`
  >- simp[source_alookup_def]
  >> Cases_on `h`
  >> Cases_on `key = q`
  >> fs[source_alookup_def]
  >> metis_tac[]
QED

Theorem source_map_fst_zip_take:
  !keys values.
    MAP FST (ZIP (keys,values)) =
    TAKE (LENGTH values) keys
Proof
  Induct_on `keys`
  >> Cases_on `values`
  >> simp[listTheory.ZIP_def]
QED

Theorem source_mem_fst_zip_take:
  !pair keys values.
    MEM pair (ZIP (keys,values)) ==>
    MEM (FST pair) (TAKE (LENGTH values) keys)
Proof
  rpt strip_tac
  >> `MEM (FST pair) (MAP FST (ZIP (keys,values)))`
       by metis_tac[listTheory.MEM_MAP]
  >> fs[source_map_fst_zip_take]
QED

Theorem source_alookup_reverse_zip_some:
  !key keys values.
    MEM key (TAKE (LENGTH values) keys) ==>
    ?result.
      ALOOKUP (REVERSE (ZIP (keys,values))) key = SOME result
Proof
  rpt strip_tac
  >> `MEM key (MAP FST (ZIP (keys,values)))`
       by fs[source_map_fst_zip_take]
  >> `?pair.
        key = FST pair /\ MEM pair (ZIP (keys,values))`
       by metis_tac[listTheory.MEM_MAP]
  >> pop_assum strip_assume_tac
  >> Cases_on `pair`
  >> fs[]
  >> `MEM (key,r) (REVERSE (ZIP (keys,values)))`
       by fs[listTheory.MEM_REVERSE]
  >> metis_tac[source_mem_alookup_some]
QED

Theorem source_alookup_reverse_zip_is_some:
  !key keys values.
    (?result.
       ALOOKUP (REVERSE (ZIP (keys,values))) key = SOME result) <=>
    MEM key (TAKE (LENGTH values) keys)
Proof
  rpt gen_tac
  >> eq_tac
  >- (strip_tac
      >> pop_assum
           (fn th => assume_tac
              (MATCH_MP
                 (Q.SPECL
                    [`REVERSE (ZIP (keys,values))`, `key`, `result`]
                    source_alookup_some_mem)
                 th))
      >> fs[listTheory.MEM_REVERSE]
      >> pop_assum
           (fn th => assume_tac
              (MATCH_MP
                 (Q.SPECL
                    [`(key,result)`, `keys`, `values`]
                    source_mem_fst_zip_take)
                 th))
      >> fs[])
  >> strip_tac
  >> pop_assum
       (fn th => ACCEPT_TAC
          (MATCH_MP
             (Q.SPECL [`key`, `keys`, `values`]
                source_alookup_reverse_zip_some)
             th))
QED

(* src/HOL/Map.thy: ran_distinct.  The translation inlines [ran] as the
   lambda below rather than naming a constant, and the map is HOL4's own
   [alist$ALOOKUP], not the [source_alookup] this section overloads. *)
Theorem source_ran_distinct:
  !al : ('a # 'b) list.
    ALL_DISTINCT (MAP FST al) ==>
    (\value. ?key. alist$ALOOKUP al key = SOME value) =
    IMAGE SND (LIST_TO_SET al)
Proof
  rw[pred_setTheory.EXTENSION, pred_setTheory.IN_ABS]
  >> eq_tac >> rw[]
  >- (drule alistTheory.ALOOKUP_MEM >> strip_tac
      >> qexists_tac `(key,x)` >> simp[])
  >> Cases_on `x'` >> fs[]
  >> metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM]
QED

(* Isabelle/HOL src/HOL/Map.thy:26 [map_add] and :49 [map_le], both
   plain definitions.  They are constants there, and an Isabelle goal
   about them is headed by the constant; a method reaches their bodies
   only by naming [map_add_def] or [map_le_def].  [source_map_add] is
   stated at two arguments, as Isabelle states it, so its equation
   rewrites the partial application the goals carry.  [source_map_le]
   is Map.thy:49's own body, the bounded quantifier over [dom m1], with
   [dom] written inline as the corpus writes it. *)
Definition source_map_add_def:
  source_map_add left right =
    \key. option_CASE (right key) (left key) SOME
End

Definition source_map_le_def:
  source_map_le left right <=>
    !key. key IN (\func k. func k <> NONE) left ==> left key = right key
End

(* src/HOL/Map.thy: map_le_antisym and map_add_le_mapI. *)
Theorem source_map_le_antisym:
  !left right.
    source_map_le left right ==>
    source_map_le right left ==>
    left = right
Proof
  rw[source_map_le_def, boolTheory.FUN_EQ_THM, pred_setTheory.IN_ABS]
  >> Cases_on `left x = NONE`
  >> Cases_on `right x = NONE`
  >> metis_tac[]
QED

Theorem source_map_add_le_mapI:
  !left right upper.
    source_map_le left upper ==>
    source_map_le right upper ==>
    source_map_le (source_map_add left right) upper
Proof
  rw[source_map_le_def, source_map_add_def, pred_setTheory.IN_ABS]
  >> Cases_on `right key`
  >> fs[]
  >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

(* Isabelle/HOL src/HOL/Map.thy:359 [map_add_SomeD], declared [dest!]
   -- a safe destruction rule in Isabelle's ambient claset, not in its
   simpset.  It is the reading of a map sum that the rewrites cannot
   give: they match the sum under [= NONE] or produce it from a value,
   and this takes one apart.  Map.thy:355 [map_add_Some_iff] is the
   equivalence it is derived from and carries no attribute; the corpus
   states that one as map_L355, so only the declared direction is
   ambient. *)
Theorem source_map_add_SomeD:
  !left right key value.
    source_map_add left right key = SOME value ==>
    right key = SOME value \/
    right key = NONE /\ left key = SOME value
Proof
  rw[source_map_add_def]
  >> Cases_on `right key`
  >> fs[]
QED

(* Isabelle/HOL src/HOL/Map.thy:363 [map_add_find_right], declared
   [simp].  Isabelle withholds [map_add]'s definition and declares this
   about it instead, so a method that never names [map_add_def] still
   reads a value out of the right-hand map. *)
Theorem source_map_add_find_right:
  !left right key value.
    right key = SOME value ==> source_map_add left right key = SOME value
Proof
  rw[source_map_add_def]
QED

(* Isabelle/HOL src/HOL/Map.thy:99 [map_upds], a plain definition
   stated through [map_add]: [m(xs [|->] ys) = m ++ map_of (rev (zip xs
   ys))].  Rendering it that way rather than writing the option case out
   is what lets the results Isabelle declares about [map_add] reach a
   goal about a list update, as they do in the source. *)
Definition source_map_upds_def:
  source_map_upds func keys values =
    source_map_add func (ALOOKUP (REVERSE (ZIP (keys,values))))
End

(* Isabelle/HOL src/HOL/Map.thy:91 [map_of.simps], a primrec clause and
   so ambient.  Isabelle states it as an equation between functions,
   onto [empty]; HOL4's recursion takes the key as well, so the
   translation's own clause is the pointwise reading and a rewrite that
   has to see the unapplied map -- [map_add_empty] below -- does not
   reach it. *)
Theorem source_map_of_Nil:
  source_alookup ([] : ('a # 'b) list) = (\key. NONE)
Proof
  simp[boolTheory.FUN_EQ_THM]
QED

(* Isabelle/HOL src/HOL/Map.thy:346 [map_add_empty], declared [simp]. *)
Theorem source_map_add_empty:
  !func : 'a -> 'b option. source_map_add func (\key. NONE) = func
Proof
  rw[source_map_add_def, boolTheory.FUN_EQ_THM]
QED

(* Isabelle/HOL src/HOL/Map.thy:92 [map_of.simps], the cons clause.
   Isabelle states it as an update of the tail's map and not as a
   conditional, which is what lets [map_add_upd] below reach the tail:
   written the other way the tail sits in a branch no rewrite descends
   into. *)
Theorem source_map_of_Cons:
  !stored_key value rest.
    source_alookup ((stored_key,value)::rest) =
    source_fun_upd (source_alookup rest) stored_key (SOME value)
Proof
  rw[source_fun_upd_def, boolTheory.FUN_EQ_THM]
QED

(* Isabelle/HOL src/HOL/Map.thy:378 [map_of_append], declared [simp]. *)
Theorem source_map_of_append:
  !left right.
    source_alookup (left ++ right) =
    source_map_add (source_alookup right) (source_alookup left)
Proof
  rw[boolTheory.FUN_EQ_THM, source_map_add_def, source_alookup_append]
QED

(* Isabelle/HOL src/HOL/Map.thy:369 [map_add_upd], declared [simp]. *)
Theorem source_map_add_upd:
  !left right key value.
    source_map_add left (source_fun_upd right key (SOME value)) =
    source_fun_upd (source_map_add left right) key (SOME value)
Proof
  rw[boolTheory.FUN_EQ_THM, source_map_add_def, source_fun_upd_def]
  >> BasicProvers.EVERY_CASE_TAC
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:352 [map_add_assoc], declared [simp]. *)
Theorem source_map_add_assoc:
  !left middle right.
    source_map_add left (source_map_add middle right) =
    source_map_add (source_map_add left middle) right
Proof
  rw[source_map_add_def, FUN_EQ_THM]
  >> Cases_on `right x`
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:501 [map_upd_upds_conv_if], not
   declared and named by map_L519's method.  Isabelle states it of the
   two constants, an update of a list update against a list update of
   an update, which needs the update as a constant rather than a
   beta-redex. *)
Theorem source_map_upd_upds_conv_if:
  !function key value keys values.
    source_map_upds (source_fun_upd function key (SOME value)) keys values =
    if MEM key (TAKE (LENGTH values) keys) then
      source_map_upds function keys values
    else
      source_fun_upd (source_map_upds function keys values) key (SOME value)
Proof
  rpt gen_tac
  >> rw[source_map_upds_def, source_map_add_def, source_fun_upd_def,
        boolTheory.FUN_EQ_THM]
  >> rpt (COND_CASES_TAC >> fs[])
  >> Cases_on `ALOOKUP (REVERSE (ZIP (keys,values))) key`
  >> fs[GSYM source_alookup_reverse_zip_is_some]
QED

(* Isabelle/HOL src/HOL/Map.thy:366 [map_add_None], declared [iff]. *)
Theorem source_map_add_None:
  !left right key.
    (source_map_add left right key = NONE) <=>
    right key = NONE /\ left key = NONE
Proof
  rw[source_map_add_def]
  >> Cases_on `right key`
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:619 [map_add_comm].  A map sum
   commutes where the two domains are disjoint.  The statement needs
   [map_add] as a constant rather than a beta-redex; map_L810 names it,
   and Map.thy:619 is not itself a corpus goal.  [dom] stays inlined,
   as the corpus renders it -- the goal that cites this states its own
   hypothesis that way. *)
Theorem source_map_add_comm:
  !left right.
    (\candidate. left candidate <> NONE) INTER
    (\candidate. right candidate <> NONE) = {} ==>
    source_map_add left right = source_map_add right left
Proof
  rpt gen_tac
  >> rewrite_tac[pred_setTheory.EXTENSION, pred_setTheory.IN_INTER,
                 pred_setTheory.NOT_IN_EMPTY, boolTheory.IN_DEF]
  >> strip_tac
  >> simp[source_map_add_def, boolTheory.FUN_EQ_THM]
  >> gen_tac
  >> first_x_assum (qspec_then `x` mp_tac)
  >> Cases_on `left x`
  >> Cases_on `right x`
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:877 @ f7e02b7e [map_le_refl], declared
   [simp]. *)
Theorem source_map_le_refl:
  !mapping. source_map_le mapping mapping
Proof
  rw[source_map_le_def, pred_setTheory.IN_ABS]
QED

(* Isabelle/HOL src/HOL/Map.thy:887 @ f7e02b7e [map_le_map_add],
   declared [simp]. *)
Theorem source_map_le_map_add:
  !left right. source_map_le right (source_map_add left right)
Proof
  rw[source_map_le_def, source_map_add_def, pred_setTheory.IN_ABS]
  >> Cases_on `right key`
  >> fs[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/Map.thy:304.  [dom] is inlined. *)
Theorem source_dom_map_option:
  !function mapping.
    (\key. OPTION_MAP (function key) (mapping key) <> NONE) =
    (\key. mapping key <> NONE)
Proof
  simp[FUN_EQ_THM]
QED

Theorem source_domI:
  !function key value.
    function key = SOME value ==>
    key IN (\candidate. function candidate <> NONE)
Proof
  simp[]
QED

(* Isabelle/HOL src/HOL/Map.thy:813.  [graph] and [dom] are both
   inlined, so the equation is stated between the two sets the
   translation writes out. *)
Theorem source_graph_eq_to_snd_dom:
  !mapping.
    (\pair. mapping (FST pair) = SOME (SND pair)) =
    IMAGE (\key. (key, THE (mapping key))) (\key. mapping key <> NONE)
Proof
  gen_tac
  >> simp[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
          boolTheory.IN_DEF, pairTheory.FORALL_PROD]
  >> rpt gen_tac
  >> eq_tac
  >> rw[]
  >> metis_tac[optionTheory.THE_DEF, optionTheory.option_CLAUSES]
QED

(* Isabelle/HOL src/HOL/Map.thy:596.  [map_of] is [ALOOKUP] and [dom]
   is inlined, so the finiteness is stated of the key set the
   translation writes out. *)
Theorem source_finite_dom_map_of:
  !al. FINITE (\key. alist$ALOOKUP al key <> NONE)
Proof
  gen_tac
  >> irule pred_setTheory.SUBSET_FINITE
  >> qexists_tac `LIST_TO_SET (MAP FST al)`
  >> simp[pred_setTheory.SUBSET_DEF, boolTheory.IN_DEF,
          alistTheory.ALOOKUP_NONE]
QED

Theorem source_tl_append:
  !xs ys : 'a list.
    TL (xs ++ ys) =
    list_CASE xs (TL ys) (\value tail. tail ++ ys)
Proof
  Cases
  >> simp[]
QED

(* Isabelle/HOL src/HOL/Transitive_Closure.thy:1452-1497 and
   src/HOL/List.thy:8701-8703.  A set of pairs is represented by its
   characteristic, curried relation.  This is the executable code
   equation for ntrancl: paths of between one and SUC bound steps. *)
Definition source_ntrancl_def:
  (source_ntrancl 0 relation left right = relation left right) /\
  (source_ntrancl (SUC bound) relation left right =
     (source_ntrancl bound relation left right \/
      ?middle.
        source_ntrancl bound relation left middle /\
        relation middle right))
End

Theorem source_ntrancl_nrc:
  !bound relation left right.
    source_ntrancl bound relation left right <=>
    ?extra. extra <= bound /\
            arithmetic$NRC relation (SUC extra) left right
Proof
  Induct
  >- simp[source_ntrancl_def, arithmeticTheory.NRC_1]
  >> rw[source_ntrancl_def]
  >> eq_tac
  >- (strip_tac
      >- (qexists_tac `extra`
          >> simp[])
      >> qexists_tac `SUC extra`
      >> conj_tac
      >- simp[]
      >> simp[Once arithmeticTheory.NRC_SUC_RECURSE_LEFT]
      >> qexists_tac `middle`
      >> simp[])
  >> strip_tac
  >> Cases_on `extra <= bound`
  >- (disj1_tac
          >> qexists_tac `extra`
      >> simp[])
  >> `extra = SUC bound` by Omega.OMEGA_TAC
  >> disj2_tac
  >> fs[]
  >> qpat_x_assum
       `arithmetic$NRC relation (SUC (SUC bound)) left right`
       mp_tac
  >> simp[Once arithmeticTheory.NRC_SUC_RECURSE_LEFT]
  >> strip_tac
  >> qexists_tac `z`
  >> conj_tac
  >- (qexists_tac `bound`
      >> simp[])
  >> metis_tac[]
QED

Theorem source_lrc_append:
  !relation prefix suffix left right.
    list$LRC relation (prefix ++ suffix) left right <=>
    ?middle.
      list$LRC relation prefix left middle /\
      list$LRC relation suffix middle right
Proof
  gen_tac
  >> Induct
  >- simp[listTheory.LRC_def]
  >> simp[listTheory.LRC_def]
  >> metis_tac[]
QED

Theorem source_lrc_simple:
  !relation path left right.
    list$LRC relation path left right ==>
    ?simple.
      list$LRC relation simple left right /\
      ALL_DISTINCT simple /\
      LIST_TO_SET simple SUBSET LIST_TO_SET path /\
      (path <> [] ==> simple <> [])
Proof
  gen_tac
  >> Induct
  >- (simp[listTheory.LRC_def]
      >> metis_tac[])
  >> rw[listTheory.LRC_def]
  >> first_x_assum drule
  >> strip_tac
  >> Cases_on `MEM h simple`
  >- (`?prefix suffix. simple = prefix ++ h::suffix`
        by metis_tac[listTheory.MEM_SPLIT]
      >> qexists_tac `h::suffix`
      >> fs[source_lrc_append, listTheory.LRC_def]
      >> conj_tac
      >- metis_tac[]
      >> conj_tac
      >- fs[listTheory.ALL_DISTINCT_APPEND]
      >> fs[pred_setTheory.SUBSET_DEF])
  >> qexists_tac `h::simple`
  >> simp[listTheory.LRC_def]
  >> metis_tac[]
QED

Theorem source_lrc_edges:
  !relation path left right.
    list$LRC relation path left right ==>
    ?edges.
      MAP FST edges = path /\
      EVERY (\edge. relation (FST edge) (SND edge)) edges
Proof
  gen_tac
  >> Induct
  >- (simp[listTheory.LRC_def]
      >> metis_tac[])
  >> rw[listTheory.LRC_def]
  >> first_x_assum drule
  >> strip_tac
  >> qexists_tac `(h,z)::edges`
  >> simp[]
QED

Theorem source_lrc_finite_relation_bound:
  !pairs path left right.
    FINITE pairs ==>
    list$LRC (set_relation$reln_to_rel pairs) path left right /\
    ALL_DISTINCT path ==>
    LENGTH path <= CARD pairs
Proof
  rpt gen_tac
  >> strip_tac
  >> strip_tac
  >> drule source_lrc_edges
  >> strip_tac
  >> `ALL_DISTINCT edges`
       by metis_tac[listTheory.ALL_DISTINCT_MAP]
  >> `LIST_TO_SET edges SUBSET pairs`
       by (fs[listTheory.EVERY_MEM,
              set_relationTheory.reln_to_rel_def,
              pred_setTheory.SUBSET_DEF]
           >> metis_tac[])
  >> `CARD (LIST_TO_SET edges) <= CARD pairs`
       by metis_tac[pred_setTheory.CARD_SUBSET,
                    listTheory.FINITE_LIST_TO_SET]
  >> `LENGTH edges = LENGTH path`
       by metis_tac[listTheory.LENGTH_MAP]
  >> `CARD (LIST_TO_SET edges) = LENGTH edges`
       by metis_tac[listTheory.ALL_DISTINCT_CARD_LIST_TO_SET]
  >> Omega.OMEGA_TAC
QED

Theorem source_finite_tc_ntrancl:
  !pairs.
    FINITE pairs ==>
    relation$TC (set_relation$reln_to_rel pairs) =
    source_ntrancl (CARD pairs - 1)
      (set_relation$reln_to_rel pairs)
Proof
  rpt strip_tac
  >> simp[FUN_EQ_THM, EQ_IMP_THM]
  >> rpt gen_tac
  >> conj_tac
  >- (rpt strip_tac
      >> fs[arithmeticTheory.TC_eq_NRC]
      >> drule (iffLR listTheory.NRC_LRC)
      >> strip_tac
      >> drule source_lrc_simple
      >> strip_tac
      >> `ls <> []` by (Cases_on `ls` >> fs[])
      >> `simple <> []` by metis_tac[]
      >> qspecl_then [`pairs`, `simple`, `x`, `x'`]
           mp_tac source_lrc_finite_relation_bound
      >> simp[]
      >> strip_tac
      >> Cases_on `simple`
      >- fs[]
      >> rw[source_ntrancl_nrc]
      >> qexists_tac `LENGTH t`
      >> conj_tac
      >- (fs[] >> Omega.OMEGA_TAC)
      >> simp[listTheory.NRC_LRC]
      >> qexists_tac `h::t`
      >> simp[])
  >> rpt strip_tac
  >> fs[source_ntrancl_nrc, arithmeticTheory.TC_eq_NRC]
  >> qexists_tac `extra`
  >> metis_tac[]
QED

(* src/HOL/Option.thy: map_option_case. *)
Theorem source_map_option_case:
  !function value.
    OPTION_MAP function value =
    option_CASE value NONE (\item. SOME (function item))
Proof
  rpt gen_tac
  >> Cases_on `value`
  >> simp[]
QED

(* src/HOL/Option.thy: rel_option_iff. *)
Theorem source_rel_option_iff:
  !relation left right.
    OPTREL relation left right <=>
    UNCURRY
      (\left_option right_option.
         option_CASE left_option
           (option_CASE right_option T (\right_item. F))
           (\left_item.
              option_CASE right_option F
                (\right_item. relation left_item right_item)))
      (left,right)
Proof
  rpt gen_tac
  >> Cases_on `left`
  >> Cases_on `right`
  >> simp[optionTheory.OPTREL_def]
QED

(* src/HOL/Option.thy: rel_option_unfold. *)
Theorem source_rel_option_unfold:
  !relation left right.
    OPTREL relation left right <=>
    ((IS_NONE left <=> IS_NONE right) /\
     (~IS_NONE left ==>
      ~IS_NONE right ==>
      relation (THE left) (THE right)))
Proof
  rpt gen_tac
  >> Cases_on `left`
  >> Cases_on `right`
  >> simp[optionTheory.OPTREL_def]
QED

(* src/HOL/Option.thy:317 @ f7e02b7e: these_empty_eq. *)
Theorem source_these_empty_eq:
  !source : 'a option set.
    source_these source = {} <=> source = {} \/ source = {NONE}
Proof
  gen_tac
  >> simp[pred_setTheory.EXTENSION, source_in_these_eq,
          optionTheory.FORALL_OPTION]
  >> metis_tac[]
QED

(* src/HOL/Finite_Set.thy:2360 [card_image]: [inj_on f A ==> card (f ` A) =
   card A].  HOL4's CARD says nothing of an infinite set, where
   Isabelle's card is 0, so the finiteness Isabelle's statement does
   without is a premise here. *)
Theorem source_card_image:
  !function domain.
    FINITE domain /\ source_inj_on function domain ==>
    CARD (IMAGE function domain) = CARD domain
Proof
  rw[source_inj_on_def]
  >> irule pred_setTheory.CARD_IMAGE_INJ
  >> metis_tac[]
QED

(* src/HOL/String.thy:141 @ f7e02b7e [inj_on_char_of_nat], declared
   simp: [inj_on char_of {0::nat..<256}]. *)
Theorem source_inj_on_char_of_nat:
  source_inj_on source_char_of (count 256)
Proof
  rw[source_inj_on_def, source_char_of_mod]
  >> metis_tac[stringTheory.CHR_11, arithmeticTheory.LESS_MOD]
QED

(* src/HOL/String.thy:169 @ f7e02b7e [UNIV_char_of_nat]:
   [UNIV = char_of ` {0::nat..<256}]. *)
Theorem source_UNIV_char_of_nat:
  univ(:char) = IMAGE source_char_of (count 256)
Proof
  rw[pred_setTheory.EXTENSION, source_char_of_mod]
  >> qexists_tac `ORD x`
  >> simp[stringTheory.ORD_BOUND, stringTheory.CHR_ORD,
          arithmeticTheory.LESS_MOD]
QED

(* src/HOL/List.thy: neq_Nil_conv. *)
Theorem source_neq_nil_conv:
  !items : 'a list.
    items <> [] <=> ?head tail. items = head::tail
Proof
  Cases
  >> simp[]
QED

(* src/HOL/Set.thy uses bool_induct as an introduction rule. *)
Theorem source_bool_induct:
  !predicate value.
    predicate T ==>
    predicate F ==>
    predicate value
Proof
  rpt gen_tac
  >> Cases_on `value`
  >> simp[]
QED

(* src/HOL/Set.thy: bool_contrapos. *)
Theorem source_bool_contrapos:
  !predicate value.
    predicate value ==>
    ~predicate F ==>
    predicate T
Proof
  rpt gen_tac
  >> Cases_on `value`
  >> simp[]
QED

(* src/HOL/Option.thy: UNIV_option_conv. *)
Theorem source_UNIV_option_conv:
  (UNIV : 'a option set) =
  NONE INSERT IMAGE SOME (UNIV : 'a set)
Proof
  simp[pred_setTheory.EXTENSION, optionTheory.FORALL_OPTION]
QED

(* src/HOL/Set.thy uses conj_cong as a local simplifier congruence. *)
Theorem source_conj_cong:
  !left left' right right'.
    (left <=> left') ==>
    (left' ==> (right <=> right')) ==>
    (left /\ right <=> left' /\ right')
Proof
  metis_tac[]
QED

Theorem source_rev_conj_cong:
  !left left' right right'.
    (right <=> right') ==>
    (right' ==> (left <=> left')) ==>
    (left /\ right <=> left' /\ right')
Proof
  metis_tac[]
QED

Theorem source_set_zip:
  !xs ys.
    LIST_TO_SET (ZIP (xs, ys)) =
    (\pair.
       ?index.
         pair = (EL index xs, EL index ys) /\
         index < MIN (LENGTH xs) (LENGTH ys))
Proof
  simpLib.SIMP_TAC (clasimpLib.clasimp_ss ())
    [pred_setTheory.EXTENSION, pred_setTheory.IN_ABS,
     pairTheory.FORALL_PROD, mem_conv_nth,
     listTheory.LENGTH_ZIP_MIN, source_el_zip_min,
     source_fst_el_zip_min, source_snd_el_zip_min,
     simpLib.Cong source_rev_conj_cong]
QED

(* Isabelle/HOL src/HOL/Product_Type.thy:1006 [Sigma], a plain
   definition.  It is a constant there and a method reaches its body
   only by naming [Sigma_def]; carrying the body instead would hand
   every Sigma goal an unfolding its source proof never saw.  Stated
   at two arguments, as Isabelle states it, by the same union of
   singletons.  [Times] is an abbreviation for [Sigma A (\_. B)] and
   stays inlined, as Isabelle inlines it. *)
Definition source_Sigma_def:
  source_Sigma domain fibre =
    BIGUNION
      (IMAGE
         (\first. BIGUNION (IMAGE (\second. {(first, second)}) (fibre first)))
         domain)
End

Theorem source_Sigma_membership:
  !domain fibre.
    source_Sigma domain fibre =
    \pair. FST pair IN domain /\ SND pair IN fibre (FST pair)
Proof
  rw[Once pred_setTheory.EXTENSION, source_Sigma_def, pairTheory.FORALL_PROD]
  >> simp[pred_setTheory.IN_BIGUNION, pred_setTheory.IN_IMAGE, PULL_EXISTS,
          pred_setTheory.IN_ABS]
  >> metis_tac[]
QED

(* src/HOL/Product_Type.thy:1028 [SigmaI], declared [intro!], and :1031
   [SigmaE], declared [elim!] -- the pair Isabelle's classical search
   reads about the constant without naming it.  Between them they are
   the whole of what a claset knows about a Sigma: one builds a member
   from its two components and the other takes a member apart into
   them, naming the equation that says the member is that pair. *)
Theorem source_SigmaI:
  !domain fibre first second.
    first IN domain ==>
    second IN fibre first ==>
    (first,second) IN source_Sigma domain fibre
Proof
  rw[source_Sigma_membership, boolTheory.IN_DEF]
QED

Theorem source_SigmaE:
  !domain fibre member consequence.
    member IN source_Sigma domain fibre ==>
    (!first second.
       first IN domain ==>
       second IN fibre first ==>
       member = (first,second) ==>
       consequence) ==>
    consequence
Proof
  rw[source_Sigma_membership, boolTheory.IN_DEF]
  >> first_x_assum (qspecl_then [`FST member`, `SND member`] mp_tac)
  >> simp[pairTheory.PAIR]
QED

(* src/HOL/Product_Type.thy:1073 [mem_Sigma_iff], declared [iff].  It is
   what Isabelle's simpset reads about a [Sigma] whose definition it
   withholds: the membership of a pair literal, and of nothing else. *)
Theorem source_mem_Sigma_iff:
  !first second domain fibre.
    (first,second) IN source_Sigma domain fibre <=>
    first IN domain /\ second IN fibre first
Proof
  rw[source_Sigma_membership, boolTheory.IN_DEF]
QED

(* src/HOL/Product_Type.thy:979 and 985 @ f7e02b7e: [inj_swap] and
   [surj_swap], both [simp], with [prod.swap] written out as the
   translation writes it. *)
Theorem source_inj_swap:
  !domain. source_inj_on (\pair. (SND pair, FST pair)) domain
Proof
  rw[source_inj_on_def, pairTheory.FORALL_PROD]
QED

Theorem source_surj_swap:
  IMAGE (\pair. (SND pair, FST pair)) UNIV = UNIV
Proof
  rw[pred_setTheory.EXTENSION, pairTheory.EXISTS_PROD,
     pairTheory.FORALL_PROD]
QED

(* src/HOL/Product_Type.thy:1064 @ f7e02b7e: [UNIV_Times_UNIV], [simp]. *)
Theorem source_UNIV_Times_UNIV:
  source_Sigma UNIV (\first. UNIV) = UNIV
Proof
  rw[pred_setTheory.EXTENSION, pairTheory.FORALL_PROD,
     source_mem_Sigma_iff]
QED

(* src/HOL/Product_Type.thy:1238 [Product_Type.product], a qualified
   definition standing for [A * B].  It is a constant there and
   [member_product] is proved by naming [product_def]; carrying the
   body instead, unfolded past [Sigma], would leave the lemma stating a
   Sigma against its own unfolding while every other [*] in the corpus
   keeps the constant. *)
Definition source_product_def:
  source_product left right = source_Sigma left (\unused. right)
End

(* src/HOL/Set.thy: subset_imageE. *)
Theorem source_subset_imageE:
  !function source target conclusion.
    source SUBSET IMAGE function target ==>
    (!preimage.
       preimage SUBSET target ==>
       source = IMAGE function preimage ==>
       conclusion) ==>
    conclusion
Proof
  metis_tac[pred_setTheory.SUBSET_IMAGE]
QED

(* src/HOL/HOL.thy:501 [exI]: a witness proves an existential.  HOL4 states
   the rule as the primitive EXISTS and has no theorem of it. *)
Theorem source_exI:
  !P (x : 'a). P x ==> ?y. P y
Proof
  metis_tac[]
QED

(* Isabelle's definite description [THE x. P x] is translated as
   Hilbert choice, [@x. P x], throughout the corpus.  The two agree
   wherever [P] has exactly one witness, which is the only case
   Isabelle's own facts about THE speak of, and HOL4's simpset reads
   @ the way Isabelle's reads THE: SELECT_REFL and SELECT_REFL_2 are
   HOL.thy's [the_eq_trivial] and [the_sym_eq_trivial], both simp
   there.  CHOICE, by contrast, is a specification that no rewrite
   unfolds.

   src/HOL/HOL.thy:940 [the_equality], declared [intro]: a description
   is its unique witness.  Under that translation it is also
   Hilbert_Choice.thy:82 [some_equality], whose statement is the same
   rule; boolTheory's SELECT_UNIQUE states it with the uniqueness as
   one equivalence, which is not the rule shape Isabelle's claset is
   given. *)
Theorem source_the_equality:
  !P (a : 'a). P a ==> (!x. P x ==> x = a) ==> $@ P = a
Proof
  rpt strip_tac
  >> irule boolTheory.SELECT_UNIQUE
  >> metis_tac[]
QED

(* src/HOL/Set.thy:648 @ f7e02b7e: Pow_top. *)
Theorem source_Pow_top:
  !set. set IN POW set
Proof
  simp[pred_setTheory.IN_POW]
QED

(* src/HOL/Product_Type.thy:1223 and :1229 @ f7e02b7e: inj_on_apfst and
   inj_on_apsnd, both [simp].  [apfst]/[apsnd] are inlined as the
   functions they are, and [A \<times> B] is [Sigma A (%_. B)], as the
   translation writes it. *)
Theorem source_inj_on_apfst:
  !function domain.
    source_inj_on (\pair. (function (FST pair), SND pair))
      (source_Sigma domain (\first. UNIV)) <=>
    source_inj_on function domain
Proof
  rw[source_inj_on_def, pairTheory.FORALL_PROD, source_mem_Sigma_iff]
  >> metis_tac[]
QED

Theorem source_inj_on_apsnd:
  !function domain.
    source_inj_on (\pair. (FST pair, function (SND pair)))
      (source_Sigma UNIV (\first. domain)) <=>
    source_inj_on function domain
Proof
  rw[source_inj_on_def, pairTheory.FORALL_PROD, source_mem_Sigma_iff]
  >> metis_tac[]
QED

(* src/HOL/Product_Type.thy:1226 and :1232 @ f7e02b7e: [inj_apfst] and
   [inj_apsnd], both [simp]; [inj f] abbreviates [inj_on f UNIV]. *)
Theorem source_inj_apfst:
  !function.
    source_inj_on (\pair. (function (FST pair), SND pair)) UNIV <=>
    source_inj_on function UNIV
Proof
  rw[source_inj_on_def, pairTheory.FORALL_PROD]
  >> metis_tac[]
QED

Theorem source_inj_apsnd:
  !function.
    source_inj_on (\pair. (FST pair, function (SND pair))) UNIV <=>
    source_inj_on function UNIV
Proof
  rw[source_inj_on_def, pairTheory.FORALL_PROD]
  >> metis_tac[]
QED

(* src/HOL/Set.thy: equalityE.  SET_EQ_SUBSET states the same content as
   an equivalence, which the claset cannot take as an elimination rule;
   the corpus goals that name this fact need its rule shape. *)
Theorem source_equalityE:
  !left right conclusion.
    left = right ==>
    (left SUBSET right ==> right SUBSET left ==> conclusion) ==>
    conclusion
Proof
  metis_tac[pred_setTheory.SUBSET_REFL]
QED

(* Isabelle's le_funE, named by the method of Product_Type.thy:1097.  The
   order on a function into sets is pointwise, so the rule reads an
   inclusion at one argument out of the pointwise hypothesis; SUBSET_DEF
   is about membership and cannot serve as that elimination. *)
Theorem source_le_funE:
  !smaller larger item conclusion.
    (!index. smaller index SUBSET larger index) ==>
    (smaller item SUBSET larger item ==> conclusion) ==>
    conclusion
Proof
  metis_tac[]
QED

(* src/HOL/List.thy: rev_swap. *)
Theorem source_rev_swap:
  !xs ys.
    REVERSE xs = ys <=> xs = REVERSE ys
Proof
  metis_tac[listTheory.REVERSE_REVERSE]
QED

(* src/HOL/List.thy: split_list. *)
Theorem source_split_list:
  !item items.
    MEM item items ==>
    ?prefix suffix.
      items = prefix ++ item::suffix
Proof
  metis_tac[listTheory.MEM_SPLIT]
QED

(* src/HOL/List.thy: split_list_first and split_list_last. *)
Theorem source_split_list_first:
  !item items.
    MEM item items ==>
    ?prefix suffix.
      items = prefix ++ item::suffix /\
      ~MEM item prefix
Proof
  rpt gen_tac
  >> strip_tac
  >> drule_then strip_assume_tac
       (iffLR listTheory.MEM_SPLIT_APPEND_first)
  >> fs[]
  >> metis_tac[]
QED

Theorem source_split_list_last:
  !item items.
    MEM item items ==>
    ?prefix suffix.
      items = prefix ++ item::suffix /\
      ~MEM item suffix
Proof
  rpt gen_tac
  >> strip_tac
  >> drule_then strip_assume_tac
       (iffLR listTheory.MEM_SPLIT_APPEND_last)
  >> fs[]
  >> metis_tac[]
QED

(* src/HOL/List.thy: split_list_prop. *)
Theorem source_split_list_prop:
  !items predicate.
    (?item. MEM item items /\ predicate item) ==>
    ?prefix item suffix.
      items = prefix ++ item::suffix /\ predicate item
Proof
  metis_tac[listTheory.MEM_SPLIT]
QED

(* src/HOL/List.thy: split_list_first_prop. *)
Theorem source_split_list_first_prop:
  !items predicate.
    (?item. MEM item items /\ predicate item) ==>
    ?prefix item suffix.
      items = prefix ++ item::suffix /\
      predicate item /\
      (!earlier. MEM earlier prefix ==> ~predicate earlier)
Proof
  gen_tac
  >> Induct_on `items`
  >- simp[]
  >> rpt gen_tac
  >> Cases_on `predicate h`
  >- (strip_tac
      >> map_every qexists_tac [`[]`, `h`, `items`]
      >> simp[])
  >> strip_tac
  >> qpat_x_assum `!predicate. _`
       (qspec_then `predicate` mp_tac)
  >> impl_tac
  >- (qexists_tac `item`
      >> conj_tac
      >- (Cases_on `item = h` >> fs[])
      >> fs[])
  >> strip_tac
  >> rename [`items = prefix ++ chosen::suffix`]
  >> map_every qexists_tac [`h::prefix`, `chosen`, `suffix`]
  >> simp[]
  >> metis_tac[]
QED

(* src/HOL/List.thy: split_list_last_prop. *)
Theorem source_split_list_last_prop:
  !items predicate.
    (?item. MEM item items /\ predicate item) ==>
    ?prefix item suffix.
      items = prefix ++ item::suffix /\
      predicate item /\
      (!later. MEM later suffix ==> ~predicate later)
Proof
  gen_tac
  >> Induct_on `items`
  >- simp[]
  >> rpt gen_tac
  >> Cases_on `?item. MEM item items /\ predicate item`
  >- (strip_tac
      >> qpat_x_assum `!predicate. _`
           (qspec_then `predicate` mp_tac)
      >> impl_tac
      >- simp[]
      >> strip_tac
      >> rename [`items = prefix ++ chosen::suffix`]
      >> map_every qexists_tac [`h::prefix`, `chosen`, `suffix`]
      >> simp[])
  >> strip_tac
  >> map_every qexists_tac [`[]`, `h`, `items`]
  >> fs[]
  >> metis_tac[]
QED

(* src/HOL/List.thy:1183 and 1197 @ f7e02b7e: map_inj_on and
   map_injective. *)
Theorem source_map_inj_on:
  !function xs ys.
    MAP function xs = MAP function ys ==>
    source_inj_on function (LIST_TO_SET xs UNION LIST_TO_SET ys) ==>
    xs = ys
Proof
  rpt strip_tac
  >> irule listTheory.INJ_MAP_EQ
  >> qexists_tac `function`
  >> rw[pred_setTheory.INJ_DEF]
  >> fs[source_inj_on_def]
QED

Theorem source_map_injective:
  !function xs ys.
    MAP function xs = MAP function ys ==>
    source_inj_on function UNIV ==>
    xs = ys
Proof
  rpt strip_tac
  >> irule source_map_inj_on
  >> fs[source_inj_on_def]
  >> metis_tac[]
QED

(* src/HOL/List.thy:1204 and 1207 @ f7e02b7e: inj_mapI and inj_mapD. *)
Theorem source_inj_mapI:
  !function.
    source_inj_on function UNIV ==>
    source_inj_on (MAP function) UNIV
Proof
  rw[source_inj_on_def]
  >> irule source_map_injective
  >> qexists_tac `function`
  >> rw[source_inj_on_def]
QED

Theorem source_inj_mapD:
  !function.
    source_inj_on (MAP function) UNIV ==>
    source_inj_on function UNIV
Proof
  simp[source_inj_on_def]
  >> rpt strip_tac
  >> rename [`function left = function right`]
  >> qpat_x_assum
       `!xs ys. MAP function xs = MAP function ys ==> xs = ys`
       (qspecl_then [`[left]`, `[right]`] mp_tac)
  >> simp[]
QED

(* src/HOL/Fun.thy:218 and 228 @ f7e02b7e: inj_onI and inj_onD. *)
Theorem source_inj_onI:
  !function source.
    (!left right.
       left IN source ==>
       right IN source ==>
       function left = function right ==>
       left = right) ==>
    source_inj_on function source
Proof
  simp[source_inj_on_def]
QED

Theorem source_inj_onD:
  !function source left right.
    source_inj_on function source ==>
    function left = function right ==>
    left IN source ==>
    right IN source ==>
    left = right
Proof
  metis_tac[source_inj_on_def]
QED

(* The facts about [inj_on] that src/HOL @ f7e02b7e declares simp or
   iff: List.thy:852 [inj_on_Cons1] and :1201 [inj_map_eq_map] simp,
   List.thy:1210 [inj_map] and :1292 [inj_on_rev] iff, and Map.thy:394
   [inj_on_map_add_dom] iff.  [inj f] is [inj_on f UNIV], and Map.thy's
   [dom m] is written as the translation writes it. *)
Theorem source_inj_on_Cons1:
  !head domain. source_inj_on (CONS head) domain
Proof
  rw[source_inj_on_def]
QED

Theorem source_inj_map_eq_map:
  !function xs ys.
    source_inj_on function UNIV ==>
    (MAP function xs = MAP function ys <=> xs = ys)
Proof
  metis_tac[source_map_injective]
QED

Theorem source_inj_map:
  !function.
    source_inj_on (MAP function) UNIV <=> source_inj_on function UNIV
Proof
  metis_tac[source_inj_mapI, source_inj_mapD]
QED

Theorem source_inj_on_rev:
  !domain. source_inj_on REVERSE domain
Proof
  rw[source_inj_on_def]
QED

Theorem source_inj_on_map_add_dom:
  !left right.
    source_inj_on (source_map_add left right)
      ((\func key. func key <> NONE) right) <=>
    source_inj_on right ((\func key. func key <> NONE) right)
Proof
  rw[source_inj_on_def, source_map_add_def, IN_DEF]
  >> eq_tac
  >> rpt strip_tac
  >> first_x_assum irule
  >> Cases_on `right left'`
  >> Cases_on `right right'`
  >> fs[]
QED

(* src/HOL/List.thy: Cons_eq_append_conv. *)
Theorem source_Cons_eq_append_conv:
  !head tail left right.
    (head::tail = left ++ right <=>
     left = [] /\ head::tail = right \/
     ?left_tail.
       head::left_tail = left /\ tail = left_tail ++ right)
Proof
  Cases_on `left`
  >> simp[]
QED

(* src/HOL/List.thy: concat_eq_concat_iff. *)
Theorem source_concat_eq_concat_iff:
  !xs ys.
    (!pair.
       pair IN LIST_TO_SET (ZIP (xs, ys)) ==>
       UNCURRY (\left right. LENGTH left = LENGTH right) pair) ==>
    LENGTH xs = LENGTH ys ==>
    (FLAT xs = FLAT ys <=> xs = ys)
Proof
  Induct
  >> Cases_on `ys`
  >> simp[boolTheory.DISJ_IMP_THM,
          boolTheory.FORALL_AND_THM,
          listTheory.APPEND_11_LENGTH]
QED

(* src/HOL/List.thy: concat_eq_appendD. *)
Theorem source_concat_eq_appendD:
  !xss ys zs.
    FLAT xss = ys ++ zs ==>
    xss <> [] ==>
    ?xss1 xs xs' xss2.
      xss = xss1 ++ (xs ++ xs')::xss2 /\
      ys = FLAT xss1 ++ xs /\
      zs = xs' ++ FLAT xss2
Proof
  rpt gen_tac
  >> strip_tac
  >> qpat_x_assum `FLAT xss = ys ++ zs` mp_tac
  >> simp[listTheory.FLAT_EQ_APPEND]
  >> strip_tac
  >> strip_tac
  >- (Cases_on `p` using listTheory.SNOC_CASES
      >- (fs[]
          >> Cases_on `s`
          >> fs[]
          >> map_every qexists_tac [`[]`, `h`, `t`]
          >> simp[])
      >> fs[listTheory.SNOC_APPEND]
      >> map_every qexists_tac [`l`, `x`, `[]`, `s`]
      >> simp[])
  >> map_every qexists_tac [`p`, `ip`, `is`, `s`]
  >> simp[]
QED

(* src/HOL/List.thy: filter_eq_ConsD. *)
Theorem source_filter_eq_ConsD:
  !predicate items head tail.
    FILTER predicate items = head::tail ==>
    ?prefix suffix.
      items = prefix ++ head::suffix /\
      (!item. MEM item prefix ==> ~predicate item) /\
      predicate head /\
      tail = FILTER predicate suffix
Proof
  rpt gen_tac
  >> strip_tac
  >> drule_then strip_assume_tac
       (iffLR listTheory.FILTER_EQ_CONS)
  >> rename [`items = prefix ++ [head] ++ suffix`]
  >> qexists_tac `prefix`
  >> qexists_tac `suffix`
  >> fs[listTheory.FILTER_EQ_NIL,
        listTheory.EVERY_MEM]
QED

(* src/HOL/Set.thy: Diff_eq [symmetric]. *)
Theorem source_Diff_eq_symmetric:
  !left right.
    left INTER COMPL right = left DIFF right
Proof
  simp[pred_setTheory.EXTENSION,
       pred_setTheory.DIFF_DEF]
QED

(* src/HOL/List.thy:3324 @ f7e02b7e: [minus_set_fold], Isabelle's
   [Set.remove x A] being [A - {x}]. *)
Theorem source_minus_set_fold:
  !source items.
    source DIFF LIST_TO_SET items =
    source_fold (\item remaining. remaining DELETE item) items source
Proof
  Induct_on `items`
  >> simp[source_fold_def, pred_setTheory.DIFF_INSERT]
QED

(* src/HOL/Set.thy:1251 and :1256 @ f7e02b7e: [insert_disjoint] and
   [disjoint_insert], both declared simp.  pred_set states the same
   facts only through DISJOINT, which the translation of Isabelle's
   [disjnt] uses, so they are restated here in the intersection
   vocabulary Isabelle states them in. *)
Theorem source_insert_disjoint:
  (!a A B. (a INSERT A) INTER B = {} <=> a NOTIN B /\ A INTER B = {}) /\
  (!a A B. {} = (a INSERT A) INTER B <=> a NOTIN B /\ {} = A INTER B)
Proof
  simp[pred_setTheory.EXTENSION] >> metis_tac[]
QED

Theorem source_disjoint_insert:
  (!a A B. B INTER (a INSERT A) = {} <=> a NOTIN B /\ B INTER A = {}) /\
  (!b A B. {} = A INTER (b INSERT B) <=> b NOTIN A /\ {} = A INTER B)
Proof
  simp[pred_setTheory.EXTENSION] >> metis_tac[]
QED

(* src/HOL/Set.thy:1841 @ f7e02b7e: [the_elem X = (THE x. X = {x})],
   with THE read as Hilbert choice. *)
Definition source_the_elem_def:
  source_the_elem X = @x. X = {x}
End

(* src/HOL/Set.thy:1844 @ f7e02b7e: [the_elem_eq], declared simp. *)
Theorem source_the_elem_eq:
  !x. source_the_elem {x} = x
Proof
  simp[source_the_elem_def]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/Set.thy, [image_constant].  It carries the membership
   premise; the unconditional [image_constant_conv], which is what
   pred_set$IMAGE_CONST states, is a different lemma. *)
Theorem source_image_constant:
  !value set (constant : 'b).
    value IN set ==> IMAGE (\x. constant) set = {constant}
Proof
  simp[pred_setTheory.EXTENSION]
  >> metis_tac[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy, [set_replicate_conv_if].  The set, not the
   membership: the membership form is [in_set_replicate], which is the
   goal of [list_L5001_in_set_replicate]. *)
Theorem source_set_replicate_conv_if:
  !n (value : 'a).
    LIST_TO_SET (REPLICATE n value) = if n = 0 then {} else {value}
Proof
  Induct
  >> simp[rich_listTheory.REPLICATE]
  >> rw[]
  >> fs[]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy, [distinct_zipI1].  Isabelle's [zip] truncates and
   so does HOL4's, so no length condition is needed;
   list$ALL_DISTINCT_ZIP carries one. *)
Theorem source_mem_zip_left:
  !xs (ys : 'b list) left right.
    MEM (left, right) (ZIP (xs, ys)) ==> MEM left xs
Proof
  Induct
  >- simp[listTheory.ZIP_def]
  >> rpt gen_tac
  >> Cases_on `ys`
  >> simp[listTheory.ZIP_def]
  >> metis_tac[]
QED

Theorem source_distinct_zipI1:
  !xs (ys : 'b list).
    ALL_DISTINCT xs ==> ALL_DISTINCT (ZIP (xs, ys))
Proof
  Induct
  >- simp[listTheory.ZIP_def]
  >> gen_tac
  >> Cases_on `ys`
  >> simp[listTheory.ZIP_def]
  >> rpt strip_tac
  >> metis_tac[source_mem_zip_left]
QED

(* Isabelle/HOL f7e02b7e1f311d9c41ee075d22ff788b3e0de6db,
   src/HOL/List.thy, [butlast_append].  Unconditional, with the case
   split on the right; rich_list$FRONT_APPEND_NOT_NIL is only the
   second branch. *)
Theorem source_butlast_append:
  !xs ys : 'a list.
    FRONT (xs ++ ys) = if ys = [] then FRONT xs else xs ++ FRONT ys
Proof
  rw[rich_listTheory.FRONT_APPEND_NOT_NIL]
QED

(* Isabelle/HOL src/HOL/Product_Type.thy:782, [curry_def].  Isabelle
   defines the constant unapplied -- [curry = (%c x y. c (x, y))] --
   where HOL4's [CURRY_DEF] states the applied equation, which is
   L785's goal.  Rendered as HOL4 defines it, the citation a method
   names is the goal it is cited for and is withheld; rendered as the
   source states it, unfolding the constant leaves a beta redex and the
   goal follows from it. *)
Theorem source_curry_def:
  pair$CURRY = \function first second. function (first, second)
Proof
  simp[FUN_EQ_THM, pairTheory.CURRY_DEF]
QED

(* Isabelle/HOL src/HOL/Nat.thy:712, [gr0_conv_Suc].  An equivalence
   between a positivity and the successor form of the same number.
   HOL4's [num_CASES] is the case split, which states neither side of
   it: a method that rewrites with the equivalence turns a positivity
   assumption into the successor form, where a case split offers two
   branches and leaves the positivity to refute the zero one. *)
Theorem source_gr0_conv_Suc:
  !number. 0 < number <=> ?predecessor. number = SUC predecessor
Proof
  Cases >> simp[]
QED

(* Isabelle/HOL src/HOL/List.thy:1808 @ f7e02b7e: [primrec partition],
   whose equations List.thy:1843 takes back out of the simpset. *)
Definition source_partition_def:
  (source_partition predicate ([] : 'a list) = ([], [])) /\
  (source_partition predicate (head::tail) =
     let (yes, no) = source_partition predicate tail in
       if predicate head then (head::yes, no) else (yes, head::no))
End

(* List.thy:1814 [partition_filter1]. *)
Theorem source_partition_filter1:
  !predicate xs.
    FST (source_partition predicate xs) = FILTER predicate xs
Proof
  gen_tac
  >> Induct
  >> rw[source_partition_def, pairTheory.UNCURRY]
QED

(* List.thy:1817 [partition_filter2]; Isabelle's [Not] is [$~]. *)
Theorem source_partition_filter2:
  !predicate xs.
    SND (source_partition predicate xs) =
    FILTER ($~ o predicate) xs
Proof
  gen_tac
  >> Induct
  >> rw[source_partition_def, pairTheory.UNCURRY]
QED

(* List.thy:1838 [partition_filter_conv], declared simp. *)
Theorem source_partition_filter_conv:
  !predicate xs.
    source_partition predicate xs =
    (FILTER predicate xs, FILTER ($~ o predicate) xs)
Proof
  metis_tac[pairTheory.PAIR, source_partition_filter1,
            source_partition_filter2]
QED

(* List.thy:3164 @ f7e02b7e [list_all2_eq], pointwise and from the
   equation to the relation, as Isabelle states it. *)
Theorem source_list_all2_eq:
  !xs ys. xs = ys <=> LIST_REL $= xs ys
Proof
  simp[listTheory.LIST_REL_eq]
QED
