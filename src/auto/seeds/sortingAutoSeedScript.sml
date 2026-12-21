Theory sortingAutoSeed
Ancestors
  sorting
Libs
  clasetLib clasimpLib

val sintro_spec =
  {kind = clasetRules.Intro, safe = true, prio = NONE}
val intro_spec =
  {kind = clasetRules.Intro, safe = false, prio = NONE}
val forward_spec =
  {kind = clasetRules.Forward, safe = false, prio = SOME 10}

(* src/HOL/List.thy:402 @ f7e02b7e.  [sorted_wrt.simps(2)] is simp.
   Isabelle's sorted_wrt is all-pairs and HOL4's SORTED adjacent, so the
   all-pairs reading of a cons holds only for a transitive relation. *)
Theorem SORTED_EQ_AUTO[iff] = sortingTheory.SORTED_EQ

(* Beyond Isabelle's declarations: [sorted_append] (List.thy:6034) is
   not declared there. *)
Theorem SORTED_APPEND_AUTO[iff] = sortingTheory.SORTED_APPEND

(* HOL-Library/Multiset.thy:2010,2013,2025,2028 @ f7e02b7e.  PERM is
   Isabelle's [mset xs = mset ys]: [mset_zero_iff] and
   [mset_zero_iff_right] are simp, [mset_single_iff] and
   [mset_single_iff_right] iff, and the cons and append cancellations
   are what its simpset derives from [mset.simps] and [mset_append]. *)
Theorem PERM_NIL_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL sortingTheory.PERM_NIL))

Theorem PERM_NIL_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL sortingTheory.PERM_NIL))

Theorem PERM_SING_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL sortingTheory.PERM_SING))

Theorem PERM_SING_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL sortingTheory.PERM_SING))

Theorem PERM_CONS_IFF_AUTO[iff] = sortingTheory.PERM_CONS_IFF

Theorem PERM_APPEND_IFF_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL sortingTheory.PERM_APPEND_IFF))

Theorem PERM_APPEND_IFF_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL sortingTheory.PERM_APPEND_IFF))

val _ =
  List.app (clasetLib.export_rule sintro_spec)
    ["sorting.SORTED_NIL", "sorting.SORTED_SING", "sorting.PERM_REFL"]

(* src/HOL/List.thy:402 @ f7e02b7e again.  [sorted_wrt.simps(2)] takes a
   cons apart for any relation, and its second conjunct is that the tail
   is sorted.  HOL4's adjacent SORTED gives the all-pairs reading only of
   a transitive relation (SORTED_EQ_AUTO above); the tail's sortedness,
   which holds of every relation, is SORTED_TL, declared as the
   destruction that carries that conjunct. *)
val _ =
  clasetLib.export_rule
    {kind = clasetRules.Dest, safe = false, prio = NONE} "sorting.SORTED_TL"

(* src/HOL/List.thy:6298 and src/HOL/Library/Multiset.thy:3066 @
   f7e02b7e.  [sorted_sort] and [mset_sort] are simp: the sort of a
   list is sorted and a permutation of the list.  Main sorts by
   insertion and HOL4 by QSORT, so these are the same two facts of
   HOL4's sort. *)
Theorem QSORT_SORTED_AUTO[simp] = sortingTheory.QSORT_SORTED
Theorem QSORT_PERM_AUTO[simp] = sortingTheory.QSORT_PERM

(* Beyond Isabelle's declarations: sortedness of a filter and of a sort
   as introductions, and what sortedness and permutation carry as
   forward rules. *)
val _ =
  List.app (clasetLib.export_rule intro_spec)
    ["sorting.SORTED_FILTER", "sorting.QSORT_SORTED",
     "sorting.QSORT_PERM"]

val _ =
  List.app (clasetLib.export_rule forward_spec)
    ["sorting.SORTED_ALL_DISTINCT", "sorting.PERM_TRANS",
     "sorting.MEM_PERM", "sorting.PERM_EVERY",
     "sorting.ALL_DISTINCT_PERM", "sorting.SORTED_PERM_EQ"]

(* src/HOL/List.thy:6208 @ f7e02b7e.  [sorted_upt] is simp there.  HOL4
   states the strict form, SORTED_GENLIST_PLUS, and declares it nowhere;
   Isabelle's [sorted] is the reflexive order, which is the form a goal
   about an interval of indices arrives in. *)
Theorem SORTED_GENLIST_INTERVAL_AUTO[simp]:
  !start count. SORTED $<= (GENLIST ($+ start) count)
Proof
  rw[sortingTheory.SORTED_EL_SUC] >> simp[]
QED

(* src/HOL/List.thy:5938 @ f7e02b7e.  [sorted_wrt_take] and
   [sorted_wrt_drop] are simp there.  HOL4 states neither.  Isabelle's
   sorted_wrt is all-pairs and HOL4's SORTED adjacent, but a segment of a
   SORTED list is SORTED for the adjacent reading too, with no side
   condition on the relation. *)
Theorem SORTED_TAKE_AUTO[simp]:
  !relation elements count. SORTED relation elements ==>
                            SORTED relation (TAKE count elements)
Proof
  metis_tac[sortingTheory.SORTED_APPEND_GEN, listTheory.TAKE_DROP]
QED

Theorem SORTED_DROP_AUTO[simp]:
  !relation elements count. SORTED relation elements ==>
                            SORTED relation (DROP count elements)
Proof
  metis_tac[sortingTheory.SORTED_APPEND_GEN, listTheory.TAKE_DROP]
QED

(* src/HOL/List.thy:6276 @ f7e02b7e.  [set_sort] is
   simp; HOL4's sorts are QSORT, QSORT3 and the merge sorts. *)
Theorem SET_QSORT_AUTO[simp]:
  !R xs. set (QSORT R xs) = set xs
Proof
  rw [pred_setTheory.EXTENSION, sortingTheory.QSORT_MEM]
QED
