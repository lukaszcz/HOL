Theory stringAutoSeed
Ancestors
  string
Libs
  clasetLib clasimpLib

(* src/HOL/String.thy:87,117 @ f7e02b7e.  [of_char_eq_iff] and
   [char_of_quasi_inj] are simp there.  Isabelle's [char_of] reduces its
   argument modulo 256, so [char_of_quasi_inj] compares the arguments
   modulo 256; HOL4's CHR is specified only below 256, and CHR_11 states
   the injectivity there. *)
Theorem ORD_11_AUTO[iff] = stringTheory.ORD_11
Theorem CHR_11_AUTO[iff] = stringTheory.CHR_11

(* src/HOL/List.thy:874,958 @ f7e02b7e and HOL4's own string maps.
   Isabelle's string is a char list, with no maps between the two, so
   these are [length_0_conv] and [append_is_Nil_conv], both [iff], read
   at strings, and the injectivity and emptiness of HOL4's EXPLODE and
   IMPLODE, which are identities on char lists. *)
Theorem EXPLODE_11_AUTO[iff] = stringTheory.EXPLODE_11
Theorem IMPLODE_11_AUTO[iff] = stringTheory.IMPLODE_11

Theorem IMPLODE_EQ_EMPTYSTRING_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL stringTheory.IMPLODE_EQ_EMPTYSTRING))

Theorem IMPLODE_EQ_EMPTYSTRING_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL stringTheory.IMPLODE_EQ_EMPTYSTRING))

Theorem EXPLODE_EQ_NIL_1_AUTO[iff] =
  GEN_ALL (CONJUNCT1 (SPEC_ALL stringTheory.EXPLODE_EQ_NIL))

Theorem EXPLODE_EQ_NIL_2_AUTO[iff] =
  GEN_ALL (CONJUNCT2 (SPEC_ALL stringTheory.EXPLODE_EQ_NIL))

Theorem STRLEN_EQ_0_AUTO[iff] = stringTheory.STRLEN_EQ_0
Theorem STRCAT_EQ_EMPTY_AUTO[iff] = stringTheory.STRCAT_EQ_EMPTY

(* src/HOL/String.thy:231 and src/HOL/Finite_Set.thy:730 @ f7e02b7e.
   [char] is an instance of [enum], a subclass of [finite], whose
   [finite] fact is simp: every set of characters is finite.  HOL4
   states and declares it of the universe only, as FINITE_UNIV_char. *)
Theorem FINITE_char_AUTO[simp]:
  !characters : char set. FINITE characters
Proof
  GEN_TAC THEN MATCH_MP_TAC pred_setTheory.SUBSET_FINITE_I THEN
  Q.EXISTS_TAC `UNIV` THEN
  REWRITE_TAC [stringTheory.FINITE_UNIV_char, pred_setTheory.SUBSET_UNIV]
QED

val _ =
  List.app
    (clasetLib.export_rule
      {kind = clasetRules.Intro, safe = true, prio = NONE})
    ["string.FINITE_UNIV_char", "string.WF_char_lt"]

