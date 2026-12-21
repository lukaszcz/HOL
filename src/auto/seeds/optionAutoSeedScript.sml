Theory optionAutoSeed
Ancestors
  option
Libs
  clasetLib clasimpLib

(* src/HOL/Option.thy:33-36 @ f7e02b7e.  [not_None_eq] is declared [iff]
   there.  Its left side reads an arbitrary option through a constructor,
   so under HOL4's outermost-first traversal it would fire above every
   rule about the subject's own head; Isabelle's innermost-first order
   never offers it a subject that is not already normal.  [iff_bottom_up]
   is [iff] with the rewrite in the reducer the traversal reaches last,
   which is that order. *)
Theorem OPTION_NOT_NONE_EXISTS[iff_bottom_up]:
  !x. x <> NONE <=> ?y. x = SOME y
Proof
  Cases_on `x` >> simp []
QED

Theorem OPTION_ALL_NOT_SOME[iff]:
  !x. (!y. x <> SOME y) <=> x = NONE
Proof
  Cases_on `x` >> simp []
QED

(* src/HOL/Option.thy:105-111 @ f7e02b7e *)
Theorem OPTION_MAP_EQ_NONE_AUTO[iff] =
  CONJUNCT1 optionTheory.OPTION_MAP_EQ_NONE_both_ways

Theorem NONE_EQ_OPTION_MAP_AUTO[iff] =
  CONJUNCT2 optionTheory.OPTION_MAP_EQ_NONE_both_ways

(* src/HOL/Option.thy:111 @ f7e02b7e.  [map_option_eq_Some] is iff, and
   states the mapped value on the left of its equation. *)
Theorem OPTION_MAP_EQ_SOME_AUTO[iff]:
  !f x y. OPTION_MAP f x = SOME y <=> ?z. x = SOME z /\ f z = y
Proof
  rpt gen_tac
  >> Cases_on `x`
  >> simp[]
  >> metis_tac[]
QED

(* src/HOL/Option.thy:91 @ f7e02b7e.  [ospec] is dest. *)
Theorem OPTION_ALL_SOME_D_AUTO[dest]:
  !P option value. OPTION_ALL P option ==> option = SOME value ==> P value
Proof
  rw [] >> fs []
QED

(* src/HOL/Option.thy:220,223 @ f7e02b7e. *)
Theorem OPTION_BIND_SOME_RIGHT_AUTO[simp]:
  !option. OPTION_BIND option SOME = option
Proof
  Cases >> rw []
QED

Theorem OPTION_BIND_ASSOC_AUTO[simp]:
  !option f g.
    OPTION_BIND (OPTION_BIND option f) g =
    OPTION_BIND option (\value. OPTION_BIND (f value) g)
Proof
  Cases >> rw []
QED
