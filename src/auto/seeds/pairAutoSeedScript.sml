Theory pairAutoSeed
Ancestors
  pair
Libs
  clasetLib clasimpLib

(* src/HOL/Product_Type.thy:520,524 @ f7e02b7e.  [split_paired_All] and
   [split_paired_Ex] are simp there and declared to no simpset here, so
   a quantifier over a pair is never taken apart.  Declared [iff] and
   not [simp]: as a rewrite it fires on every pair quantifier, and
   translated goals quantify over pairs constantly.  As an iff rule it
   reaches the classical search, which applies it to a goal rather than
   to every subterm. *)
Theorem FORALL_PROD_AUTO[iff] = pairTheory.FORALL_PROD
Theorem EXISTS_PROD_AUTO[iff] = pairTheory.EXISTS_PROD

(* src/HOL/Product_Type.thy:596-637 @ f7e02b7e.  A paired abstraction
   applied to a pair the goal does not spell.  The rewrite reads it as
   a statement about every pair the argument can be.  The claset proves
   it that way ([case_prodI2] [intro!]), but takes it apart as Isabelle
   does ([case_prodE] [elim!]), naming the pair's components: read as a
   universal, a hypothesis needs a witness for each component, which
   the tableau cannot supply, so it lost [UNCURRY c p ==> ?x y. c x y],
   the seeds test "a paired abstraction names its components". *)
Theorem UNCURRY_AUTO_IFF[simp]:
  !c p. UNCURRY c p <=> !x y. p = (x,y) ==> c x y
Proof
  Cases_on `p` >> simp [UNCURRY_DEF]
QED

Theorem UNCURRY_I_AUTO[sintro]:
  !c p. (!x y. p = (x,y) ==> c x y) ==> UNCURRY c p
Proof
  REWRITE_TAC [UNCURRY_AUTO_IFF]
QED

Theorem UNCURRY_E_AUTO[selim]:
  !c p conclusion.
    UNCURRY c p ==> (!x y. p = (x,y) ==> c x y ==> conclusion) ==>
    conclusion
Proof
  Cases_on `p` >> simp [UNCURRY_DEF]
QED

(* src/HOL/Product_Type.thy:600,607 @ f7e02b7e.  Isabelle states
   [case_prodI2'] and [case_prodE'] separately from the rules above,
   and declares both safe, because a paired abstraction can be applied
   to further arguments: the rules above are about a proposition and
   these about a predicate.  The two do not overlap -- [UNCURRY c p]
   there is a boolean and here it is a function. *)
Theorem UNCURRY_APPLIED_AUTO_IFF[simp]:
  !c p z. UNCURRY c p z <=> !x y. p = (x,y) ==> c x y z
Proof
  Cases_on `p` >> simp [UNCURRY_DEF]
QED

Theorem UNCURRY_APPLIED_I_AUTO[sintro]:
  !c p z. (!x y. p = (x,y) ==> c x y z) ==> UNCURRY c p z
Proof
  REWRITE_TAC [UNCURRY_APPLIED_AUTO_IFF]
QED

Theorem UNCURRY_APPLIED_E_AUTO[selim]:
  !c p z conclusion.
    UNCURRY c p z ==> (!x y. p = (x,y) ==> c x y z ==> conclusion) ==>
    conclusion
Proof
  Cases_on `p` >> simp [UNCURRY_DEF]
QED

(* src/HOL/Product_Type.thy:445,625,632,635 @ f7e02b7e.  [case_prodI]
   and [mem_case_prodI] are intro! as well: a paired abstraction at a
   pair the goal spells is its body at the pair's components, one step
   where the rules above first take the pair apart through an equation.
   Declared after them, as Isabelle postpones the two declarations, so
   that at equal weight they are tried first. *)
Theorem UNCURRY_PAIR_I_AUTO[sintro]:
  !c a b. c a b ==> UNCURRY c (a,b)
Proof
  REWRITE_TAC [UNCURRY_DEF]
QED

Theorem UNCURRY_PAIR_APPLIED_I_AUTO[sintro]:
  !c a b z. c a b z ==> UNCURRY c (a,b) z
Proof
  REWRITE_TAC [UNCURRY_DEF]
QED

(* src/HOL/Product_Type.thy:788-791 @ f7e02b7e *)
Theorem CURRY_AUTO_IFF[iff]:
  !f x y. CURRY f x y <=> f (x,y)
Proof
  simp [pairTheory.CURRY_DEF]
QED

(* src/HOL/Wellfounded.thy:1239,1291 @ f7e02b7e.  [in_lex_prod] is simp
   there and [wf_lex_prod] a safe intro, so a source proof that unfolds
   a definition built on the pair lexicographic product -- [lenlex] is
   one -- never names either.  pair states both and declares neither.

   [wf_lex_prod] is declared unsafe against Isabelle's [intro!]: the
   inversion seedAudit owes a safe intro is WF (R LEX Q) ==> WF R /\
   WF Q, which the audit's prover stack does not close. *)
Theorem LEX_APPLIED_AUTO[simp] = pairTheory.LEX_DEF_THM

Theorem WF_LEX_AUTO[intro] = pairTheory.WF_LEX

(* src/HOL/Product_Type.thy:967 @ f7e02b7e.  [swap_simp] is simp; HOL4
   defines SWAP through FST and SND and declares only their readings. *)
Theorem SWAP_PAIR_AUTO[simp]:
  !first second. SWAP (first, second) = (second, first)
Proof
  REWRITE_TAC [pairTheory.SWAP_def, pairTheory.FST, pairTheory.SND]
QED

(* src/HOL/Product_Type.thy:688 @ f7e02b7e. *)
Theorem SELECT_PAIR_EQ_AUTO[simp]:
  !x y. (@(x', y'). x = x' /\ y = y') = (x, y)
Proof
  rpt gen_tac >> irule SELECT_UNIQUE >> simp [pairTheory.FORALL_PROD] >>
  metis_tac []
QED
