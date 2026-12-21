Theory clasimpSimp
Ancestors
  clasetSeed
Libs
  clasimpLib iffTestSupport

fun fail message = failer "clasimp_simp test" message

(* [clasimp_simp] installs a rewrite in clasimp_ss and leaves srw_ss
   alone.  The view below reads its subject through [clasimp_simp_wrap];
   only clasimp's simpset may take that reading. *)
Definition clasimp_simp_wrap_def:
  clasimp_simp_wrap (p : bool) = ~p
End

Definition clasimp_simp_view_def:
  clasimp_simp_view (p : bool) = ~p
End

Theorem clasimp_simp_rule[clasimp_simp]:
  !p. clasimp_simp_wrap p <=> clasimp_simp_view p
Proof
  simp[clasimp_simp_wrap_def, clasimp_simp_view_def]
QED

fun reads_in ss source target =
  aconv
    (boolSyntax.rhs (concl (Conv.QCONV (simpLib.SIMP_CONV ss []) source)))
    target

fun clasimp_reads source target =
  reads_in (clasimpLib.clasimp_ss ()) source target

fun srw_reads source target =
  reads_in (BasicProvers.srw_ss ()) source target

val _ =
  if not (clasimp_reads ``clasimp_simp_wrap p`` ``clasimp_simp_view p``)
  then fail "a clasimp_simp declaration did not reach clasimp_ss"
  else if srw_reads ``clasimp_simp_wrap p`` ``clasimp_simp_view p``
  then fail "a clasimp_simp declaration reached srw_ss"
  else ()

(* A retraction removes the declaration it names and no other. *)
Definition clasimp_simp_spare_def:
  clasimp_simp_spare (p : bool) = ~p
End

Theorem clasimp_simp_spare_rule[clasimp_simp]:
  !p. clasimp_simp_spare p <=> clasimp_simp_view p
Proof
  simp[clasimp_simp_spare_def, clasimp_simp_view_def]
QED

val _ =
  if not (clasimp_reads ``clasimp_simp_spare p`` ``clasimp_simp_view p``)
  then fail "a second clasimp_simp declaration was not live"
  else ()

val _ = clasimpLib.remove_clasimp_simp "clasimp_simp_spare_rule"

val _ =
  if clasimp_reads ``clasimp_simp_spare p`` ``clasimp_simp_view p``
  then fail "remove_clasimp_simp left the retracted rewrite behind"
  else if not (clasimp_reads ``clasimp_simp_wrap p`` ``clasimp_simp_view p``)
  then fail "remove_clasimp_simp dropped a declaration it does not name"
  else ()
