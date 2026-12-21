Theory clasimpSimpChild
Ancestors
  clasimpSimp
Libs
  clasimpLib iffTestSupport

fun fail message = failer "clasimp_simp child test" message

fun reads_in ss source target =
  aconv
    (boolSyntax.rhs (concl (Conv.QCONV (simpLib.SIMP_CONV ss []) source)))
    target

(* A descendant replays the parent's declarations: the kept one is in
   clasimp_ss and still not in srw_ss, and the retracted one stays out. *)
val _ =
  if not (reads_in (clasimpLib.clasimp_ss ())
            ``clasimp_simp_wrap p`` ``clasimp_simp_view p``)
  then fail "the reloaded child lost the inherited rewrite"
  else if reads_in (BasicProvers.srw_ss ())
            ``clasimp_simp_wrap p`` ``clasimp_simp_view p``
  then fail "the inherited rewrite reached the child's srw_ss"
  else if reads_in (clasimpLib.clasimp_ss ())
            ``clasimp_simp_spare p`` ``clasimp_simp_view p``
  then fail "replay restored the retracted rewrite"
  else ()
