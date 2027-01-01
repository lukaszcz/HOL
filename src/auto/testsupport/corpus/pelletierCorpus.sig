(* Pelletier 1--46, 52 and 62.

   The formulae follow the corrected standard formulations used by
   Isabelle/HOL's HOL/ex/Classical.thy.  In particular, 28 and 34 are
   the amended versions, and 62 is the JAR 18 (1997), page 135
   correction. *)
signature pelletierCorpus =
sig
  val pelletier_corpus : (int * Term.term) list
end
