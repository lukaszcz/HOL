(* The goals of the aesop suite's strength and Pelletier checks. *)
signature aesopCorpus =
sig
  val list_strength_smoke : (string * Term.term) list
  val pelletier_propositional_smoke : (int * Term.term) list
  val aesop_coupled_goals : (int * Abbrev.goal) list
end
