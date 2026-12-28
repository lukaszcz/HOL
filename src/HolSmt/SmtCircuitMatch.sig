(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtCircuitMatch =
sig
  (* Equations define fresh Boolean or word variables in dependency order.
     The proof may use a subset of those equations as hypotheses. *)
  val prove : {definitions : Term.term list, goal : Term.term} -> Thm.thm

  val prove_in : SmtWordGraph.context ->
    {definitions : Term.term list, goal : Term.term} -> Thm.thm

  (* Simulation is an ordering hint for competing circuit interpretations. *)
  val unmatched : {definitions : Term.term list, goal : Term.term} -> int
end
