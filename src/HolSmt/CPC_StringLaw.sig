(* Copyright (c) 2026 The HOL4 contributors. *)

signature CPC_StringLaw =
sig
  val handles : CPC_Proof.law -> bool
  val theorems : CPC_Proof.law -> Thm.thm list
  val prove : CPC_Proof.law ->
    {concat_endpoints : unit -> CPC_Proof.term_provenance *
                                 CPC_Proof.term_provenance,
     record_concat : CPC_Proof.located_term -> unit} ->
    Thm.thm list -> Term.term list -> Thm.thm
end
