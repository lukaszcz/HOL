(* Copyright (c) 2026 The HOL4 contributors. *)

signature CPC_StringLaw =
sig
  val handles : CPC_Proof.law -> bool
  val theorems : CPC_Proof.law -> Thm.thm list
  val prove : CPC_Proof.law -> (unit -> int option * int option) ->
    Thm.thm list -> Term.term list -> Thm.thm
end
