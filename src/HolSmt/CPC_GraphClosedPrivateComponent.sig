(* Optional actual closed-constructor rung; no descriptor/Source authority. *)
signature CPC_GraphClosedPrivateComponent =
sig
  val admit : int -> Term.term -> bool
end
