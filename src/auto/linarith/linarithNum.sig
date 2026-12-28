signature linarithNum =
sig
  val instance : linarithData.linarith_instance

  (* True witnesses a model of the conclusions and the negated question;
     false is inconclusive. Charge before inspecting each input. *)
  val order_forest : (unit -> unit) -> Thm.thm list -> Term.term -> bool
end
