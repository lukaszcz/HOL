signature linarithNum =
sig
  val instance : linarithData.linarith_instance

  (* True witnesses a model of the conclusions and the negated question;
     false is inconclusive. Charge before inspecting each input. *)
  val order_forest : (unit -> unit) -> Thm.thm list -> Term.term -> bool

  (* With just the stock instance, allow unit successor offsets.
     [growing] forbids reflexive rows, so every accepted comparison
     introduces a new vertex. *)
  val shifted_forest : {growing : bool} -> (unit -> unit) ->
                       Thm.thm list -> Term.term -> bool
end
