(* Optional actual public instantiation-site DATA, never Work authority. *)
signature SmtReplayInstanceObservation =
sig
  (* Exact repeated input concl+Hyp DATA; memo visits each physical term. *)
  val input_profile : Thm.thm ->
    {raw:IntInf.int,inc:IntInf.int,annotations:IntInf.int}
  val inst : (Term.term,Term.term) Lib.subst -> Thm.thm -> Thm.thm
  val inst_type : (Type.hol_type,Type.hol_type) Lib.subst -> Thm.thm -> Thm.thm
end
