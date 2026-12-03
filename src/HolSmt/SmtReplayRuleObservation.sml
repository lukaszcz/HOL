structure SmtReplayRuleObservation :> SmtReplayRuleObservation =
struct
  fun ASSUME a = Thm.ASSUME a
  fun REFL a = Thm.REFL a
  fun ALPHA a b = Thm.ALPHA a b
  fun SYM a = Thm.SYM a
  fun TRANS a b = Thm.TRANS a b
  fun EQ_MP a b = Thm.EQ_MP a b
  fun MP a b = Thm.MP a b
  fun DISCH a b = Thm.DISCH a b
  fun SPEC a b = Thm.SPEC a b
  fun AP_TERM a b = Thm.AP_TERM a b
  fun AP_THM a b = Thm.AP_THM a b
  fun MK_COMB pair = Thm.MK_COMB pair
  fun CONJ a b = Thm.CONJ a b
  fun CONJUNCT1 a = Thm.CONJUNCT1 a
  fun CONJUNCT2 a = Thm.CONJUNCT2 a
  fun DISJ1 a b = Thm.DISJ1 a b
  fun DISJ2 a b = Thm.DISJ2 a b
  fun DISJ_CASES a b c = Thm.DISJ_CASES a b c
  fun NOT_ELIM a = Thm.NOT_ELIM a
  fun CCONTR a b = Thm.CCONTR a b
  fun D_CONTR a b = Drule.CONTR a b
  fun D_EQF_ELIM a = Drule.EQF_ELIM a
  fun D_PROVE_HYP a b = Drule.PROVE_HYP a b
  fun D_SPECL a b = Drule.SPECL a b
  fun INST a b = Thm.INST a b
  fun INST_TYPE a b = Thm.INST_TYPE a b
  fun inst_ty_term (terms,types) proof =
    INST terms (INST_TYPE types proof)
end
