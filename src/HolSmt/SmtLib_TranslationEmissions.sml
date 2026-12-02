structure SmtLib_TranslationEmissions :> SmtLib_TranslationEmissions =
struct
  type options =
    {policy:SmtLib.logic_selection_policy,dialect:SmtLib.ho_dialect,
     apply_operator:SmtLib.standard27_apply_operator,get_proof:bool,
     target:{solver:string,version:string option} option}
  datatype receipt = Receipt of
    {records:SmtLib.translation_record list,
     definitions:SmtLib.emitted_definition list}
  val _ = SmtLib.goal_to_SmtLib_translation_for_solver
  fun emit (options:options) goal =
    let (* Caller cannot supply a translation, record or theorem. The fixed
           existing emitter constructs every declaration before selection. *)
        val (raw,strings) =
          SmtLib.goal_to_SmtLib_translation_for_solver options goal
        val records = SmtLib.translation_records raw
        val definitions = SmtLib.emitted_definitions_for_records records
        (* The old emitter rebuilds metadata on every records call. This
           additive result retains its ONE actual record collection so the
           exact EncodedSymbol identity survives parser and worker use. *)
        val translation : SmtLib.translation =
          {logic = #logic raw,regime = #regime raw,tydict = #tydict raw,
           tmdict = #tmdict raw,records = fn () => records,
           dropped = #dropped raw}
        val receipt = Receipt {records = records,definitions = definitions}
    in {receipt = receipt,translation = translation,strings = strings} end
  fun describe (Receipt description) = description
end
