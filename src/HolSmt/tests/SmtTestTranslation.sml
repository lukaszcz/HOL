(* Test support: fixture symbols declared through a translation. *)
structure SmtTestTranslation =
struct
  (* The fixture's solver names declared the way a translation declares
     its symbols, for the checked graph proof packet parsers. *)
  fun declaring sources : SmtLib.translation =
    let val (t,_) = SmtLib.goal_to_SmtLib_translation (SOME "ALL")
          ([],boolSyntax.F)
    in {logic = #logic t,regime = #regime t,tydict = #tydict t,
        tmdict = List.foldl (fn ((name,term),d) =>
          if Redblackmap.inDomain (d,(term,0)) then d else
            Redblackmap.insert (d,(term,0),name)) (#tmdict t) sources,
        records = #records t,dropped = #dropped t} end
end
