(* Shared constructor/tester/selector syntax; no Source or proof authority. *)
signature SmtLib_GraphDatatypeParser =
sig
  (* The caller owns the active backend action and lifetime. Only fixed
     small templates are compiled. Actual operands stay carrier DATA.
     error preserves the caller's existing diagnostic origin. *)
  val install_with_policy :
    {limits:SmtReplayResourcePolicy.recipe_policy,
     error:string -> string -> exn} ->
    (Type.hol_type,string) Redblackmap.dict ->
    (unit -> SmtLib.parser_datatype_declaration list) ->
    'a SmtLib_GraphFrontend.constructed_session ->
    ('a list -> unit) -> unit
end
