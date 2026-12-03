(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphTranslation =
struct
  open SmtLib SmtLib_GraphFrontend SmtLib_GraphBackend SmtWordGraph
  structure F = SmtLib_GraphFrontend
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphTranslation"
  (* Retain the translation's actual declaration and regime contracts. *)
  fun source_declarations ({regime, tmdict, ...} : SmtLib.translation)
      : F.source_declaration list =
    Redblackmap.foldr (fn ((original, count), token, declarations) =>
      let val arity = case regime of
          SmtLib.FirstOrder => F.Exact count
        | SmtLib.HigherOrder _ => F.AtMost
            (List.length (#1 (boolSyntax.strip_fun (Term.type_of original))))
      in {token = token, original = original, arity = arity}
        :: declarations end) [] tmdict
  fun sort_dictionary_from_types tydict
      : Type.hol_type SmtLib_Parser.dict =
    Redblackmap.foldl (fn (ty, token, dictionary) =>
      Redblackmap.insert (dictionary, token,
        [SmtLib_Theories.K_zero_zero ty]))
      (Redblackmap.mkDict String.compare) tydict
  fun sort_dictionary ({tydict,...}:SmtLib.translation) =
    sort_dictionary_from_types tydict

  fun install_datatypes_with_branches (options : F.options) translation
      (session : F.session) record =
    let
      val limits =
        SmtReplayResourcePolicy.recipe_from_ints (#recipe_limits options)
    in SmtLib_GraphDatatypeParser.install_with_policy
      {limits=limits,error=ERR} (#tydict translation)
      (fn () => SmtLib.parser_datatype_declarations translation)
      session record end

  fun install_datatypes options translation session =
    install_datatypes_with_branches options translation session (fn _ => ())

  fun configured_options (base : F.options)
      (translation : SmtLib.translation) : F.configured_options =
    {base =
      {graph = #graph base, scope = #scope base, logic = #logic translation,
       sources = #sources base, sorts = sort_dictionary translation,
       import_limit = #import_limit base,
       literal_limit = #literal_limit base, binder_limit = #binder_limit base,
       recipe_limits = #recipe_limits base},
     source_declarations = source_declarations translation}

  fun create_session base translation description tokens =
    let
      val configured = configured_options base translation
      val session = F.create_configured_session configured description tokens
      val _ = install_datatypes (#base configured) translation session
    in session end

  fun install_declared_datatypes_with_policy_and_branches
      (options:F.policy_options) types declarations
      (session:F.session) record =
    SmtLib_GraphDatatypeParser.install_with_policy
      {limits= #recipe_limits options,error=ERR}
      types declarations session record

  fun install_datatypes_with_policy_and_branches options
      (translation:SmtLib.translation) session record =
    install_declared_datatypes_with_policy_and_branches options
      (#tydict translation)
      (fn () => SmtLib.parser_datatype_declarations translation)
      session record

  fun install_datatypes_with_policy options translation session =
    install_datatypes_with_policy_and_branches options translation session (fn _ => ())

  fun configured_options_with_policy (base : F.policy_options)
      (translation : SmtLib.translation) : F.policy_configured_options =
    {base =
      {graph = #graph base, scope = #scope base, logic = #logic translation,
       sources = #sources base, sorts = sort_dictionary translation,
       import_limit = #import_limit base,
       literal_limit = #literal_limit base, binder_limit = #binder_limit base,
       recipe_limits = #recipe_limits base},
     source_declarations = source_declarations translation}

  fun create_session_with_policy base translation description tokens =
    let
      val configured = configured_options_with_policy base translation
      val session = F.create_configured_session_with_policy configured description tokens
      val _ = install_datatypes_with_policy (#base configured) translation session
    in session end
end
