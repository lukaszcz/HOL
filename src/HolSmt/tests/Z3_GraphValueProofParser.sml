(* Only carrier ownership differs; the proof grammar remains shared. *)
structure Z3_GraphValueProofParser :> Z3_GraphValueProofParser =
struct
  structure W = SmtReplayInvocationWork
  structure PV = SmtLib_GraphParserValue
  structure P = SmtLib_Parser
  structure Z = Z3_GraphProofParser
  type proof = PV.value Z.constructed_proof

  fun create_packet_with_policy_from_input expected options metadata
      requested_version input =
    ((let
      val version = Z3_Proof.resolve_version requested_version
      val tokenizer = P.make_proof_input_tokenizer input
      val description = Z.policy_description version
      fun parse (factory:SmtLib_GraphValueTranslation.session) =
        let
          val context = #context factory
          val observations:PV.value Z.policy_observations =
            {type_of=PV.type_of context,same_identity=op=}
          fun complete tokens =
            case (SOME (tokens ()) handle P.ProofEOF => NONE) of
                NONE => ()
              | SOME _ => raise Z.ERR "parse" "trailing Z3 proof syntax"
          fun publish {reader=_,proof:proof,requested_version=_,close} =
            {proof=proof,close=close}:proof SmtLib_GraphValueProof.parsed
        in Z.create_using_with_policy_token_factory_for_backend observations
          publish (fn _ => fn _ => fn _ => #session factory) options
          requested_version (fn () => tokenizer) complete end
    in SmtLib_GraphValueProof.create expected
      {options=options,metadata=metadata,description=description,
       requested_version=requested_version,tokens=tokenizer} parse end)
     handle primary => (W.close expected;raise primary))
end
