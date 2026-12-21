structure SmtLib_CollectionApplicationAnalysis :>
  SmtLib_CollectionApplicationAnalysis =
struct
  type 'term operations =
    {same : 'term * 'term -> bool,
     type_of : 'term -> Type.hol_type,
     is_variable : 'term -> bool,
     is_constant : 'term -> bool,
     declared_const_arity : 'term -> int,
     strip_comb : 'term -> 'term * 'term list,
     dest_comb : 'term -> 'term * 'term,
     is_abstraction : 'term -> bool,
     dest_abs : 'term -> 'term * 'term,
     dest_cond : 'term -> ('term * 'term * 'term) option}

  fun member (operations : 'term operations) term terms =
    List.exists (fn saved => (#same operations) (term,saved)) terms

  (* A conditional's guard selects a producer but cannot supply its value.
     Keep other dependencies, including those in applied arguments and
     abstraction bodies, with their lexical scopes. *)
  fun producer_variables (operations : 'term operations) term =
    let
      fun visit bound current variables =
        if (#is_variable operations) current then
          if member operations current bound orelse
             member operations current variables then variables
          else current :: variables
        else if (#is_abstraction operations) current then
          let val (variable,body) = (#dest_abs operations) current
          in visit (variable :: bound) body variables end
        else case Lib.total (#dest_comb operations) current of
          SOME (function, argument) =>
            (case (#dest_cond operations) current of
               SOME (_,yes,no) => visit bound no (visit bound yes variables)
             | NONE => visit bound argument (visit bound function variables))
        | NONE => variables
    in visit [] term [] end

  fun ordinary_symbol_application (operations : 'term operations) function =
    let val (head,applied) = (#strip_comb operations) function
    in (#is_variable operations) head orelse
      ((#is_constant operations) head andalso
       List.length applied < (#declared_const_arity operations) head)
    end

  fun collection_parameter_index (operations : 'term operations)
      function argument variable =
    let
      val residual_type = (#type_of operations) function
      val argument_type = (#type_of operations) argument
      fun find index ty =
        if Type.compare (ty,residual_type) = EQUAL then
          case Lib.total Type.dom_rng ty of
            SOME (domain,_) =>
              if Type.compare (domain,argument_type) = EQUAL then SOME index
              else NONE
          | NONE => NONE
        else
          case Lib.total Type.dom_rng ty of
            SOME (_,range) => find (index + 1) range
          | NONE => NONE
    in find 0 ((#type_of operations) variable) end

  fun computed_pairs_with (operations : 'term operations) is_marked term =
    case Lib.total (#dest_comb operations) term of
      SOME (function,argument) =>
        if is_marked argument andalso
           not (ordinary_symbol_application operations function) then
          List.mapPartial (fn variable =>
            Option.map (fn index => (variable,index,argument))
              (collection_parameter_index operations function argument
                variable)) (producer_variables operations function)
        else []
    | NONE => []

  fun computed_applications_with operations is_marked subterms =
    List.concat (List.map (computed_pairs_with operations is_marked) subterms)

  fun scan_mixed_argument (operations : 'term operations) shares observe subterms =
    let
      fun scan_arguments _ _ [] rest = scan_terms rest
        | scan_arguments record index (argument :: arguments) rest =
            record (index,argument) orelse
            scan_arguments record (index + 1) arguments rest
      and scan_terms [] = false
        | scan_terms (subterm :: rest) =
            case (#strip_comb operations) subterm of
              (_,[]) => scan_terms rest
            | (function,arguments) =>
                if ((#is_variable operations) function orelse
                    (#is_constant operations) function) andalso
                   shares (subterm, function) then
                  scan_arguments (observe function) 0 arguments rest
                else scan_terms rest
    in
      scan_terms subterms
    end

  fun has_mixed_argument_with operations compare key shares is_marked subterms =
    let
      val positions = ref (Redblackmap.mkDict (Lib.pair_compare
        (compare,Int.compare)))
      fun observe function =
        let val function_key = key function in
          fn (index,argument) =>
            let
              val position = (function_key,index)
              val marked = is_marked argument
            in
              case Redblackmap.peek (!positions,position) of
                SOME saved => saved <> marked
              | NONE =>
                  (positions := Redblackmap.insert
                    (!positions,position,marked); false)
            end
        end
    in
      scan_mixed_argument operations shares observe subterms
    end

  fun scan_bound_application (operations : 'term operations)
      memoize {check_marked_results} is_marked roots =
    let
      fun strict_result_type result ty =
        case Lib.total Type.dom_rng ty of
          SOME (_, range) => Type.compare (range, result) = EQUAL orelse
            strict_result_type result range
        | NONE => false
      fun computed_bound_result bound term =
        case Lib.total (#dest_comb operations) term of
          SOME (function, _) =>
            not (ordinary_symbol_application operations function) andalso
            List.exists (fn variable =>
              member operations variable bound andalso
              strict_result_type ((#type_of operations) term)
                ((#type_of operations) variable))
              (producer_variables operations function)
        | NONE => false
      fun marked_application_prefix marked term =
        case Lib.total (#dest_comb operations) term of
          SOME (function, _) =>
            marked term orelse marked_application_prefix marked function
        | NONE => false
      fun visit bound term =
        memoize bound term (fn () =>
          if (#is_abstraction operations) term then
            let val (variable,body) = (#dest_abs operations) term
            in visit (variable :: bound) body end
          else
            let
              val (function,arguments) = (#strip_comb operations) term
              val applies_bound =
                List.exists (fn variable =>
                  (#same operations) (function,variable)) bound
              val has_collection_argument = List.exists is_marked arguments
              fun computed_applies_bound prefix =
                List.exists (fn (variable,_,_) =>
                  member operations variable bound)
                  (computed_pairs_with operations is_marked prefix)
            in
              (applies_bound andalso has_collection_argument) orelse
              marked_application_prefix computed_applies_bound term orelse
              (check_marked_results andalso
               (if applies_bound then marked_application_prefix is_marked term
                else marked_application_prefix
                  (fn prefix => is_marked prefix andalso
                    computed_bound_result bound prefix) term))
              orelse
              (check_marked_results andalso
               (#is_abstraction operations) function andalso
               visit bound function) orelse
              List.exists (visit bound) arguments
            end)
    in List.exists (visit []) roots end

  fun has_bound_application_with operations is_marked roots =
    scan_bound_application operations
      (fn _ => fn _ => fn compute => compute ()) is_marked roots

  datatype collection_kind = Set | Bag
  type 'term signature_witnesses =
    {arguments : (int, 'term * collection_kind) Redblackmap.dict,
     results : (int, 'term) Redblackmap.dict,
     last_argument : int, last_result : int}
  type 'term contextual_signatures =
    ('term, 'term signature_witnesses) Redblackmap.dict

  fun empty_contextual_signatures compare = Redblackmap.mkDict compare
  fun empty_witnesses () =
    {arguments = Redblackmap.mkDict Int.compare,
     results = Redblackmap.mkDict Int.compare,
     last_argument = ~1, last_result = 0}

  fun contextual_argument (signatures : 'term contextual_signatures)
      head index =
    case Redblackmap.peek (signatures, head) of
      SOME {arguments, ...} =>
        Option.map #1 (Redblackmap.peek (arguments, index))
    | NONE => NONE

  fun contextual_result (signatures : 'term contextual_signatures)
      head index =
    case Redblackmap.peek (signatures, head) of
      SOME {results, ...} => Redblackmap.peek (results, index)
    | NONE => NONE

  fun contextual_limits (signatures : 'term contextual_signatures) head =
    Option.map (fn {last_argument, last_result, ...} =>
      (last_argument, last_result)) (Redblackmap.peek (signatures, head))

  fun contextual_signatures_with (operations : 'term operations) compare
      {is_head, collection, abstraction_children, skip_term} roots =
    let
      fun scan check term =
        let
          fun visit bound term =
            if skip_term term then false
            else if (#is_abstraction operations) term then
              (case abstraction_children term of
                 SOME children => List.exists (visit bound) children
               | NONE =>
                   let val (var, body) = (#dest_abs operations) term
                   in visit (var :: bound) body end)
            else
              let
                val (head, args) = (#strip_comb operations) term
                val contextual =
                  is_head head andalso not (member operations head bound)
              in
                check contextual (term, head, args) orelse
                ((#is_abstraction operations) head andalso visit bound head)
                orelse List.exists (visit bound) args
              end
        in visit [] term end

      val signatures = ref (empty_contextual_signatures compare)
      fun collect contextual (term, head, args) =
        if contextual andalso not (null args) then
          let
            val old = Option.getOpt
              (Redblackmap.peek (!signatures, head), empty_witnesses ())
            fun record 0 _ witnesses = witnesses
              | record rank prefix
                  {arguments, results, last_argument, last_result} =
                  let
                    val (function, arg) = (#dest_comb operations) prefix
                    val index = rank - 1
                    val (arguments, last_argument) = case collection arg of
                        SOME kind =>
                          (Redblackmap.insert (arguments,index,(arg,kind)),
                           Int.max (index,last_argument))
                      | NONE => (arguments,last_argument)
                    val (results, last_result) = case collection prefix of
                        SOME _ => (Redblackmap.insert (results,rank,prefix),
                                   Int.max (rank,last_result))
                      | NONE => (results,last_result)
                  in record index function
                    {arguments=arguments, results=results,
                     last_argument=last_argument, last_result=last_result}
                  end
            val witnesses = record (length args) term old
          in
            if #last_argument witnesses >= 0 orelse #last_result witnesses > 0
            then signatures := Redblackmap.insert
              (!signatures, head, witnesses)
            else ();
            false
          end
        else false
      val _ = List.app (fn root => ignore (scan collect root)) roots
      val signatures = !signatures

      fun mismatched arguments index (arg :: args) =
          (case Redblackmap.peek (arguments, index) of
             SOME (_, kind) => collection arg <> SOME kind
           | NONE => false) orelse mismatched arguments (index + 1) args
        | mismatched _ _ [] = false
      fun computed rank term =
        if rank = 0 then false
        else
          let val (function, arg) = (#dest_comb operations) term
          in
            (Option.isSome (collection arg) andalso
             not (ordinary_symbol_application operations function)) orelse
            computed (rank - 1) function
          end
      fun rejects contextual (term, head, args) =
        if contextual then
          case Redblackmap.peek (signatures, head) of
            SOME {arguments,last_argument,last_result,...} =>
              let val rank = length args in
                (Lib.can Type.dom_rng ((#type_of operations) term) andalso
                 (rank = 0 orelse rank <= last_argument orelse
                  rank < last_result orelse not (Option.isSome
                    (collection term)))) orelse mismatched arguments 0 args
              end
          | NONE => false
        else computed (length args) term
      fun other_applications roots =
        let
          val applications = ref []
          fun remember contextual (term, _, args) =
            (if not contextual andalso not (null args) then
               applications := term :: !applications
             else ();
             false)
          val _ = List.app (fn root => ignore (scan remember root)) roots
        in !applications end
    in
      {signatures=signatures, rejects=scan rejects,
       other_applications=other_applications}
    end
end
