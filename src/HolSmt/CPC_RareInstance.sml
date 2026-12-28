(* Instances of cvc5's rewrite rules, built as the unelaborated terms of a
   CPC proof. *)

structure CPC_RareInstance :> CPC_RareInstance =
struct

  val ERR = Feedback.mk_HOL_ERR "CPC_RareInstance"

  datatype raw_term =
      RawAtom of string
    | RawList of raw_term list

  fun read_raw_term get_token =
    let
      fun read "(" =
            let
              fun entries acc =
                case get_token () of
                  ")" => RawList (List.rev acc)
                | token => entries (read token :: acc)
            in entries [] end
        | read ")" = raise ERR "read_raw_term" "unexpected closing parenthesis"
        | read token = RawAtom token
    in read (get_token ()) end

  (* [tuple] and [@from_bools] are declared variadic too, but [(tuple x)] and
     [(@from_bools b)] are not [x] and [b]. *)
  val cpc_nary_operators =
    ["and", "or", "+", "*", "concat", "bvand", "bvor", "bvxor", "bvadd",
     "bvmul", "str.++", "seq.++", "re.++", "re.union", "re.inter"]

  (* The conclusion of a rule, with its arguments numbered, its definitions
     expanded and its special forms marked. *)
  datatype template =
      Atom of string
    | Argument of int
    (* The operands of a list argument of the operator. *)
    | Splice of int * string
    | Node of template list
    (* A list of the operator, or its only operand. *)
    | SingletonElim of string * template
    (* The empty sequence of the sequence sort. *)
    | EmptySequence of template

  fun read_text text =
    read_raw_term (SmtLib_Parser.make_cpc_proof_stream_tokenizer
      (TextIO.openString text))

  (* The rule writes [seq.++] also where it means strings. *)
  fun list_operator "seq.++" = "str.++"
    | list_operator operator = operator

  fun same_operator left right = list_operator left = list_operator right

  fun compile (formals : (raw_term * bool) list) conclusion =
    let
      fun formal raw =
        let
          fun search _ [] = NONE
            | search index ((pattern, is_list) :: rest) =
                if raw = pattern then SOME (index, is_list)
                else search (index + 1) rest
        in search 0 formals end
      fun term definitions raw =
        case formal raw of
          SOME (index, _) => Argument index
        | NONE =>
            (case raw of
              RawAtom name =>
                Option.getOpt (Redblackmap.peek (definitions, name), Atom name)
            | RawList [RawAtom "eo::define", RawList bindings, body] =>
                let
                  fun bind (RawList [RawAtom name, value], definitions) =
                        Redblackmap.insert
                          (definitions, name, term definitions value)
                    | bind _ = raise ERR "compile" "malformed eo::define"
                in
                  term (List.foldl bind definitions bindings) body
                end
            | RawList [RawAtom "eo::list_singleton_elim", RawAtom operator,
                list] => SingletonElim (operator, term definitions list)
            | RawList [RawAtom "$seq_empty", sort] =>
                EmptySequence (term definitions sort)
            | RawList ((head as RawAtom operator) :: operands) =>
                Node (term definitions head ::
                      List.map (operand definitions operator) operands)
            | RawList entries => Node (List.map (term definitions) entries))
      and operand definitions operator raw =
        case formal raw of
          SOME (index, true) => Splice (index, operator)
        | _ => term definitions raw
    in
      term (Redblackmap.mkDict String.compare) conclusion
    end

  type rule = {arity : int, template : template Susp.susp}

  fun prepare ({name, args, conclusion} : CPC_RareRules.rule) =
    (name,
     {arity = List.length args,
      template = Susp.delay (fn () =>
        compile
          (List.map (fn (pattern, is_list) => (read_text pattern, is_list))
             args)
          (read_text conclusion))} : rule)

  val rules = Susp.delay (fn () =>
    List.foldl
      (fn (entry, rules) =>
        let val (name, rule) = prepare entry
        in Redblackmap.insert (rules, name, rule) end)
      (Redblackmap.mkDict String.compare) (CPC_RareRules.rules ()))

  fun find_rule name = Redblackmap.peek (Susp.force rules, name)

  val is_rule = Option.isSome o find_rule

  (* How cvc5 writes the list of no operands of an operator. *)
  fun is_neutral operator term =
    let
      (* A bit-vector literal whose last bit is [last] and whose other bits
         are [bit]. *)
      fun bits bit last =
        case term of
          RawAtom text =>
            String.isPrefix "#b" text andalso String.size text > 2 andalso
            String.sub (text, String.size text - 1) = last andalso
            CharVector.all (Lib.equal bit)
              (String.substring (text, 2, String.size text - 3))
        | _ => false
      fun atom choices =
        case term of
          RawAtom text => Lib.mem text choices
        | _ => false
    in
      case list_operator operator of
        "and" => atom ["true"]
      | "or" => atom ["false"]
      | "+" => atom ["0", "0/1"]
      | "*" => atom ["1", "1/1"]
      | "concat" => atom ["@bv_empty"] orelse
          (case term of
             RawList [RawAtom "@bv", _, RawAtom "0"] => true
           | _ => false)
      | "bvor" => bits #"0" #"0"
      | "bvxor" => bits #"0" #"0"
      | "bvadd" => bits #"0" #"0"
      | "bvmul" => bits #"0" #"1"
      | "bvand" => bits #"1" #"1"
      | "str.++" =>
          (case term of
             RawAtom text => SmtLib_Parser.proof_string_token text = SOME ""
           | RawList [RawAtom "as", RawAtom "seq.empty", _] => true
           | _ => false)
      | "re.++" => atom ["@re.empty"] orelse
          (case term of
             RawList [RawAtom "str.to_re", RawAtom text] =>
               SmtLib_Parser.proof_string_token text = SOME ""
           | _ => false)
      | "re.union" => atom ["re.none"]
      | "re.inter" => atom ["re.all"]
      | _ => false
    end

  val empty_string = Susp.delay (fn () => read_text "\"\"")

  fun instantiate definition name arguments template =
    let
      fun argument index = List.nth (arguments, index)
      val splices = ref ([] : ((int * string) * raw_term list) list)
      fun resolve term =
        case term of
          RawAtom atom => Option.getOpt (definition atom, (term, Lib.I))
        | RawList _ => (term, Lib.I)
      (* The list can name a definition, or it can give the operands
         directly. Keep each defined operand in the scope that named it. *)
      fun elements (splice as (index, operator)) =
        case List.find (fn (key, _) => key = splice) (!splices) of
          SOME (_, result) => result
        | NONE =>
            let
              val (value, bind) = resolve (argument index)
              fun malformed () = raise ERR "conclusion"
                ("argument " ^ Int.toString (index + 1) ^ " of rule " ^ name ^
                 " is not a list of " ^ operator)
              val result =
                if is_neutral operator value then []
                else case value of
                  RawList (RawAtom head :: operands) =>
                    if same_operator head operator then List.map bind operands
                    else malformed ()
                | _ => malformed ()
              val _ = splices := (splice, result) :: !splices
            in result end
      fun term (Atom atom) = RawAtom atom
        | term (Argument index) = argument index
        | term (Splice _) =
            raise ERR "conclusion" ("misplaced list argument in rule " ^ name)
        | term (Node entries) =
            RawList (List.foldr
              (fn (Splice splice, rest) => elements splice @ rest
                | (entry, rest) => term entry :: rest) [] entries)
        | term (SingletonElim (operator, list)) =
            (case term list of
              RawList [_, operand] => operand
            | value as RawList [_] =>
                (* All its operands were empty list arguments, whose
                   spelling gives the neutral element. *)
                (case list of
                   Node entries =>
                     (case List.find (fn Splice _ => true | _ => false)
                             entries of
                        SOME (Splice (index, _)) => argument index
                      | _ => value)
                 | _ => value)
            | value => value)
        | term (EmptySequence sort) =
            (case term sort of
              RawAtom "String" => Susp.force empty_string
            | RawList [RawAtom "Seq", RawAtom "Char"] =>
                Susp.force empty_string
            | sort => RawList [RawAtom "as", RawAtom "seq.empty", sort])
    in
      term template
    end

  fun conclusion definition name arguments =
    case find_rule name of
      NONE => raise ERR "conclusion" ("unknown rewrite rule " ^ name)
    | SOME {arity, template} =>
        if List.length arguments <> arity then
          raise ERR "conclusion"
            ("rewrite rule " ^ name ^ " takes " ^ Int.toString arity ^
             " arguments, not " ^ Int.toString (List.length arguments))
        else
          instantiate definition name arguments (Susp.force template)

end
