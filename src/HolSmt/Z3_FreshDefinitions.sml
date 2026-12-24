(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

(* What the fresh variables of a Z3 proof stand for.  Everything here rests
   on the terms that the proof states and on the variables that it declares,
   never on how a variable is spelled. *)

structure Z3_FreshDefinitions :> Z3_FreshDefinitions =
struct

  type link = {
    source : Term.term,
    definitions : Term.term list,
    equation : Term.term
  }

  (* A term that lists the bits of a word, most significant first: the
     listed terms, their type, the test for a constant bit, and the term for
     bit [i] of a word. *)
  type listing = {
    bits : Term.term list,
    bit_type : Type.hol_type,
    is_literal : Term.term -> bool,
    bit_of : Term.term -> int -> Term.term
  }

  fun bool_list packed : listing option =
    if bitstringSyntax.is_v2w packed then
      let val (list, _) = bitstringSyntax.dest_v2w packed
      in
        Option.map
          (fn (bits, _) =>
             {bits = bits, bit_type = Type.bool,
              is_literal = fn bit =>
                Term.aconv bit boolSyntax.T orelse
                Term.aconv bit boolSyntax.F,
              bit_of = fn source => fn i =>
                fcpSyntax.mk_fcp_index (source, numSyntax.term_of_int i)})
          (Lib.total listSyntax.dest_list list)
      end
    else NONE

  fun word1_concat packed : listing option =
    if wordsSyntax.is_word_concat packed then
      let
        fun leaves (term, tail) =
          if wordsSyntax.is_word_concat term then
            let val (left, right) = wordsSyntax.dest_word_concat term
            in leaves (left, leaves (right, tail)) end
          else term :: tail
        val bit_type = wordsSyntax.mk_int_word_type 1
      in
        SOME {bits = leaves (packed, []), bit_type = bit_type,
              is_literal = wordsSyntax.is_word_literal,
              bit_of = fn source => fn i =>
                let val index = numSyntax.term_of_int i
                in
                  wordsSyntax.mk_word_extract
                    (index, index, source,
                     wordsSyntax.dest_word_type bit_type)
                end}
      end
    else NONE

  (* "name = value" for every name that [packed] lists as a bit of
     [source].  [packed] must list as many bits as [source] is wide, each
     a constant or a variable of the proof, the variables distinct, and
     [source] must be free of such variables. *)
  fun bit_definitions vars (source, packed) =
    case (case bool_list packed of
            NONE => word1_concat packed
          | found => found) of
      NONE => NONE
    | SOME {bits, bit_type, is_literal, bit_of} =>
        let
          val width = List.length bits
          fun define ([], _, _, definitions) = SOME (List.rev definitions)
            | define (name :: names, i, seen, definitions) =
                if is_literal name then
                  define (names, i - 1, seen, definitions)
                else if Term.is_var name andalso Term.type_of name = bit_type
                   andalso HOLset.member (vars, name)
                   andalso not (HOLset.member (seen, name))
                then
                  define (names, i - 1, HOLset.add (seen, name),
                    (name, boolSyntax.mk_eq (name, bit_of source i))
                      :: definitions)
                else NONE
          fun is_declared variable = HOLset.member (vars, variable)
        in
          if Lib.total wordsSyntax.size_of source <>
               SOME (Arbnum.fromInt width)
             orelse List.exists is_declared
               (HOLset.listItems (SmtReplayImport.free_variables_dag source))
          then NONE
          else define (bits, width - 1, Term.empty_tmset, [])
        end

  fun stated proof =
    let
      val vars = Z3_Proof.proof_vars proof
      (* [linked] maps each name to its definition.  A name has one, so an
         equation that would give it another one states no link. *)
      fun add equation (linked, links) =
        case Lib.total boolSyntax.dest_eq equation of
          NONE => (linked, links)
        | SOME (left, right) =>
            let
              val (source, found) =
                case bit_definitions vars (left, right) of
                  NONE => (right, bit_definitions vars (right, left))
                | found => (left, found)
              val definitions = Option.getOpt (found, [])
              fun known (name, definition) =
                case Redblackmap.peek (linked, name) of
                  NONE => false
                | SOME previous => Term.aconv previous definition
              val new = List.filter (not o known) definitions
              fun conflicts (name, _) =
                Option.isSome (Redblackmap.peek (linked, name))
            in
              if List.null new orelse List.exists conflicts new then
                (linked, links)
              else
                (List.foldl (fn ((name, definition), linked) =>
                   Redblackmap.insert (linked, name, definition)) linked new,
                 {source = source, definitions = List.map Lib.snd new,
                  equation = equation} :: links)
            end
      fun visit (node, found) =
        let
          val found =
            case node of
              Z3_Proof.REWRITE equation => add equation found
            | _ => found
        in
          List.foldl visit found (Z3_Proof.proofterm_premises node)
        end
      val (_, links) =
        Redblackmap.foldl (fn (_, node, found) => visit (node, found))
          (Redblackmap.mkDict Term.compare, [])
          (Z3_Proof.proof_steps proof)
    in
      List.rev links
    end

end
