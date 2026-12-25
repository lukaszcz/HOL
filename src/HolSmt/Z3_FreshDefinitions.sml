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

  (* The link that a rewrite to [equation] states, in either orientation. *)
  fun link vars equation =
    case Lib.total boolSyntax.dest_eq equation of
      NONE => NONE
    | SOME (left, right) =>
        let
          val (source, found) =
            case bit_definitions vars (left, right) of
              NONE => (right, bit_definitions vars (right, left))
            | found => (left, found)
        in
          case found of
            SOME (definitions as _ :: _) =>
              SOME {source = source,
                    definitions = List.map Lib.snd definitions,
                    equation = equation}
          | _ => NONE
        end

  fun stated proof =
    let
      val vars = Z3_Proof.proof_vars proof
      fun add equation (seen, links) =
        if HOLset.member (seen, equation) then (seen, links)
        else
          case link vars equation of
            NONE => (seen, links)
          | SOME found => (HOLset.add (seen, equation), found :: links)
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
          (Term.empty_tmset, [])
          (Z3_Proof.proof_steps proof)
    in
      List.rev links
    end

  (* Whether [x] and [y] can stand at the same place of the two sides: one
     is a flexible variable, alone or applied, or both have the same head.
     Different literals stand for different things. *)
  fun pairs_with flexible (x, y) =
    let
      fun head term = Lib.fst (boolSyntax.strip_comb term)
      fun is_flexible term =
        let val function = head term
        in Term.is_var function andalso HOLset.member (flexible, function) end
    in
      Term.type_of x = Term.type_of y andalso
      (is_flexible x orelse is_flexible y orelse
       (if wordsSyntax.is_word_literal x orelse numSyntax.is_numeral x
        then Term.aconv x y
        else Term.same_const (head x) (head y) orelse
          Term.aconv (head x) (head y)))
    end

  fun connective term =
    if boolSyntax.is_conj term orelse boolSyntax.is_disj term orelse
       boolSyntax.is_imp_only term orelse
       boolSyntax.is_cond term andalso Term.type_of term = Type.bool
    then SOME (boolSyntax.strip_comb term)
    else NONE

  (* |- right = right', turning the equations of [right] whose operands
     pair with those of [left] the other way round; NONE leaves [right] as
     it is.  [either] also turns an equation whose operands pair in both
     ways.  The walk visits each pair of subterms once. *)
  fun turn flexible either sides =
    let
      fun hint (x, y) =
        Word.xorb (SmtResource.pointer_code x, SmtResource.pointer_code y)
      fun same ((a, b), (c, d)) =
        Portable.pointer_eq (a, c) andalso Portable.pointer_eq (b, d)
      val seen = SmtPointerTable.new
        {hint = hint, initial = 1, plateau = Array.maxLen}
      val pairs = pairs_with flexible
      (* |- f a .. = f a' .. from the operands that change *)
      fun rebuild (operator, operands, turned) =
        if List.all (not o Option.isSome) turned then NONE
        else SOME (ListPair.foldl
          (fn (operand, theorem, function) =>
             Thm.MK_COMB (function,
               case theorem of
                 SOME theorem => theorem
               | NONE => Thm.REFL operand))
          (Thm.REFL operator) (operands, turned))
      fun walk (key as (left, right)) =
        SmtPointerTable.memo_with same seen key (fn () =>
          if boolSyntax.is_neg right then
            let
              val body = boolSyntax.dest_neg right
              val left =
                if boolSyntax.is_neg left then boolSyntax.dest_neg left
                else left
            in
              rebuild (boolSyntax.negation, [body], [walk (left, body)])
            end
          else if boolSyntax.is_neg left then
            walk (boolSyntax.dest_neg left, right)
          else if boolSyntax.is_eq left andalso boolSyntax.is_eq right then
            equation (left, right)
          else
            case (connective left, connective right) of
              (SOME (f, xs), SOME (g, ys)) =>
                if Term.same_const f g then
                  rebuild (g, ys, ListPair.map walk (xs, ys))
                else NONE
            | _ => NONE)
      and equation (left, right) =
        let
          val (a, b) = boolSyntax.dest_eq left
          val (c, d) = boolSyntax.dest_eq right
          val turned =
            pairs (a, d) andalso pairs (b, c) andalso
            (either orelse not (pairs (a, c) andalso pairs (b, d)))
          val (c, d) = if turned then (d, c) else (c, d)
          val step = if turned then SOME (Conv.SYM_CONV right) else NONE
          val below =
            if Term.type_of a = Type.bool andalso Term.type_of c = Type.bool
            then
              rebuild (Term.rator (Term.rator right), [c, d],
                [walk (a, c), walk (b, d)])
            else NONE
        in
          case (step, below) of
            (SOME first, SOME second) => SOME (Thm.TRANS first second)
          | (NONE, found) => found
          | (found, NONE) => found
        end
    in
      walk sides
    end

  fun turned_equations flexible sides =
    case (turn flexible false sides, turn flexible true sides) of
      (SOME first, SOME second) =>
        if Term.aconv (Thm.concl first) (Thm.concl second) then [first]
        else [first, second]
    | (first, second) => List.mapPartial Lib.I [first, second]

end
