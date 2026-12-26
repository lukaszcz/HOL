(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

(* What the fresh variables of a Z3 proof stand for.  A link rests on the
   terms that the proof states and on the variables that it declares.  Where
   no link is stated, replay checks proposals; the number in the name of a
   variable only orders them. *)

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

  (* The rewrite conclusions of the steps of [proof], in step order, each
     once. *)
  fun rewrites proof =
    let
      fun add equation (seen, found) =
        if HOLset.member (seen, equation) then (seen, found)
        else (HOLset.add (seen, equation), equation :: found)
      fun visit (node, found) =
        let
          val found =
            case node of
              Z3_Proof.REWRITE equation => add equation found
            | _ => found
        in
          List.foldl visit found (Z3_Proof.proofterm_premises node)
        end
      val (_, found) =
        Redblackmap.foldl (fn (_, node, found) => visit (node, found))
          (Term.empty_tmset, [])
          (Z3_Proof.proof_steps proof)
    in
      List.rev found
    end

  fun stated proof =
    List.mapPartial (link (Z3_Proof.proof_vars proof)) (rewrites proof)

  val is_word = wordsSyntax.is_word_type o Term.type_of

  (* Whether [term] applies an operation that bit-blasting reads, so that
     its bits follow from those of its operands. *)
  fun is_operation term =
    wordsSyntax.is_word_literal term orelse
    boolSyntax.is_cond term orelse
    case boolSyntax.strip_comb term of
      (_, []) => false
    | (head, _) =>
        Term.is_abs head orelse
        Term.is_const head andalso
        Lib.mem (#Thy (Term.dest_thy_const head))
          ["words", "integer_word", "bitstring", "fcp", "HolSmt", "bool"]

  (* The words that Z3 has to invent bits for: the maximal word terms of
     [assertions] that are no operation and have no bound variable. *)
  fun words_of assertions =
    let
      fun add assertion found =
        let
          val free = SmtReplayImport.free_variables_dag assertion
          val owners = ref found
          fun owner term =
            is_word term andalso not (is_operation term) andalso
            HOLset.isSubset (SmtReplayImport.free_variables_dag term, free)
          fun record term =
            owner term andalso
            (if Lib.op_mem Term.aconv term (!owners) then ()
             else owners := term :: !owners;
             true)
        in
          SmtResource.app_dag_with_pruning record (fn _ => ()) assertion;
          !owners
        end
    in
      List.rev (List.foldl (fn (assertion, found) => add assertion found)
        [] assertions)
    end

  (* [words] in the order in which they first occur in [terms]; those that
     do not occur come last. *)
  fun by_occurrence words terms =
    let
      val wanted = HOLset.addList (Term.empty_tmset, words)
      val found = ref []
      val seen = ref wanted
      fun visit term =
        if HOLset.member (!seen, term) then
          (seen := HOLset.delete (!seen, term);
           found := term :: !found)
        else ()
      val _ = List.app (fn term =>
        SmtResource.app_dag_with_pruning
          (fn node => HOLset.member (wanted, node) andalso (visit node; true))
          (fn _ => ()) term) terms
    in
      List.rev (!found) @
      List.filter (fn word => HOLset.member (!seen, word)) words
    end

  (* The number in the name of [variable], from the digits that end it. *)
  fun number variable =
    let
      val name = Lib.fst (Term.dest_var variable)
      val digits = Substring.string
        (Substring.taker Char.isDigit (Substring.full name))
    in
      Int.fromString digits handle Overflow => NONE
    end

  (* Z3 writes the digit 0 after the number that it counts with. *)
  fun positions variables =
    let
      val numbered = List.mapPartial
        (fn variable =>
           Option.map (fn n => (n, variable)) (number variable))
        variables
      val scale =
        if List.all (fn (n, _) => n mod 10 = 0) numbered then 10 else 1
    in
      List.foldl
        (fn ((n, variable), found) =>
           Redblackmap.insert (found, variable, n div scale))
        (Redblackmap.mkDict Term.compare) numbered
    end

  (* The proposals that give the first block of [words] the position
     [start].  [names] are the positions and variables that need a
     definition; [fixed] are the blocks, as first position and width, that
     the proof states. *)
  fun blocks viable fixed names words start =
    let
      val last = List.foldl (fn ((i, _), m) => Int.max (i, m)) ~1 names
      (* The first position from [i] where [width] positions are free. *)
      fun free width i =
        case List.find (fn (j, w) => i < j + w andalso j < i + width) fixed
        of
          NONE => i
        | SOME (j, w) => free width (j + w)
      fun from (i, owners, definitions) =
        if i > last orelse List.null owners then
          if List.null definitions then seq.empty
          else seq.result definitions
        else choose (i, definitions) ([], owners)
      and choose _ (_, []) = seq.empty
        | choose (state as (i, definitions)) (before, owner :: after) =
            let
              fun this () =
                let
                  val width = Arbnum.toInt (wordsSyntax.size_of owner)
                  val s = free width i
                  val new = List.mapPartial
                    (fn (j, name) =>
                       if j < s orelse j >= s + width then NONE
                       else SOME (boolSyntax.mk_eq (name,
                         fcpSyntax.mk_fcp_index
                           (owner, numSyntax.term_of_int (j - s)))))
                    names
                  val definitions = definitions @ new
                in
                  if List.null new orelse viable definitions then
                    from (s + width, List.revAppend (before, after),
                      definitions)
                  else seq.empty
                end
            in
              seq.append (seq.delay this)
                (seq.delay (fn () =>
                   choose state (owner :: before, after)))
            end
    in
      seq.delay (fn () => from (start, words, []))
    end

  fun proposals {proof, defined, assertions} =
    let
      val vars = Z3_Proof.proof_vars proof
      val terms = rewrites proof
      fun undefined_bool variable =
        Term.type_of variable = Type.bool andalso
        HOLset.member (vars, variable) andalso
        not (HOLset.member (defined, variable))
      fun bools term =
        List.filter undefined_bool
          (HOLset.listItems (SmtReplayImport.free_variables_dag term))
      val with_bools = List.mapPartial
        (fn term =>
           case bools term of
             [] => NONE
           | found =>
               if SmtResource.exists_dag is_word term
               then SOME (term, found)
               else NONE) terms
      val names = HOLset.listItems (List.foldl
        (fn ((_, found), names) => HOLset.addList (names, found))
        Term.empty_tmset with_bools)
      (* The words that a stated link gives bits to, and their blocks. *)
      val links = List.filter
        (fn {definitions, ...} : link =>
           List.all (fn definition =>
             HOLset.member (defined, boolSyntax.lhs definition)) definitions)
        (stated proof)
      val linked = HOLset.addList
        (Term.empty_tmset, List.map #source links)
      val words = List.filter
        (fn word => not (HOLset.member (linked, word)))
        (if List.null names then [] else words_of assertions)
      val position = positions
        (names @ List.concat (List.map
           (fn {definitions, ...} : link =>
              List.map boolSyntax.lhs definitions) links))
      (* A stated block, from its first bit. *)
      fun block {source, definitions, ...} =
        let
          val definition = List.hd definitions
          val (name, bit) = boolSyntax.dest_eq definition
          val (_, index) = fcpSyntax.dest_fcp_index bit
        in
          Option.map
            (fn i => (i - numSyntax.int_of_term index,
               Arbnum.toInt (wordsSyntax.size_of source)))
            (Redblackmap.peek (position, name))
        end
        handle Feedback.HOL_ERR _ => NONE
      val fixed = List.mapPartial block links
      val numbered = List.mapPartial
        (fn name =>
           Option.map (fn i => (i, name)) (Redblackmap.peek (position, name)))
        names
      val numbered = Listsort.sort
        (fn ((i, _), (j, _)) => Int.compare (i, j)) numbered
      val words = if List.null numbered then []
                  else by_occurrence words terms
      val owned = HOLset.addList (Term.empty_tmset, words)
      val owned_rewrites =
        if List.null words then []
        else List.filter
          (SmtResource.exists_dag (fn node => HOLset.member (owned, node)))
          (List.map Lib.fst with_bools)
      fun candidates viable =
        case numbered of
          [] => seq.empty
        | (smallest, _) :: _ =>
            let val zero = blocks viable fixed numbered words 0
            in
              if smallest = 0 then zero
              else seq.append zero
                (seq.delay (fn () =>
                   blocks viable fixed numbered words smallest))
            end
    in
      {rewrites = owned_rewrites, candidates = candidates}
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
