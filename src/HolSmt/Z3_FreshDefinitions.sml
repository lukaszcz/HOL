(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

(* What the fresh variables of a Z3 proof stand for.  A link rests on the
   terms that the proof states and on the variables that it declares.  Where
   no link is stated, replay checks proposals; the number in the name of a
   variable only orders them. *)

structure Z3_FreshDefinitions :> Z3_FreshDefinitions =
struct

  datatype kind = ListedBits | PackedFloat
  type link = {
    kind : kind,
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
     a constant or a distinct variable of the proof. A stated packed word
     may itself be a declared proof variable. *)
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
             orelse (not (Term.is_var source) andalso List.exists is_declared
               (HOLset.listItems (SmtReplayImport.free_variables_dag source)))
          then NONE
          else define (bits, width - 1, Term.empty_tmset, [])
        end

  fun named_constant name term =
    Term.is_const term andalso Term.same_const term
      (Term.prim_mk_const {Thy="smtfloat", Name=name})

  fun float_dimensions term =
    case Lib.total Type.dest_thy_type (Term.type_of term) of
      SOME {Thy="smtfloat", Tyop="smtfp", Args=[fraction, exponent]} =>
        SOME (fraction, exponent)
    | _ => NONE

  fun float_width term =
    Option.map (fn (fraction, exponent) =>
      Arbnum.+ (Arbnum.one,
        Arbnum.+ (fcpLib.index_to_num fraction, fcpLib.index_to_num exponent)))
      (float_dimensions term)
    handle Feedback.HOL_ERR _ => NONE

  fun ieee_word term =
    if Term.is_comb term then
      let val (head, operand) = Term.dest_comb term in
        if named_constant "smtfp_from_ieee_bv" head then
          let
            val word = if wordsSyntax.is_w2w operand then
                Lib.fst (wordsSyntax.dest_w2w operand) else operand
          in
            case float_width term of
              SOME width =>
                if Term.is_var word andalso
                   Lib.total wordsSyntax.size_of word = SOME width then
                  SOME word
                else NONE
            | NONE => NONE
          end
        else NONE
      end
    else NONE

  fun packed_word term =
    case ieee_word term of
      SOME word => SOME word
    | NONE =>
        let
          val (app, fraction) = Term.dest_comb term
          val (app, exponent) = Term.dest_comb app
          val (head, sign) = Term.dest_comb app
          fun source field = #3 (wordsSyntax.dest_word_extract field)
        in
          if named_constant "smtfp_bits" head then
            let val word = source sign in
              if Term.is_var word andalso Term.aconv word (source exponent)
                 andalso Term.aconv word (source fraction) then SOME word
              else NONE
            end
          else NONE
        end
        handle Feedback.HOL_ERR _ => NONE

  (* Replay checks the exact slice bounds against the packing theorem. *)
  fun packed_link vars equation (source, unpacked) =
    case float_width source of
      NONE => NONE
    | SOME width =>
        case packed_word unpacked of
          SOME word =>
            if Term.is_var word andalso HOLset.member (vars, word) andalso
               Lib.total wordsSyntax.size_of word = SOME width andalso
               not (Option.isSome (HOLset.find
                 (fn v => HOLset.member (vars, v))
                 (SmtReplayImport.free_variables_dag source))) then
              SOME {kind=PackedFloat, source=source, equation=equation,
                    definitions=[SmtFpProve.packed_definition source word]}
            else NONE
        | NONE => NONE

  (* The link that a rewrite to [equation] states, in either orientation. *)
  fun link vars has_bit_names equation =
    let
      fun inspect (source, encoding) =
        case if has_bit_names then bit_definitions vars (source, encoding)
             else NONE of
          SOME (definitions as _ :: _) =>
            SOME {kind=ListedBits, source=source, equation=equation,
                  definitions=List.map Lib.snd definitions}
        | _ =>
            if HOLset.isEmpty vars then NONE
            else packed_link vars equation (source, encoding)
    in
      case Lib.total boolSyntax.dest_eq equation of
        NONE => NONE
      | SOME (left, right) =>
          (case inspect (left, right) of
             NONE => inspect (right, left)
           | found => found)
    end

  (* The rewrite conclusions of the steps of [proof], in step order, each
     once. *)
  fun collect_rewrites proof =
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
          (HOLset.empty (SmtSkeletonProve.new_semantic_order ()), [])
          (Z3_Proof.proof_steps proof)
    in
      List.rev found
    end

  type rewrite = {target : Term.term,
                  variables : Term.term HOLset.set Susp.susp}
  type pack_rewrite = int * Term.term * Term.term HOLset.set
  type pack_index = (Term.term, pack_rewrite list) Redblackmap.dict
  type proof_data = {rewrites : rewrite list Susp.susp,
                     stated : link list Susp.susp,
                     packs : pack_index Susp.susp}

  (* Only word projections from the circuit establish an edge in this
     index. Incidental occurrences such as reflexive word equalities do
     not connect independent FP rewrites. *)
  fun projected_words words target =
    let
      val found = ref Term.empty_tmset
      fun record tm =
        let
          val carrier =
            if wordsSyntax.is_word_extract tm then
              SOME (#3 (wordsSyntax.dest_word_extract tm))
            else ieee_word tm
        in
          case carrier of
            SOME word =>
              if Term.is_var word andalso HOLset.member (words, word) then
                found := HOLset.add (!found, word)
              else ()
          | NONE => ()
        end
      val () = SmtResource.app_dag record target
    in !found end

  fun pack_index vars rewrites =
    let
      val words = HOLset.foldl (fn (variable, words) =>
        if wordsSyntax.is_word_type (Term.type_of variable) then
          HOLset.add (words, variable)
        else words) Term.empty_tmset vars
      fun scan ({target, variables} : rewrite, (id, index)) =
        if HOLset.isEmpty (HOLset.intersection (words, Susp.force variables))
           orelse not (SmtFpProve.has_fp_theory_term target) then (id, index)
        else
          let
            val owners = projected_words words target
            fun enter (word, index) =
              Redblackmap.insert (index, word, (id, target, owners) ::
                Option.getOpt (Redblackmap.peek (index, word), []))
          in (id + 1, HOLset.foldl enter index owners) end
    in
      if HOLset.isEmpty words then Redblackmap.mkDict Term.compare
      else #2 (List.foldl scan (0, Redblackmap.mkDict Term.compare) rewrites)
    end

  fun prepare proof =
    let
      val vars = Z3_Proof.proof_vars proof
      val rewrites = Susp.delay (fn () =>
        List.map (fn target =>
          {target=target, variables=Susp.delay (fn () =>
            SmtReplayImport.free_variables_dag target)})
          (collect_rewrites proof))
      val stated = Susp.delay (fn () =>
        let
          val word1 = wordsSyntax.mk_int_word_type 1
          val has_bit_names = Option.isSome (HOLset.find (fn name =>
            let val ty = Term.type_of name
            in ty = Type.bool orelse ty = word1 end) vars)
        in
          List.mapPartial (link vars has_bit_names o #target)
            (Susp.force rewrites)
        end)
      val packs = Susp.delay (fn () => pack_index vars (Susp.force rewrites))
    in
      {rewrites=rewrites, stated=stated, packs=packs}
    end

  fun rewrites (data : proof_data) = Susp.force (#rewrites data)
  fun stated (data : proof_data) = Susp.force (#stated data)

  fun related_packs (data : proof_data) flexible seeds =
    let
      val index = Susp.delay (fn () => Susp.force (#packs data))
      val visited = ref Term.empty_tmset
      val found = ref (Redblackset.empty Int.compare)
      fun visit [] evidence = List.rev evidence
        | visit (word :: rest) evidence =
            if HOLset.member (!visited, word) then visit rest evidence
            else
              let
                val () = visited := HOLset.add (!visited, word)
                fun add ((id, target, words), (pending, evidence)) =
                  if Redblackset.member (!found, id) then (pending, evidence)
                  else
                    (found := Redblackset.add (!found, id);
                     (List.revAppend (HOLset.listItems
                        (HOLset.intersection (words, flexible)), pending),
                      (target, words) :: evidence))
                val links = Option.getOpt
                  (Redblackmap.peek (Susp.force index, word), [])
                val (rest, evidence) = List.foldl add (rest, evidence) links
              in visit rest evidence end
    in
      visit (List.filter (wordsSyntax.is_word_type o Term.type_of)
        (HOLset.listItems (HOLset.intersection (flexible, seeds)))) []
    end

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
  fun words_of compare assertions =
    let
      val seen = ref (HOLset.empty compare)
      val found = ref []
      fun record term =
        if HOLset.member (!seen, term) then ()
        else (seen := HOLset.add (!seen, term); found := term :: !found)
      fun visit assertion =
        let
          val free = Susp.delay (fn () =>
            SmtReplayImport.free_variables_dag assertion)
          fun children depth term =
            if is_word term andalso not (is_operation term) andalso
               HOLset.isSubset (SmtReplayImport.free_variables_dag term,
                 Susp.force free)
            then (record term; [])
            else if Term.is_abs term then
              let
                val (binder, body) =
                  SmtResource.term_binder_under (depth > 0) term
              in
                if HOLset.member (Susp.force free, binder) then
                  let
                    val used = SmtReplayImport.FVL_dag [body] (Susp.force free)
                    val fresh = Term.variant (HOLset.listItems used) binder
                  in [Term.subst [{redex=binder, residue=fresh}] body] end
                else [body]
              end
            else SmtResource.term_children_under (depth > 0) term
        in
          ignore (SmtResource.walk_dag children ignore (fn _ => true) assertion)
        end
    in
      List.app visit assertions;
      List.rev (!found)
    end

  (* [words] in the order in which they first occur in [terms]; those that
     do not occur come last. *)
  fun by_occurrence _ [] _ = []
    | by_occurrence compare words terms =
    let
      val wanted = HOLset.addList (HOLset.empty compare, words)
      val found = ref []
      val remaining = ref wanted
      exception Ordered
      fun children depth node =
        if is_word node andalso HOLset.member (wanted, node) then
          (if HOLset.member (!remaining, node) then
             (remaining := HOLset.delete (!remaining, node);
              found := node :: !found;
              if HOLset.isEmpty (!remaining) then raise Ordered else ())
           else ();
           [])
        else SmtResource.term_children_under (depth > 0) node
    in
      (List.app (fn term =>
         ignore (SmtResource.walk_dag children ignore (fn _ => true) term))
         terms handle Ordered => ());
      List.revAppend (!found,
        List.filter (fn word => HOLset.member (!remaining, word)) words)
    end

  (* The number in the name of [variable], from the digits that end it. *)
  fun number variable =
    let
      val name = Lib.fst (Term.dest_var variable)
      val digits = Substring.string
        (Substring.taker Char.isDigit (Substring.full name))
    in
      IntInf.fromString digits
    end

  val numbered = Option.isSome o number

  type packed_choice = {source : Term.term option, definition : Term.term}

  fun is_packed_sign_definition definition =
    case Lib.total boolSyntax.dest_eq definition of
      SOME (left, right) =>
        Term.is_var left andalso Term.is_comb right andalso
        let val head = Term.rator right in
          named_constant "smtfp_min_zero_sign" head orelse
          named_constant "smtfp_max_zero_sign" head
        end
    | NONE => false

  fun packed_directions {declared, flexible} eligible target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val order = SmtSkeletonProve.new_semantic_order ()
      fun free term = Susp.delay (fn () =>
        HOLset.listItems (SmtReplayImport.free_variables_dag term))
      val left_free = free left
      val right_free = free right
      fun choices (fp, fp_free, circuit, circuit_free) =
        let
          val words = List.filter (fn variable =>
            is_word variable andalso HOLset.member (flexible, variable)
            andalso eligible variable)
            (Susp.force circuit_free)
          val words = by_occurrence order words [circuit]
          val signs = ref (HOLset.empty order)
          fun collect term =
            if Term.is_comb term andalso Term.is_comb (Term.rator term)
              andalso Term.is_const (Term.rator (Term.rator term)) then
              let
                val head = Term.rator (Term.rator term)
                val name =
                  if named_constant "smtfp_min" head then
                    SOME "smtfp_min_zero_sign"
                  else if named_constant "smtfp_max" head then
                    SOME "smtfp_max_zero_sign"
                  else NONE
              in
                case (name, float_dimensions term) of
                  (SOME name, SOME dimensions) =>
                    let
                      val index = boolSyntax.mk_itself
                        (pairSyntax.mk_prod dimensions)
                      val ty = Type.mk_type ("fun",
                        [Term.type_of index, wordsSyntax.mk_int_word_type 1])
                      val const = Term.mk_thy_const
                        {Thy="smtfloat", Name=name, Ty=ty}
                    in
                      signs := HOLset.add (!signs, Term.mk_comb (const, index))
                    end
                | _ => ()
              end
            else ()
          fun add_input (variable, index) =
            if HOLset.member (declared, variable) then index
            else
              case float_width variable of
                NONE => index
              | SOME width => Redblackmap.insert (index, width,
                  variable :: Option.getOpt
                    (Redblackmap.peek (index, width), []))
        in
          if List.null words then []
          else
            let
              val inputs = List.foldr add_input
                (Redblackmap.mkDict Arbnum.compare) (Susp.force fp_free)
              val () = if List.exists (fn word =>
                Term.type_of word = wordsSyntax.mk_int_word_type 1) words
                then SmtResource.app_dag collect fp else ()
              fun options word =
                let val width = wordsSyntax.size_of word in
                  if width = Arbnum.one then
                    List.map (fn sign => {source=NONE,
                      definition=boolSyntax.mk_eq (word, sign)})
                      (HOLset.listItems (!signs))
                  else
                    List.map (fn fp => {source=SOME fp,
                      definition=SmtFpProve.packed_definition fp word})
                      (Option.getOpt (Redblackmap.peek (inputs, width), []))
                end
              fun eligible_choices word =
                case options word of [] => NONE
                | choices => SOME (word, choices)
            in List.mapPartial eligible_choices words end
        end
        handle Feedback.HOL_ERR _ => []
    in
      (Susp.delay (fn () => choices (left, left_free, right, right_free)),
       Susp.delay (fn () => choices (right, right_free, left, left_free)))
    end

  (* Projected carriers need only a compatible FP source to be eligible
     for a checked bit proof. Provisional equations are kept per word. *)
  fun packed_hints context (target, projected) =
    let
      fun eligible word = HOLset.member (projected, word) orelse
        Term.type_of word = wordsSyntax.mk_int_word_type 1
      val (forward, backward) = packed_directions context eligible target
      val choices = Susp.force forward @ Susp.force backward
      fun carrier (word, ({source=SOME _, ...} : packed_choice) :: _) =
            SOME word
        | carrier _ = NONE
      fun definition (_, [{definition, ...} : packed_choice]) = SOME definition
        | definition _ = NONE
    in
      {carriers=List.mapPartial carrier choices,
       definitions=List.mapPartial definition choices}
    end

  (* Prefer distinct new owners before permitting checked aliases.
     Sign choices do not participate in the input ownership constraint. *)
  fun packed_candidates {declared, flexible, linked} target =
    let
      val (forward, backward) = packed_directions
        {declared=declared, flexible=flexible} (Lib.K true) target
      fun search allow_alias used shared have [] =
            if have andalso (not allow_alias orelse shared)
            then seq.result [] else seq.empty
        | search allow_alias used shared have ((_, options) :: rest) =
            let
              fun next used shared definition =
                seq.map (fn tail => definition :: tail)
                  (search allow_alias used shared true rest)
              fun take ({source=NONE, definition} : packed_choice) =
                    next used shared definition
                | take {source=SOME source, definition} =
                    if HOLset.member (used, source) then
                      if allow_alias then next used true definition
                      else seq.empty
                    else next (HOLset.add (used, source)) shared definition
            in
              seq.append (seq.bind (seq.fromList options) take)
                (seq.delay (fn () => search allow_alias used shared have rest))
            end
      fun options allow_alias direction = seq.delay (fn () =>
        search allow_alias linked false false (Susp.force direction))
      fun candidates allow_alias =
        seq.append (options allow_alias forward) (options allow_alias backward)

    in seq.append (candidates false) (candidates true) end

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

  type assignment = {owner : int, bit : IntInf.int,
                     definition : Term.term Susp.susp}
  type proposal = (Term.term, assignment) Redblackmap.dict
  type owner = {id : int, word : Term.term, width : IntInf.int}

  fun assign ({id, word, ...} : owner) start (position, name) =
    let
      val bit = position - start
    in
      (name, {owner=id, bit=bit, definition=Susp.delay (fn () =>
        boolSyntax.mk_eq (name, fcpSyntax.mk_fcp_index
          (word, numSyntax.mk_numeral (Arbnum.fromLargeInt bit))))})
    end

  (* Fixed intervals are sorted, disjoint and half-open. *)
  fun intervals blocks =
    let
      val order = Lib.pair_compare (IntInf.compare, IntInf.compare)
      fun insert ((start, stop), (low, high) :: rest) =
            if start <= high then (low, IntInf.max (stop, high)) :: rest
            else (start, stop) :: (low, high) :: rest
        | insert (block, []) = [block]
    in
      List.rev (List.foldl insert [] (Listsort.sort order blocks))
    end

  (* Grow one contiguous owner block at a time. At each position, the
     unassigned names must fit in the unoccupied space before the last name.
     Missing a numbered bit cannot be repaired by any later block. *)
  fun blocks fixed names (words : owner list) active viable =
    let
      val (smallest, _) = List.hd names
      val (largest, _) = List.last names
      val word_width = List.foldl
        (fn ({width, ...}, total) => width + total) 0 words
      (* A block may skip a gap before a fixed interval. Only the free
         suffix through the final name is necessarily filled by owners. *)
      val suffix_start = List.foldl
        (fn ((_, stop), start) => if stop <= largest then stop else start)
        0 fixed
      fun room i = largest + 1 - IntInf.max (i, suffix_start)
      fun first_free i width [] = i
        | first_free i width ((start, stop) :: rest) =
            if i + width <= start then i
            else first_free (IntInf.max (i, stop)) width rest
      fun split stop pending =
        let
          fun take (pending as (entry as (i, _)) :: rest) hits =
                if i < stop then take rest (entry :: hits)
                else (List.rev hits, pending)
            | take [] hits = (List.rev hits, [])
        in take pending [] end

      val compare_assignment = Lib.pair_compare (Int.compare, IntInf.compare)
      val compare_entry = Lib.pair_compare (Term.compare, compare_assignment)
      val compare_state = Lib.pair_compare (IntInf.compare,
        Lib.pair_compare (List.collate Int.compare,
                          List.collate compare_entry))
      val visited = ref (Redblackset.empty compare_state)
      fun identity (name, {owner, bit, ...} : assignment) =
        (name, (owner, bit))
      (* Only prefixes that used an empty block can repeat a state. *)
      fun seen i owners definitions =
        let
          val ids = List.map #id owners
          val assignments =
            List.map identity (Redblackmap.listItems definitions)
          val key = (i, (ids, assignments))
        in
          if Redblackset.member (!visited, key) then true
          else (visited := Redblackset.add (!visited, key); false)
        end
      fun place preferred (i, capacity, owners, pending, hits, empty_block) =
        case pending of
          [] => seq.result hits
        | (next, _) :: _ =>
            if i > next orelse room i > capacity orelse List.null owners
            then seq.empty
            else if not preferred andalso empty_block andalso seen i owners hits
            then seq.empty
            else
              let
                fun rank owner =
                  let val start = first_free i (#width owner) fixed
                  in
                    not (Redblackset.member (active, #id owner)) =
                    (start + #width owner <= next)
                  end
                val (first, rest) =
                  if preferred then ([List.hd owners], [])
                  else List.partition rank owners
                fun step owner =
                  let
                    val width = #width owner
                    val start = first_free i width fixed
                    val stop = start + width
                  in
                    if start > next then seq.empty
                    else
                      let
                        val (covered, remaining) = split stop pending
                        val new = List.map (assign owner start) covered
                        val hits = List.foldl
                          (fn ((name, value), index) =>
                             Redblackmap.insert (index, name, value)) hits new
                        val owners = List.filter
                          (fn other => #id other <> #id owner) owners
                      in
                        if List.null new orelse viable (List.map #1 new, hits)
                        then place preferred (stop, capacity - width, owners,
                          remaining, hits, empty_block orelse List.null new)
                        else seq.empty
                      end
                  end
              in seq.bind (seq.fromList (first @ rest)) step end
      fun start preferred i =
        seq.delay (fn () =>
          place preferred (i, word_width, words, names,
            Redblackmap.mkDict Term.compare, false))
      val completed = ref (Redblackset.empty (List.collate compare_entry))
      fun first_visit proposal =
        let val key = List.map identity (Redblackmap.listItems proposal)
        in
          if Redblackset.member (!completed, key) then false
          else (completed := Redblackset.add (!completed, key); true)
        end
      val preferred = seq.append (start true 0)
        (if smallest = 0 then seq.empty else start true smallest)
      (* After the proof order, try the alignment that starts at the first
         observed name before exploring permutations with leading holes. *)
      val remaining = seq.append
        (if smallest = 0 then seq.empty else start false smallest)
        (start false 0)
    in seq.filter first_visit (seq.append preferred remaining) end

  fun proposals {targets=[], ...} =
        {claims=[], owners=[], candidates=fn _ => seq.empty}
    | proposals {data, definitions, assertions, packed, targets} =
    let
      val links = List.filter
        (fn {kind, definitions=assigned, ...} : link =>
           kind = ListedBits andalso List.all
             (fn definition => HOLset.member (definitions, definition))
             assigned)
        (stated data)
      val linked = HOLset.addList
        (Term.empty_tmset, List.map #source links)
      val compare = SmtSkeletonProve.new_semantic_order ()
      val words = List.filter
        (fn word => not (HOLset.member (linked, word)))
        (words_of compare assertions)
      val terms = List.map #target (rewrites data)
      fun allocation_order (left, right) =
        case (number left, number right) of
          (SOME a, SOME b) => IntInf.compare (a, b)
        | (SOME _, NONE) => LESS
        | (NONE, SOME _) => GREATER
        | _ => EQUAL
      val packed_set = HOLset.addList (Term.empty_tmset, packed)
      val (packed, words) = List.partition
        (fn word => HOLset.member (packed_set, word))
        (by_occurrence compare (packed @ words) terms)
      val words = Listsort.sort allocation_order packed @ words
      val widths = List.mapPartial (fn word =>
        Option.map (fn width => (word, Arbnum.toLargeInt width))
          (Lib.total wordsSyntax.size_of word)) words
      val owners = Lib.mapi (fn id => fn (word, width) =>
        {id=id, word=word, width=width}) widths
      val by_term = List.foldl
        (fn (owner : owner, index) =>
           Redblackmap.insert (index, #word owner, #id owner))
        (Redblackmap.mkDict compare) owners
      fun about (target, variables) =
        let
          val active = ref (Redblackset.empty Int.compare)
          fun record term =
            (case Redblackmap.peek (by_term, term) of
               NONE => ()
             | SOME id => active := Redblackset.add (!active, id))
          val () = SmtResource.app_dag record target
        in
          if Redblackset.isEmpty (!active) then NONE
          else SOME {target=target, names=variables, owners= !active}
        end
      val claims =
        if List.null owners then [] else List.mapPartial about targets
      val (names, active) = List.foldl
        (fn ({names, owners, ...}, (seen, active)) =>
          (HOLset.addList (seen, names), Redblackset.union (active, owners)))
        (Term.empty_tmset, Redblackset.empty Int.compare) claims
      val names = HOLset.listItems names
      val position = positions (names @ List.concat (List.map
        (List.map boolSyntax.lhs o #definitions) links))
      (* Every numbered stated bit identifies the same start of its block. *)
      fun block ({source, definitions, ...} : link) =
        let
          fun start definition =
            let
              val (name, bit) = boolSyntax.dest_eq definition
              val (_, index) = fcpSyntax.dest_fcp_index bit
            in
              Option.map (fn i => i - Arbnum.toLargeInt
                (numSyntax.dest_numeral index))
                (Redblackmap.peek (position, name))
            end
          val starts = List.mapPartial start definitions
        in
          case starts of
            [] => NONE
          | start :: rest =>
              if List.all (fn i => i = start) rest then
                SOME (start,
                  start + Arbnum.toLargeInt (wordsSyntax.size_of source))
              else NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      val fixed = intervals (List.mapPartial block links)
      val numbered = List.map
        (fn name => (Redblackmap.find (position, name), name)) names
      val numbered = Listsort.sort
        (fn ((i, _), (j, _)) => IntInf.compare (i, j)) numbered
      fun covered (i, _) =
        List.exists (fn (start, stop) => start <= i andalso i < stop) fixed
      fun candidates viable =
        if List.null numbered orelse List.exists covered numbered then seq.empty
        else blocks fixed numbered owners active viable
    in
      {claims=claims, owners=owners, candidates=candidates}
    end

  (* Treat each aligned equation as a choice. Resolve the common rigid
     structure first, then refine the same substitution as each choice adds
     new constraints. The original unifier checks the completed match. *)
  local
    structure G = SmtReplayGraph
    structure U = SmtReplayUnify
  in
  fun turn_equations flexible check sides =
    let
      val graph = G.new ()
      val root = G.root_scope graph
      val variables = HOLset.listItems flexible
      val nodes = List.map (G.variable graph root G.SolverFlexible) variables
      val scope = G.new_scope graph root (ListPair.zip (variables, nodes))
      val refine = U.refine graph {scope=scope,flexible=nodes}
      fun import term = #node (G.import_uncapped graph scope term)
      val compare = SmtSkeletonProve.new_semantic_order ()
      val order = Lib.pair_compare (compare, compare)
      val empty = Redblackset.empty order

      datatype view = Leaf
        | Application of (Term.term * Term.term) * (Term.term * Term.term)
        | Equation of (Term.term * Term.term) * (Term.term * Term.term)
      fun view (left, right) =
        if boolSyntax.is_eq left andalso boolSyntax.is_eq right then
          Equation (boolSyntax.dest_eq left, boolSyntax.dest_eq right)
        else if Term.is_comb left andalso Term.is_comb right then
          let
            val (f, x) = Term.dest_comb left
            val (g, y) = Term.dest_comb right
          in Application ((f, g), (x, y)) end
        else Leaf

      fun proof turned =
        let
          val saved = ref (Redblackmap.mkDict order)
          fun combine (a, c) (b, d) op_eq =
            Thm.MK_COMB (Thm.MK_COMB (Thm.REFL op_eq, walk (a, c)),
              walk (b, d))
          and walk (key as (left, right)) =
            if Portable.pointer_eq (left, right) then Thm.REFL right
            else
              case Redblackmap.peek (!saved, key) of
                SOME theorem => theorem
              | NONE =>
                  let
                    val theorem =
                      case view key of
                        Equation ((a, b), (c, d)) =>
                          let val operator = Term.rator (Term.rator right)
                          in
                            if Redblackset.member (turned, key) then
                              Thm.TRANS (Conv.SYM_CONV right)
                                (combine (a, d) (b, c) operator)
                            else combine (a, c) (b, d) operator
                          end
                      | Application (operator, operand) =>
                          Thm.MK_COMB (walk operator, walk operand)
                      | Leaf => Thm.REFL right
                    val () = saved := Redblackmap.insert (!saved, key, theorem)
                  in theorem end
        in walk sides end

      fun search [] [] _ _ turned =
            if Redblackset.isEmpty turned then NONE else check (proof turned)
        | search [] ((key, (a, b), (c, d)) :: choices) subst seen turned =
            (case search [(a, c), (b, d)] choices subst seen turned of
               SOME answer => SOME answer
             | NONE => search [(a, d), (b, c)] choices subst seen
                         (Redblackset.add (turned, key)))
        | search ((key as (left, right)) :: pending) choices subst seen
            turned =
            if Portable.pointer_eq (left, right) orelse
               Redblackset.member (seen, key) then
              search pending choices subst seen turned
            else
              let val seen = Redblackset.add (seen, key)
              in
                case view key of
                  Leaf =>
                    (case refine (subst, [(import left, import right)]) of
                       NONE => NONE
                     | SOME subst => search pending choices subst seen turned)
                | Application (operator, operand) =>
                    search (operator :: operand :: pending) choices subst seen
                      turned
                | Equation (left, right) =>
                    search pending ((key, left, right) :: choices) subst seen
                      turned
              end
    in
      if HOLset.isEmpty flexible then NONE
      else search [sides] [] U.empty_substitution empty empty
    end
  end

end
