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

  fun declared vars term =
    Term.is_var term andalso HOLset.member (vars, term)

  fun either f (left, right) =
    case f (left, right) of NONE => f (right, left) | found => found

  fun polarity term =
    let
      fun strip positive tm =
        if boolSyntax.is_neg tm then
          strip (not positive) (boolSyntax.dest_neg tm)
        else (positive, tm)
    in strip true term end

  fun opposite (left, right) =
    let
      val (sign, atom) = polarity left
      val (other_sign, other_atom) = polarity right
    in sign <> other_sign andalso Term.aconv atom other_atom end

  datatype introduction =
      Directed of Term.term
    | Reversible of Term.term * Term.term

  (* Read only the definition-bearing positions of the printed formula.
     A pointwise name takes exactly the distinct variables it binds. *)
  fun introduced vars target =
    let
      val (binders, body) = boolSyntax.strip_forall target
      val bound = HOLset.addList (Term.empty_tmset, binders)
      fun name_of term =
        let val (name, arguments) = boolSyntax.strip_comb term in
          if declared vars name andalso not (HOLset.member (bound, name))
             andalso Lib.list_eq Term.aconv arguments binders
          then SOME name else NONE
        end
      fun definition (name, body) =
        let val value = Term.list_mk_abs (binders, body) in
          if HOLset.member (SmtReplayImport.free_variables_dag value, name)
          then NONE else SOME (boolSyntax.mk_eq (name, value))
        end
      fun orientation (named, value) =
        let val (positive, named) = polarity named in
          Option.mapPartial (fn name => definition (name,
            if positive then value else boolSyntax.mk_neg value))
            (name_of named)
        end
      fun relation (left, right) =
        case (orientation (left, right), orientation (right, left)) of
          (SOME eq, SOME rev_eq) => SOME (Reversible (eq, rev_eq))
        | (SOME eq, NONE) => SOME (Directed eq)
        | (NONE, SOME eq) => SOME (Directed eq)
        | _ => NONE
      fun alternatives clause =
        case Lib.total boolSyntax.dest_disj clause of
          SOME (left, right) => [(left, right), (right, left)]
        | NONE => []
      fun boolean ((literal, value), (other_literal, other_value)) =
        let
          val (positive, named) = polarity literal
          val (other_positive, other_named) = polarity other_literal
          val positive_value = if positive then other_value else value
        in
          if positive <> other_positive andalso Term.aconv named other_named
             andalso opposite (value, other_value)
          then relation (named, positive_value)
          else NONE
        end
      fun equations term =
        case Lib.total boolSyntax.dest_eq term of
          NONE => []
        | SOME (left, right) =>
            List.mapPartial (fn (side, value) =>
              Option.map (fn name => (name, value)) (name_of side))
              [(left, right), (right, left)]
      fun first f [] = NONE
        | first f (x :: xs) =
            case f x of NONE => first f xs | found => found
      fun conditional pair =
        either (fn ((negated, yes), (test, no)) =>
          if Term.aconv (boolSyntax.mk_neg test) negated then
            let
              fun from_then (name, then_value) =
                first (fn (other_name, else_value) =>
                  if Term.aconv name other_name then definition (name,
                    boolSyntax.mk_cond (test, then_value, else_value))
                  else NONE) (equations no)
            in
              case List.mapPartial from_then (equations yes) of
                [equation] => SOME (Directed equation)
              | _ => NONE
            end
          else NONE) pair
      fun clauses (left, right) =
        let val rights = alternatives right in
          first (fn left => first (fn right =>
            case boolean (left, right) of
              NONE => conditional (left, right)
            | found => found) rights) (alternatives left)
        end
      fun single_clause (literal, value) =
        if boolSyntax.is_neg literal then
          Option.mapPartial (fn name => definition (name, value))
            (name_of (boolSyntax.dest_neg literal))
        else NONE
    in
      if HOLset.numItems bound <> List.length binders then NONE
      else
        case Lib.total boolSyntax.dest_eq body of
          SOME sides => relation sides
        | NONE =>
            (case Lib.total boolSyntax.dest_conj body of
               SOME pair => clauses pair
             | NONE =>
                 (case List.mapPartial single_clause (alternatives body) of
                    [equation] => SOME (Directed equation)
                  | _ => NONE))
    end

  (* A rewrite can state which input atom a fresh Boolean names.
     Only consider a single literal, with no names or local binders on its
     value side. A conjunction giving several possible assignments is not
     such a link. *)
  fun literal_alias vars equation =
    let
      fun orient (left, right) =
        let
          val (positive, name) = polarity left
          val (input_positive, atom) = polarity right
        in
          if declared vars name andalso Term.type_of name = Type.bool andalso
             not (Option.isSome (SmtSkeletonProve.skeleton_children atom))
             andalso HOLset.isEmpty (HOLset.intersection
               (vars, SmtReplayImport.free_variables_dag atom))
          then SOME (name, boolSyntax.mk_eq (name,
                 if positive = input_positive then atom
                 else boolSyntax.mk_neg atom))
          else NONE
        end
    in Option.mapPartial (either orient)
         (Lib.total boolSyntax.dest_eq equation)
    end

  (* References have no premises here; their entries are visited in order.
     Record each rewrite once, retaining whether it occurs outside binders. *)
  fun collect_rewrites proof =
    let
      val compare = SmtSkeletonProve.new_semantic_order ()
      fun visit global (node, (seen, rewrites)) =
        case node of
          Z3_Proof.REWRITE target =>
            (case Redblackmap.peek (seen, target) of
               NONE => (Redblackmap.insert (seen, target, global),
                        target :: rewrites)
             | SOME false =>
                 (if global then Redblackmap.insert (seen, target, true)
                  else seen, rewrites)
             | SOME true => (seen, rewrites))
        | Z3_Proof.PROOF_BIND (_, body) => visit false (body, (seen, rewrites))
        | _ => List.foldl (visit global) (seen, rewrites)
            (Z3_Proof.proofterm_premises node)
      val (seen, rewrites) = Redblackmap.foldl
        (fn (id, node, found) =>
          visit (not (Z3_Proof.proof_step_under_binder proof id)) (node, found))
        (Redblackmap.mkDict compare, []) (Z3_Proof.proof_steps proof)
    in
      List.map (fn target =>
        (target, Redblackmap.find (seen, target))) (List.rev rewrites)
    end

  fun intro_definitions vars targets =
    let
      fun read (target, (forms, introductions)) =
        case Termtab.lookup forms target of
          SOME _ => (forms, introductions)
        | NONE =>
            case introduced vars target of
              NONE => (forms, introductions)
            | SOME relation =>
                let val equations = case relation of
                    Directed equation => [equation]
                  | Reversible (equation, reverse) => [equation, reverse]
                in (Termtab.update (target, equations) forms,
                    relation :: introductions) end
      val (forms, introductions) =
        List.foldl read (Termtab.empty, []) targets
      fun names (Directed equation, (directed, aliases, endpoints)) =
            (HOLset.add (directed, boolSyntax.lhs equation),
             aliases, endpoints)
        | names (Reversible (equation, reverse),
                 (directed, aliases, endpoints)) =
            let
              val left = boolSyntax.lhs equation
              val right = boolSyntax.lhs reverse
            in (directed, Termtab.cons_list (left, right)
                  (Termtab.cons_list (right, left) aliases),
                right :: left :: endpoints) end
      val in_order = List.rev introductions
      val (directed, aliases, endpoints) =
        List.foldl names (Term.empty_tmset, Termtab.empty, []) in_order
      val defined = HOLset.addList (directed, endpoints)

      (* Each candidate waits only for the introduced names in its RHS.
         Reaching one name can make any of its dependent candidates ready. *)
      fun register equation (waiting, ready) =
        let
          val deps = HOLset.intersection (defined,
            SmtReplayImport.free_variables_dag (boolSyntax.rhs equation))
          val pending =
            if HOLset.isEmpty deps then (waiting, equation :: ready)
            else
              let
                val candidate = (equation, ref (HOLset.numItems deps))
                fun wait (dep, table) =
                  Termtab.cons_list (dep, candidate) table
              in (HOLset.foldl wait waiting deps, ready) end
        in (deps, pending) end
      fun add (Directed equation, (pending, candidates)) =
            let val (deps, pending) = register equation pending in
              (pending, Termtab.cons_list (boolSyntax.lhs equation, deps)
                candidates)
            end
        | add (Reversible (equation, reverse), (pending, candidates)) =
            let
              val (_, pending) = register equation pending
              val (_, pending) = register reverse pending
            in (pending, candidates) end
      val ((waiting, ready), candidates) =
        List.foldl add ((Termtab.empty, []), Termtab.empty) in_order
      val reached = ref Term.empty_tmset
      val selected = ref []
      fun reach name ready =
        let
          fun notify ((equation, remaining), ready) =
            (remaining := !remaining - 1;
             if !remaining = 0 then equation :: ready else ready)
        in
          reached := HOLset.add (!reached, name);
          List.foldl notify ready (Termtab.lookup_list waiting name)
        end
      fun drain [] = ()
        | drain (equation :: ready) =
            let val name = boolSyntax.lhs equation in
              if HOLset.member (!reached, name) then drain ready
              else (selected := equation :: !selected;
                    drain (reach name ready))
            end
      val () = drain (List.rev ready)

      (* Only root a residual component when no directed candidate can
         anchor it from outside. The same dependency sets used to register
         waiters tell whether each candidate needs one of these members. *)
      val inspected = ref Term.empty_tmset
      fun component [] members order = (members, List.rev order)
        | component (name :: rest) members order =
            if HOLset.member (!inspected, name) then
              component rest members order
            else
              (inspected := HOLset.add (!inspected, name);
               component (List.revAppend (Termtab.lookup_list aliases name,
                                          rest))
                 (HOLset.add (members, name)) (name :: order))
      fun free name = not (HOLset.member (directed, name))
      fun seed name =
        if HOLset.member (!reached, name) orelse
           HOLset.member (!inspected, name) then ()
        else
          let
            val (members, order) = component [name] Term.empty_tmset []
            fun internal deps =
              Option.isSome (HOLset.find
                (fn dep => HOLset.member (members, dep)) deps)
            fun waits_within name =
              List.all internal (Termtab.lookup_list candidates name)
          in
            case List.find free order of
              SOME root =>
                if List.all waits_within order then drain (reach root [])
                else ()
            | NONE => ()
          end
      val () = List.app seed (List.rev endpoints)
      val () = if HOLset.isSubset (directed, !reached) then ()
        else raise Feedback.mk_HOL_ERR "Z3_FreshDefinitions"
          "intro_definitions" "cyclic introduced names"
    in (forms, List.rev (!selected)) end

  fun consistent_literals vars targets =
    let
      fun add (target, links) =
        case literal_alias vars target of
          NONE => links
        | SOME (name, equation) =>
            Termtab.map_default (name, SOME equation)
              (fn NONE => NONE
                | SOME previous => if Term.aconv previous equation
                  then SOME previous else NONE) links
    in
      Termtab.fold (fn (name, result) => fn links =>
        case result of NONE => links
        | SOME equation => Termtab.update (name, equation) links)
        (List.foldl add Termtab.empty targets) Termtab.empty
    end

  type rewrite = {target : Term.term,
                  variables : Term.term HOLset.set Susp.susp,
                  oriented : unit -> Term.term}
  type pack_rewrite = int * Term.term * Term.term HOLset.set
  type pack_index = (Term.term, pack_rewrite list) Redblackmap.dict
  fun sequence_definition (name, kind) =
    let
      open Z3_Proof
      fun constant thy constant = Term.prim_mk_const {Thy=thy, Name=constant}
      val string = #1 (Type.dom_rng (Term.type_of name)) =
        SmtLib_Theories.UnicodeStrings.string_ty
      fun select string_name seq_name =
        constant "smtstringz3" (if string then string_name else seq_name)
      fun side string_name seq_name left =
        Term.mk_comb (select string_name seq_name,
          if left then boolSyntax.T else boolSyntax.F)
      val head = side "smtstr_witness_head" "seq_witness_head"
      val rest = side "smtstr_witness_rest" "seq_witness_rest"
      val value =
        case kind of
          PrefixSuffix => select "smtstr_witness_suffix" "seq_witness_suffix"
        | CommonPrefix =>
            if string then constant "smtstringz3" "smtstr_witness_prefix"
            else constant "rich_list" "lcp2"
        | LeftHead => head true
        | RightHead => head false
        | LeftRest => rest true
        | RightRest => rest false
      val inst = Type.match_type (Term.type_of value) (Term.type_of name)
    in boolSyntax.mk_eq (name, Term.inst inst value) end

  type proof_data = {rewrites : rewrite list Susp.susp,
                     sequence_definitions : Term.term list Susp.susp,
                     stated : link list Susp.susp,
                     packs : pack_index Susp.susp,
                     named : (Term.term list Termtab.table * Term.term list)
                       Susp.susp,
                     boolean_aliases : Term.term Termtab.table Susp.susp}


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
      fun scan ({target, variables, ...} : rewrite, (id, index)) =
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

  (* Source orientation is independent of the definitions and placements
     tested by a proposal. Allow a new attempt after a resource refusal. *)
  fun orient_rewrite target =
    let
      val saved = ref NONE
      fun orient target =
        boolSyntax.rhs (Thm.concl
          (SmtReplayCanon.z3_rewrite_canon_conv target))
        handle Conv.UNCHANGED => target
      fun read () =
        case !saved of
          SOME term => term
        | NONE =>
            let
              val ((term, step_limit), local_limit) =
                SmtResource.track_local_limits
                  (SmtResource.track_step_breach orient) target
              val _ = if step_limit orelse local_limit then ()
                      else saved := SOME term
            in term end
    in read end

  fun prepare proof =
    let
      val vars = Z3_Proof.proof_vars proof
      val steps = Susp.delay (fn () => collect_rewrites proof)
      val free_variables = Susp.delay (fn () =>
        SmtReplayImport.new_free_variable_cache
          SmtResource.max_bv_replay_term_nodes)
      val rewrites = Susp.delay (fn () =>
        List.map (fn (target, _) =>
          {target=target, oriented=orient_rewrite target,
           variables=Susp.delay (fn () =>
             Susp.force free_variables target)}) (Susp.force steps))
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
      {rewrites=rewrites, stated=stated, packs=packs,
       sequence_definitions=Susp.delay (fn () =>
         List.map sequence_definition (Z3_Proof.sequence_witnesses proof)),
       named=Susp.delay (fn () =>
         case Z3_Proof.proof_introductions proof of
           [] => (Termtab.empty, [])
         | targets => intro_definitions vars targets),
       boolean_aliases=Susp.delay (fn () => consistent_literals vars
         (List.mapPartial (fn (target, global) => if global
             then SOME target else NONE) (Susp.force steps)))}
    end

  fun rewrites (data : proof_data) = Susp.force (#rewrites data)
  fun stated (data : proof_data) = Susp.force (#stated data)
  fun sequence_definitions (data : proof_data) =
    Susp.force (#sequence_definitions data)
  fun named (data : proof_data) = Susp.force (#named data)
  fun boolean_aliases (data : proof_data) = Susp.force (#boolean_aliases data)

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

  (* Index the available FP inputs by width on each side of the equation. *)
  fun packed_directions {declared, flexible} eligible inspect target =
    let
      val (left, right) = boolSyntax.dest_eq target
      fun free term = Susp.delay (fn () =>
        HOLset.listItems (SmtReplayImport.free_variables_dag term))
      val left_free = free left
      val right_free = free right
      fun add_input (variable, index) =
        if HOLset.member (declared, variable) then index
        else
          case float_width variable of
            NONE => index
          | SOME width => Redblackmap.insert (index, width,
              variable :: Option.getOpt (Redblackmap.peek (index, width), []))
      fun direction (fp, fp_free, circuit, circuit_free) =
        case List.filter (fn variable =>
               is_word variable andalso HOLset.member (flexible, variable)
               andalso eligible variable)
               (Susp.force circuit_free) of
          [] => []
        | words =>
            inspect fp circuit words (List.foldr add_input
              (Redblackmap.mkDict Arbnum.compare) (Susp.force fp_free))
        handle Feedback.HOL_ERR _ => []
    in
      (Susp.delay (fn () => direction (left, left_free, right, right_free)),
       Susp.delay (fn () => direction (right, right_free, left, left_free)))
    end

  val sign_word_type = wordsSyntax.mk_int_word_type 1

  (* A projected carrier can own bits if the opposite side has an input
     of its width. No pack definition is needed to check those bits. *)
  fun packed_carriers context (target, projected) =
    let
      fun eligible word = Term.type_of word <> sign_word_type andalso
        HOLset.member (projected, word)
      fun carriers _ _ words inputs =
        List.filter (fn word => Option.isSome
          (Redblackmap.peek (inputs, wordsSyntax.size_of word))) words
      val (forward, backward) = packed_directions context eligible carriers
        target
    in Susp.force forward @ Susp.force backward end

  fun packed_choices fp circuit words inputs =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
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
                    [Term.type_of index, sign_word_type])
                  val const = Term.mk_thy_const
                    {Thy="smtfloat", Name=name, Ty=ty}
                in
                  signs := HOLset.add (!signs, Term.mk_comb (const, index))
                end
            | _ => ()
          end
        else ()
      val () = if List.exists (fn word =>
          Term.type_of word = sign_word_type) words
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

  (* Prefer distinct new owners before permitting checked aliases.
     Sign choices do not participate in the input ownership constraint. *)
  fun packed_candidates {declared, flexible, linked} target =
    let
      val (forward, backward) = packed_directions
        {declared=declared, flexible=flexible} (Lib.K true) packed_choices
        target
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
  fun blocks fixed names (words : owner list) active {viable,checkpoint} =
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
      (* A cooperative pause precedes expansion. Neither duplicate table
         is updated across a checkpoint before its lazy result is published. *)
      fun expand work = case checkpoint of
          NONE => work ()
        | SOME check => seq.delay (fn () => (check (); work ()))
      fun place preferred (i, capacity, owners, pending, hits, empty_block) =
        expand (fn () => case pending of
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
                fun step owner = expand (fn () =>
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
                  end)
              in seq.bind (seq.fromList (first @ rest)) step end)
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
