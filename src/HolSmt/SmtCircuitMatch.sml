(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtCircuitMatch :> SmtCircuitMatch =
struct
  open HolKernel boolSyntax
  structure G = SmtReplayGraph
  val ERR = Feedback.mk_HOL_ERR "SmtCircuitMatch"
  fun left proof = lhs (Thm.concl proof)
  fun right proof = rhs (Thm.concl proof)
  fun normalize term =
    (SmtWordGraph.normalize term
     handle Feedback.HOL_ERR error =>
       if SmtResource.is_limit error then
         SmtResource.steering_rung_keep_error (fn () =>
           SmtWordGraph.normalize_retaining_sources_with_steering_import []
             (fn _ => raise Conv.UNCHANGED) term)
       else raise Feedback.HOL_ERR error)
    handle Conv.UNCHANGED => Thm.REFL term

  val xor = Term.prim_mk_const {Thy="HolSmt",Name="xor"}

  datatype gate =
      Constant of bool
    | Input
    | Copy of G.node
    | Negate of G.node
    | And of G.node * G.node
    | Or of G.node * G.node
    | Xor of G.node * G.node
    | Equal of G.node * G.node
    | Implies of G.node * G.node
    | If of G.node * G.node * G.node

  fun children gate =
    case gate of
      Copy a => [a]
    | Negate a => [a]
    | And (a,b) => [a,b]
    | Or (a,b) => [a,b]
    | Xor (a,b) => [a,b]
    | Equal (a,b) => [a,b]
    | Implies (a,b) => [a,b]
    | If (a,b,c) => [a,b,c]
    | _ => []

  fun gate graph node =
    case SmtBooleanGraph.bounded_gate_application graph node of
      SOME (head,[]) =>
        if Teq head then Constant true else if Feq head then Constant false
        else Input
    | SOME (head,[a]) =>
        if Term.same_const head negation then Negate a else Input
    | SOME (head,[a,b]) =>
        if Term.same_const head conjunction then And (a,b)
        else if Term.same_const head disjunction then Or (a,b)
        else if Term.same_const head implication then Implies (a,b)
        else if Term.same_const head xor then Xor (a,b)
        else if G.type_of graph a = Type.bool andalso
                Term.same_const head equality then Equal (a,b)
        else Input
    | SOME (head,[a,b,c]) =>
        if Term.same_const head conditional then If (a,b,c)
        else Input
    | _ => Input

  fun node_table () = SmtPointerTable.new
    {hint=Word.fromInt o G.node_id,initial=31,plateau=Array.maxLen}
  fun memo table node fnc = SmtPointerTable.memo_with (op =) table node fnc
  fun size graph node =
    let val limit = SmtResource.max_metric in
      Option.getOpt (G.unfolded_nodes graph G.RawNodes (limit - 1) node,limit)
    end

  fun apply_list_operator operator law equation =
    let val apply = Term.rator (operator (left equation)) in
      Conv.CONV_RULE (Conv.BINOP_CONV (Conv.REWR_CONV law))
        (Thm.AP_TERM apply equation)
    end

  fun list_equations 0 _ = []
    | list_equations n equation =
        apply_list_operator listSyntax.mk_hd listTheory.HD equation ::
        list_equations (n - 1)
          (apply_list_operator listSyntax.mk_tl listTheory.TL equation)

  fun bit word index = wordsSyntax.mk_index (word,numSyntax.term_of_int index)

  (* Normalize a local vector in one shared conversion. The equations for
     its projections are local witnesses and may refer to earlier owners. *)
  fun projections width equation =
    let val (owner,rhs) = dest_eq equation
        val assumption = Thm.ASSUME equation in
      if Term.type_of owner = Type.bool then
        [Thm.TRANS assumption (normalize rhs)]
      else
        let
          val n = width (Term.type_of owner)
          val indices = List.tabulate (n,Lib.I)
          val rhs_bits = List.map (bit rhs) indices
          val normalized = list_equations n
            (normalize (listSyntax.mk_list (rhs_bits,Type.bool)))
          fun lift (index,proof) =
            let val projection = bit owner index
                val (function,numeral) = Term.dest_comb projection
                val head = Term.rator function
            in Thm.TRANS (Thm.AP_THM (Thm.AP_TERM head assumption) numeral)
                 proof end
        in ListPair.map lift (indices,normalized) end
    end

  type stage = {fact : Thm.thm, owner : Term.term,
                bits : (G.node * G.node * Thm.thm) list}
  type circuit = {graph : G.graph, stages : stage list,
                  root : G.node, conclusion : Thm.thm,
                  candidates : G.node list,
                  operation : G.node -> gate, width : Type.hol_type -> int}

  type bridge = {hypotheses : Term.term list, theorem : Thm.thm}
  type context =
    {projections : (Term.term, Thm.thm list) Redblackmap.dict ref,
     equalities : (Term.term * Term.term, bridge list) Redblackmap.dict ref}

  fun new_context () =
    let val compare = SmtSkeletonProve.new_semantic_order () in
      {projections=ref (Redblackmap.mkDict compare),
       equalities=ref
         (Redblackmap.mkDict (Lib.pair_compare (compare,compare)))}
    end

  fun build ({projections=cache,...} : context) {definitions,goal} : circuit =
    let
      val graph = G.new ()
      val scope = G.root_scope graph
      val admission = SmtWordGraph.new_type_admission ()
      fun width ty = Arbnum.toInt (SmtWordGraph.word_width admission ty)
      val limit = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      fun import term = G.import graph scope limit term
      val lowered = normalize goal
      val source = import (right lowered)
      val root = #node source
      val conclusion = Thm.TRANS lowered (#bridge source)
      fun import_bit theorem =
        let
          val from = import (left theorem)
          val to = import (right theorem)
          val proof = Thm.TRANS (Thm.SYM (#bridge from))
            (Thm.TRANS theorem (#bridge to))
        in (#node from,#node to,proof) end
      fun project equation =
        case Redblackmap.peek (!cache,equation) of
          SOME result => result
        | NONE =>
            let val result = projections width equation in
              cache := Redblackmap.insert (!cache,equation,result);
              result
            end
      fun stage equation =
        {fact=Thm.ASSUME equation,owner=lhs equation,
         bits=List.map import_bit (project equation)}
      val stages = List.map stage definitions
      val owners = HOLset.addList (Term.empty_tmset,List.map #owner stages)
      val aliases = List.foldl (fn ((a,b,_),table) =>
        Redblackmap.insert (table,G.node_id a,b))
        (Redblackmap.mkDict Int.compare) (List.concat (List.map #bits stages))
      val gates = node_table ()
      fun operation node = memo gates node (fn () =>
        case Redblackmap.peek (aliases,G.node_id node) of
          SOME rhs => Copy rhs
        | NONE => gate graph node)
      val native = node_table ()
      fun independent node = memo native node (fn () =>
        case G.view graph node of
          G.Variable (_,variable) => not (HOLset.member (owners,variable))
        | G.Application (a,b) => independent a andalso independent b
        | G.Constant _ => true
        | _ => false)
      val extra = List.map (#node o import) [T,F]
      val candidates = List.filter (fn node =>
        G.type_of graph node = Type.bool andalso independent node)
        (G.reachable graph (root :: extra))
    in {graph=graph,stages=stages,root=root,
        conclusion=conclusion,candidates=candidates,
        operation=operation,width=width} end

  fun setup memory = Profile.profile_with_exn_name "circuit-match/setup"
    (SmtWordGraph.with_shared_schemas (build memory))

  (* Word bits of the same input share the leading-zero distribution. *)
  fun native_input term =
    if Term.is_var term then SOME (term,NONE)
    else
      case Lib.total wordsSyntax.dest_index term of
        SOME (word,index) =>
          if Term.is_var word andalso numSyntax.is_numeral index then
            SOME (word,SOME (Arbnum.toInt (numSyntax.dest_numeral index)))
          else NONE
      | NONE => NONE

  val initial_samples = 4096
  fun sampler ({graph,stages,candidates,operation,width,...} : circuit) =
    let
      val vertices = node_table ()
      val atoms = ref []
      fun visit node = memo vertices node (fn () =>
        case operation node of Input => atoms := node :: !atoms
          | operator => List.app visit (children operator))
      val _ = List.app visit candidates
      val _ = List.app (fn {bits,...} => List.app (visit o #2) bits) stages
      val atoms = List.rev (!atoms)
      val count = length atoms
      val seed = ref (0wxA8B3191D : Word32.word)
      fun random () =
        let
          val a = Word32.xorb (!seed,Word32.<< (!seed,0w13))
          val b = Word32.xorb (a,Word32.>> (a,0w17))
          val c = Word32.xorb (b,Word32.<< (b,0w5))
        in seed := c; c end
      fun below n = Word32.toInt (Word32.mod (random (),Word32.fromInt n))
      val limits = ref (Redblackmap.mkDict Term.compare)
      fun cutoffs word =
        case Redblackmap.peek (!limits,word) of
          SOME result => result
        | NONE =>
            let
              val n = width (Term.type_of word)
              val result = Vector.tabulate (initial_samples,fn i =>
                if i mod 2 = 0 then n else below (n + 1))
            in limits := Redblackmap.insert (!limits,word,result); result end
      val inputs = ref (Redblackmap.mkDict Term.compare)
      fun is_native node = SmtWordGraph.independent_leaves
        [G.representative graph node]
      fun assign (index,node) =
        let
          val term = G.representative graph node
          val native = is_native node
          val bias = case if native then native_input term else NONE of
              SOME (word,SOME bit) => SOME (cutoffs word,bit)
            | _ => NONE
          fun value i =
            if i = 0 then false else if i = 1 then true
            else if i - 2 < count then i - 2 = index
            else if i - 2 - count < count then index <= i - 2 - count
            else Word32.andb (random (),0w1) = 0w1 andalso
              (case bias of NONE => true
                | SOME (cutoff,bit) => bit < Vector.sub (cutoff,i))
          fun chunk first =
            let fun loop j bits =
              if j = 32 then bits else loop (j + 1)
                (if value (first + j) then
                   Word32.orb (bits,Word32.<< (0w1,Word.fromInt j))
                 else bits)
            in IntInf.fromLarge (Word32.toLargeInt (loop 0 0w0)) end
          fun pack first bits =
            if first < 0 then bits else pack (first - 32)
              (IntInf.orb (IntInf.<< (bits,0w32),chunk first))
          val column = ref (pack (initial_samples - 32) 0)
        in
          if native then inputs := Redblackmap.insert (!inputs,term,column)
          else ();
          (G.node_id node,column)
        end
      val columns = List.foldl (fn ((id,column),table) =>
        Redblackmap.insert (table,id,column)) (Redblackmap.mkDict Int.compare)
        (Portable.mapi (fn index => fn node => assign (index,node)) atoms)
      val samples = ref initial_samples
      val seen_models = ref (Redblackset.empty
        (List.collate (Lib.pair_compare (Term.compare,Lib.bool_compare))))
      val generation = ref 0
      val values = node_table ()
      fun mask () = IntInf.<< (1,Word.fromInt (!samples)) - 1
      fun complement value = IntInf.xorb (mask (),value)
      fun eval node = memo values node (fn () =>
        case operation node of
          Constant b => if b then mask () else 0
        | Input => !(Redblackmap.find (columns,G.node_id node))
        | Copy a => eval a
        | Negate a => complement (eval a)
        | And (a,b) => IntInf.andb (eval a,eval b)
        | Or (a,b) => IntInf.orb (eval a,eval b)
        | Xor (a,b) => IntInf.xorb (eval a,eval b)
        | Equal (a,b) => complement (IntInf.xorb (eval a,eval b))
        | Implies (a,b) => IntInf.orb (complement (eval a),eval b)
        | If (a,b,c) =>
            let val test = eval a in
              IntInf.orb (IntInf.andb (test,eval b),
                IntInf.andb (complement test,eval c)) end)
      fun signature_of value =
        if IntInf.andb (value,1) = 0 then (value,false)
        else (complement value,true)
      fun compare (a,b) =
        case Int.compare (size graph a,size graph b) of
          EQUAL => Int.compare (G.node_id a,G.node_id b)
        | order => order
      val ordered = Listsort.sort compare candidates
      fun index () = List.foldr (fn (node,table) =>
        let val (key,negative) = signature_of (eval node)
        in Redblackmap.insertWith (fn (old,new) => new @ old)
          (table,key,[(node,negative)]) end)
        (Redblackmap.mkDict IntInf.compare) ordered
      val signatures = ref (index ())
      fun candidates node =
        let val (key,negative) = signature_of (eval node) in
          case Redblackmap.peek (!signatures,key) of
            NONE => []
          | SOME entries =>
              List.map (fn (candidate,other) => (candidate,negative <> other))
                entries
        end
      fun observe assignments =
        let
          val usable = Listsort.sort
            (Lib.pair_compare (Term.compare,Lib.bool_compare))
            (List.filter (fn (term,_) =>
              Option.isSome (Redblackmap.peek (!inputs,term))) assignments)
        in
          if null usable orelse Redblackset.member (!seen_models,usable)
          then ()
          else
            let val sample = IntInf.<< (1,Word.fromInt (!samples))
                fun set (term,value) = if value then
                  let val column = Redblackmap.find (!inputs,term)
                  in column := IntInf.orb (!column,sample) end else ()
            in
              seen_models := Redblackset.add (!seen_models,usable);
              List.app set usable;
              samples := !samples + 1;
              generation := !generation + 1;
              SmtPointerTable.clear values;
              signatures := index ()
            end
        end
    in {candidates=candidates,observe=observe,
        generation=fn () => !generation} end

  fun unmatched_selected_in memory select input =
    let val circuit = setup memory input
        val {candidates,...} = sampler circuit
        fun count ({owner,bits,...} : stage,total) =
          let fun missing index ((_,rhs,_) :: bits) result =
                if select (owner,index) andalso null (candidates rhs) then
                  missing (index + 1) bits (result + 1)
                else missing (index + 1) bits result
                | missing _ [] result = result
          in missing 0 bits total end
    in List.foldl count 0 (#stages circuit) end

  fun unmatched input =
    unmatched_selected_in (new_context ()) (fn _ => true) input

  fun cut graph lookup =
    let
      val seen = node_table ()
      fun item node = G.representative graph node
      fun extract (node,NONE) = Thm.REFL (item node)
        | extract (_,SOME theorem) = theorem
      fun visit node = memo seen node (fn () =>
        case lookup node of
          hit as SOME _ => hit
        | NONE =>
            case G.view graph node of
              G.Application (a,b) =>
                (case (visit a,visit b) of
                   (NONE,NONE) => NONE
                 | (l,r) =>
                     let val proof = Thm.MK_COMB (extract (a,l),extract (b,r))
                     in SOME (Thm.TRANS
                       (Thm.ALPHA (item node) (left proof)) proof) end)
            | _ => NONE)
    in fn node => extract (node,visit node) end

  fun prove_with_context (memory as {equalities,...} : context) words input =
    let
      val circuit as {graph,stages,root,conclusion,...} = setup memory input
      val admission = HOLset.addList (Term.empty_tmset,#definitions input)
      fun available ({hypotheses,...} : bridge) =
        List.all (fn h => HOLset.member (admission,h)) hypotheses
      val projected = node_table ()
      val sample = Profile.profile_with_exn_name "circuit-match/simulation"
        sampler circuit
      val all_facts = List.map #fact stages
      val matched = ref (Redblackmap.mkDict Int.compare)
      val aliases = ref (Redblackmap.mkDict Int.compare)
      fun item node = G.representative graph node
      val lookup = fn node => Redblackmap.peek (!matched,G.node_id node)
      fun checked_alias node = case lookup node of
          SOME equation => SOME equation
        | NONE => Redblackmap.peek (!aliases,G.node_id node)
      fun closure_using allow_retained observe facts proposition =
        let
          val goal = if null facts then proposition else
            mk_imp (SmtCircuitSat.balanced_conjunction_term
              (List.map Thm.concl facts),proposition)
          val candidate =
            SmtWordGraph.prove_candidate_in words observe goal
            handle Feedback.HOL_ERR error =>
              if allow_retained andalso SmtResource.is_limit error then
                SOME (SmtWordGraph.prove_with_retained_in words goal)
              else raise Feedback.HOL_ERR error
          fun apply theorem = if null facts then theorem
            else Thm.MP theorem (SmtCircuitSat.balanced_conjunction facts)
        in Option.map apply candidate end
      fun closure observe facts proposition =
        let val (a,b) = dest_eq proposition in
          if Portable.pointer_eq (a,b) then SOME (Thm.REFL a)
          else closure_using false observe facts proposition
        end
      val not_not = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES
      fun negate theorem = Thm.AP_TERM negation theorem
      fun remember (bit,node,negative,theorem) =
        let
          val source = item node
          val key = G.node_id node
          val old = lookup node
          fun anchored () = if negative then
              Thm.TRANS (Thm.SYM (Thm.SPEC source not_not))
                (negate (Thm.SYM theorem))
            else Thm.SYM theorem
          fun alias equation = aliases := Redblackmap.insert
            (!aliases,G.node_id bit,equation)
        in
          if Teq source orelse Feq source then alias theorem
          else
            case old of
              SOME earlier =>
                let val earlier = if negative then negate earlier else earlier
                    val bridge = Thm.TRANS theorem earlier
                    val result = right bridge
                in
                  alias (if is_neg result andalso is_neg (dest_neg result)
                         then Thm.TRANS bridge
                           (Thm.SPEC (dest_neg (dest_neg result)) not_not)
                         else bridge)
                end
            | NONE => matched := Redblackmap.insert (!matched,key,anchored ())
        end
      val definitions = ref (Redblackmap.mkDict Term.compare)
      fun support transitive goal =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          val used = SmtReplayCanon.new_pointer_table ()
          fun owner variable = if Term.is_var variable then
              Redblackmap.peek (!definitions,variable) else NONE
          fun projection term =
            case Lib.total wordsSyntax.dest_index term of
              SOME (word,index) =>
                (case (owner word,Lib.total numSyntax.dest_numeral index) of
                   (SOME ({bits,...} : stage),SOME n) =>
                     if Arbnum.< (n,Arbnum.fromInt (length bits)) then
                       SOME (#3 (List.nth (bits,Arbnum.toInt n)))
                     else NONE
                 | _ => NONE)
            | NONE => NONE
          fun visit term facts =
            if not (SmtPointerTable.mark seen term) then facts
            else
              case owner term of
                SOME {fact,...} => retain fact facts
              | NONE =>
                  case projection term of
                    SOME proof => retain proof facts
                  | NONE =>
                      if Term.is_comb term then
                        let val (operator,operand) = Term.dest_comb term in
                          visit operator (visit operand facts) end
                      else facts
          and retain proof facts =
            if not (SmtPointerTable.mark used (Thm.concl proof)) then facts
            else if transitive then visit (right proof) (proof :: facts)
            else proof :: facts
        in visit goal [] end
      fun stage (entry as {bits,owner,...} : stage, earlier : stage list) =
        let
          fun prove_bit (bit,rhs,origin) =
            let
              val rewrite = cut graph checked_alias
              val tried = ref (Redblackset.empty
                (Lib.pair_compare (Int.compare,Lib.bool_compare)))
              fun seek [] = NONE
                | seek ((node,negative) :: rest) =
                    let val key = (G.node_id node,negative) in
                      if Redblackset.member (!tried,key) then seek rest
                      else
                        let
                          val _ = tried := Redblackset.add (!tried,key)
                          val version = #generation sample ()
                          val candidate = if negative then mk_neg (item node)
                            else item node
                          val exact = (item bit,candidate)
                          fun prove_new () =
                            let
                              val bridge = rewrite node
                              val bridge =
                                if negative then negate bridge else bridge
                              val local_view = rewrite rhs
                              val target =
                                mk_eq (right local_view,right bridge)
                              fun restore proof =
                                Thm.TRANS (Thm.TRANS origin local_view)
                                  (Thm.TRANS proof (Thm.SYM bridge))
                              fun adjacent () =
                                let val facts = support false target in
                                  case if null facts then NONE
                                       else closure NONE facts target of
                                    SOME proof => SOME proof
                                  | NONE => if null earlier then NONE else
                                      let
                                        val required = support true target
                                        val projected =
                                          if length required > length facts
                                          then closure NONE required target
                                          else NONE
                                      in
                                        case projected of
                                          SOME proof => SOME proof
                                        | NONE =>
                                            closure (SOME (#observe sample))
                                              (List.map #fact earlier) target
                                      end
                                end
                              val observe = if null earlier
                                then SOME (#observe sample) else NONE
                            in Option.map restore
                              (case closure observe [] target of
                                 proof as SOME _ => proof
                               | NONE => adjacent ()) end
                          val saved = Option.getOpt
                            (Redblackmap.peek (!equalities,exact),[])
                          fun save proof =
                            let val scoped = {hypotheses=Thm.hyp proof,
                                              theorem=proof}
                            in equalities := Redblackmap.insert
                               (!equalities,exact,scoped :: saved); proof end
                          val result =
                            (case List.find available saved of
                               SOME {theorem,...} => SOME
                                 (SmtSkeletonProve.exact_equality
                                    (item bit) candidate theorem)
                             | NONE => Option.map save (prove_new ()))
                            handle Feedback.HOL_ERR error =>
                              if SmtResource.is_limit error then
                                raise Feedback.HOL_ERR error else NONE
                        in case result of
                             SOME proof => SOME (bit,node,negative,proof)
                           | NONE => seek (if #generation sample () = version
                               then rest else #candidates sample rhs)
                        end
                    end
            in seek (#candidates sample rhs) end
          fun recover (bit as (owner,rhs,origin)) =
            case SmtPointerTable.probe_with (op =) projected rhs of
              SmtPointerTable.Bound (previous,proof) =>
                let val alias = Thm.TRANS origin (Thm.SYM proof)
                    val alias = case checked_alias previous of
                      SOME equality => Thm.TRANS alias equality | NONE => alias
                in aliases := Redblackmap.insert
                     (!aliases,G.node_id owner,alias) end
            | SmtPointerTable.Unbound place =>
                Option.app (fn proof =>
                  (remember proof;
                   SmtPointerTable.settle projected place rhs (owner,origin)))
                  (prove_bit bit)
        in
          definitions := Redblackmap.insert (!definitions,owner,entry);
          List.app recover bits;
          entry :: earlier
        end
      val _ = Profile.profile_with_exn_name "circuit-match/levels"
        (List.foldl stage []) stages
      fun finish () =
        let
          val reduced = cut graph checked_alias root
          fun close facts =
            case closure_using true NONE facts (right reduced) of
              SOME theorem => theorem
            | NONE => raise ERR "prove" "circuit closure refuted"
          val proof = SmtResource.or_else (fn () => close [])
            (fn () => close all_facts)
        in Thm.EQ_MP (Thm.SYM (Thm.TRANS conclusion reduced)) proof end
    in Profile.profile_with_exn_name "circuit-match/closure" finish () end

  fun prove_in words input = prove_with_context (new_context ()) words input
  fun prove input = prove_in (SmtWordGraph.new_context ()) input
end
