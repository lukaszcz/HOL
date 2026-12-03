(* Copyright (c) 2026 The HOL4 contributors. *)
structure Z3_DefinitionClosureTests =
struct
  open HolKernel Parse testutils
  structure G = SmtReplayGraph
  structure E = SmtReplayDefinitionEnvironment
  structure D = SmtReplayGroundDefinitions
  structure P = Z3_DefinitionProjection
  val limit = 10000
  fun require message yes = if yes then () else raise Fail message
  fun refuses action = (action ();false) handle Feedback.HOL_ERR _ => true
  fun clean theorem =
    let val (tags,_) = Tag.dest_tag (Thm.tag theorem)
    in null (Tag.axioms_of (Thm.tag theorem)) andalso
       List.all (fn tag => tag = "DISK_THM") tags end
  fun imported graph scope term = #node (G.import graph scope limit term)
  fun ground () =
    let
      val graph = G.new () val scope = G.root_scope graph
      val terms = [``((\x:num. x) 2) = 2``,``(2:num) DIV 1 = 2``,
        ``(1w:word8)+1w=2w``,``(\x:num. x)=(\x:num. x)``,
        ``(q:num)=q``,``(1:num)=2``]
      val nodes = List.map (imported graph scope) terms
      val sources = nodes @ [hd nodes]
      val plan = D.prepare_complete_recorded graph
        {allocated=[],sources=sources,needed=sources,
         definitions=nodes,limit=limit}
      val proofs = D.execute plan {check_type=fn _ => ()}
      val _ = require "complete ground category/order/duplicates differ"
        (List.map #1 proofs = List.take (nodes,5) @ [hd nodes] andalso
         Portable.pointer_eq (#2 (hd proofs),#2 (List.last proofs)))
      val _ = List.app (fn (node,theorem) =>
        require "ground discharge lost exact original Source/Hyp/tags"
          (Portable.pointer_eq (Thm.concl theorem,
             G.representative graph node) andalso
           null (Thm.hyp theorem) andalso clean theorem)) proofs
      val calls = ref 0
      val _ = require "complete ground admission followed type callback"
        (refuses (fn () => ignore (D.execute
          (D.prepare_complete_recorded graph
            {allocated=[],sources=sources,needed=sources,
             definitions=nodes,limit=1})
          {check_type=fn _ => calls := !calls+1})) andalso !calls=0)
      val empty = D.execute (D.prepare_complete_recorded graph
        {allocated=[],sources=sources,needed=sources,
         definitions=[],limit=limit}) {check_type=fn _ => calls := !calls+1}
    in require "assertion truth inferred definition authority"
      (null empty andalso !calls=0) end

  fun legacy_controls () =
    let
      val x = ``closure_legacy_x:num`` val y = ``closure_legacy_y:num``
      val ground = ``((\x:num. x) 2)=2``
      val unused = boolSyntax.mk_eq (x,numSyntax.mk_plus (x,``1:num``))
      fun remove definitions variables theorem =
        Z3_ProofReplay.remove_definitions
          (HOLset.addList (Term.empty_tmset,definitions),
           HOLset.addList (Term.empty_tmset,variables),theorem)
      fun theorem definitions = List.foldl (fn (term,proof) =>
        Drule.ADD_ASSUM term proof) boolTheory.TRUTH definitions
      val defs = [boolSyntax.mk_eq (x,x),boolSyntax.mk_eq (y,``0:num``),ground]
      val result = remove (unused::defs) [x,y] (theorem defs)
      val _ = require "unused self dependency blocked actual definitions"
        (null (Thm.hyp result) andalso clean result)
      val f = ``closure_legacy_f:num->num``
      val binders = [boolSyntax.mk_eq (f,``\n:num. (closure_legacy_x:num)``),
        boolSyntax.mk_eq (x,``0:num``),
        boolSyntax.mk_eq (f,``\n:num. (closure_legacy_y:num)``),
        boolSyntax.mk_eq (y,``0:num``)]
      val bounded = remove binders [f,x,y] (theorem binders)
      val _ = require "bounded affected binder definitions lost compatibility"
        (null (Thm.hyp bounded) andalso clean bounded)
      fun grow 0 term = term
        | grow n term = let val child = grow (n-1) term
            in boolSyntax.mk_conj (child,child) end
      val large = Term.mk_abs (``n:num``,grow 21 ``closure_public:bool``)
      val retained = boolSyntax.mk_eq (large,large)
      val unrelated = remove [boolSyntax.mk_eq (x,``0:num``)] [x]
        (Drule.ADD_ASSUM retained (theorem [boolSyntax.mk_eq (x,``0:num``)]))
      val _ = require "unrelated retained binder gained an opening quota"
        ((case Thm.hyp unrelated of [term] =>
            Term.aconv term retained | _ => false)
         andalso clean unrelated)
      val bad = [boolSyntax.mk_eq (x,numSyntax.mk_plus (y,``1:num``)),
        boolSyntax.mk_eq (y,numSyntax.mk_plus (x,``1:num``))]
      val _ = require "genuine unresolved cycle gained an assignment"
        (refuses (fn () => ignore (remove bad [x,y] (theorem bad))))
    in require "direct self dependency gained an assignment"
      (refuses (fn () => ignore (remove [unused] [x] (theorem [unused])))) end

  fun projection_controls () =
    let
      val x = ``projection_x:num`` val y = ``projection_y:num``
      val z = ``projection_z:num`` val t = ``projection_t:num``
      val a = ``projection_a:num`` val p = ``projection_p:bool``
      val zero = ``0:num``
      val big = funpow 13 (fn term => numSyntax.mk_plus (term,term)) a
      val assignments = [x |-> big,y |-> zero,z |-> zero]
      fun row left right proof free =
        {source=boolSyntax.mk_eq (left,right),proof=proof,free=free}
      val large = row x big (Thm.REFL big) [x,a]
      val small = [row y zero (Thm.REFL zero) [y],
        row z y (Thm.REFL zero) [z,y]]
      val definitions = large::small
      fun prepare assignments definitions retained conclusion = P.prepare
        {assignments=assignments,definitions=definitions,
         retained=retained,conclusion=conclusion}
      val plan = case prepare assignments definitions [p] p of
          SOME plan => plan
        | NONE => raise Fail "small isolated component was not projected"
      val _ = require "projection did not remove only the isolated bindings"
        (case P.substitutions plan of [{redex,residue}] =>
           Term.term_eq redex x andalso Term.term_eq residue big | _ => false)
      fun input base = List.foldl (fn (d,th) =>
        Drule.ADD_ASSUM (#source d) th) base definitions
      fun early base = List.foldl (fn (proof,th) => Drule.PROVE_HYP proof th)
        (Thm.INST (P.substitutions plan) (input base))
        (P.early_witnesses plan)
      fun check base =
        let val result = P.finish plan (early base)
        in require "projection changed Goal/permitted Hyp/full tags"
          (Portable.pointer_eq (Thm.concl result,Thm.concl base) andalso
           HOLset.equal (Thm.hypset result,Thm.hypset base) andalso
           Tag.dest_tag (Thm.tag result) = Tag.dest_tag (Thm.tag base)) end
      val _ = check (Thm.ASSUME p)
      val _ = check (Thm.mk_oracle_thm "projection-input-tag" ([p],p))
      val _ = require "projection accepted an undischarged large early Hyp"
        (refuses (fn () => ignore (P.finish plan (input (Thm.ASSUME p)))))
      val _ = require "projection accepted an unexpected small Hyp"
        (refuses (fn () => ignore (P.finish plan
          (Drule.ADD_ASSUM ``projection_extra:bool`` (early (Thm.ASSUME p))))))
      val _ = require "projection accepted an unexpected goal"
        (refuses (fn () => ignore (P.finish plan (early boolTheory.TRUTH))))
      val wide = funpow 8 (fn term => numSyntax.mk_plus (term,term)) a
      val _ = require "projection exceeded its prospective local bound"
        (not (Option.isSome (prepare [x |-> big,y |-> wide]
          [large,row y wide (Thm.REFL wide) [y,a]] [p] p)))
      val _ = require "projection quantified a retained variable"
        (not (Option.isSome (prepare assignments definitions
          [boolSyntax.mk_eq (y,zero)] p)))
      val _ = require "projection quantified a goal variable"
        (not (Option.isSome (prepare assignments definitions [p]
          (boolSyntax.mk_eq (z,zero)))))
      val binder = Term.mk_abs (``n:num``,p)
      val _ = require "projection opened a retained binder on its miss"
        (not (Option.isSome (prepare assignments definitions
          [boolSyntax.mk_eq (binder,binder)] p)))
      (* z is unsafe; removing it must also remove y through the earlier
         z=y row, while the independent t component stays eligible. *)
      val big_z = numSyntax.mk_plus (big,z)
      val big_zero = numSyntax.mk_plus (big,zero)
      val coupled = small @ [row x big_z (Thm.REFL big_zero) [x,a,z],
        row t zero (Thm.REFL zero) [t]]
      val coupled_plan = prepare
        [x |-> big_zero,y |-> zero,z |-> zero,t |-> zero] coupled [p] p
      val _ = require "projection did not propagate transitive isolation"
        (case coupled_plan of NONE => false | SOME plan =>
          ListPair.allEq (fn (a,b) => Term.term_eq a b)
            (List.map #redex (P.substitutions plan),[x,y,z]))
      fun dirty proof = require "projection accepted a nonclosed/dirty witness"
        (refuses (fn () => ignore (prepare assignments
          [large,row y zero proof [y],List.last small] [p] p)))
      val _ = dirty (Drule.ADD_ASSUM p (Thm.REFL zero))
      val _ = dirty (Thm.mk_oracle_thm "projection-witness-tag"
        ([],boolSyntax.mk_eq (zero,zero)))
      val _ = require "projection accepted a wrong checked witness"
        (refuses (fn () => ignore (prepare assignments
          [large,row y zero (Thm.REFL ``1:num``) [y],List.last small] [p] p)))
      val deep_type = funpow 13
        (fn ty => Type.mk_type ("fun",[ty,ty])) numSyntax.num
      val typed = Term.mk_var ("projection_deep_type",deep_type)
      val _ = require "projection admitted an oversized type annotation"
        (not (Option.isSome (prepare [x |-> big,typed |-> typed]
          [large,row typed typed (Thm.REFL typed) [typed]] [p] p)))
    in () end

  (* The discarded binder and ordinary DAG both exceed the BV unfolded
     quota. Neither is an operand of the checked packed identity worker. *)
  fun no_new_refusals () =
    let
      fun remove variables definitions =
        let
          val theorem = List.foldl (fn (term,proof) =>
            Drule.ADD_ASSUM term proof) boolTheory.TRUTH definitions
        in Z3_ProofReplay.remove_definitions
          (HOLset.addList (Term.empty_tmset,definitions),
           HOLset.addList (Term.empty_tmset,variables),theorem) end
      fun closed label theorem = require label
        (Portable.pointer_eq (Thm.concl theorem,boolSyntax.T) andalso
         null (Thm.hyp theorem) andalso clean theorem)
      fun shared combine depth atom = if depth=0 then atom
        else let val child = shared combine (depth-1) atom
             in combine (child,child) end
      val x = ``closure_no_refusal_x:num``
      val large = Term.mk_abs (``n:num``,
        shared boolSyntax.mk_conj 21 ``closure_no_refusal_public:bool``)
      val discarded = Term.mk_comb
        (Term.mk_comb (``K:num->(num->bool)->num``,``1:num``),large)
      fun ground yes = boolSyntax.mk_eq
        (boolSyntax.mk_cond (yes,``0:num``,discarded),``0:num``)
      val assignment = boolSyntax.mk_eq (x,``0:num``)
      val _ = closed "ground EVAL opened its discarded binder"
        (remove [] [ground boolSyntax.T])
      val _ = closed "ground Source entered unrelated assignment resolution"
        (remove [x] [ground boolSyntax.T,assignment])
      val false_source = ground boolSyntax.F
      val retained = remove [] [false_source]
      val _ = require "unevaluated nonoriented Source gained binder admission"
        (Portable.pointer_eq (Thm.concl retained,boolSyntax.T) andalso
         HOLset.equal (Thm.hypset retained,
           HOLset.addList (Term.empty_tmset,[false_source])) andalso
         clean retained)
      val big = shared numSyntax.mk_plus 21 ``closure_no_refusal_a:num``
      val word = ``closure_no_refusal_word:word4``
      val anchor = ``closure_no_refusal_anchor:word4``
      val bits = List.tabulate (4,fn i => Term.mk_var
        ("closure_no_refusal_bit" ^ Int.toString i,Type.bool))
      val vector = bitstringSyntax.mk_v2w
        (listSyntax.mk_list (bits,Type.bool),fcpSyntax.mk_int_numeric_type 4)
      val bit_definitions = List.tabulate (4,fn i => boolSyntax.mk_eq
        (List.nth (bits,i),wordsSyntax.mk_word_bit
          (numSyntax.term_of_int (3-i),word)))
      fun packed (reverse,fresh) =
        let
          val definitions = [boolSyntax.mk_eq (x,big),
            boolSyntax.mk_eq (word,anchor),boolSyntax.mk_eq (word,vector)] @
            (if fresh then [] else bit_definitions)
          val definitions = if reverse then List.map
            (fn term => let val (left,right) = boolSyntax.dest_eq term
              in boolSyntax.mk_eq (right,left) end) definitions
            else definitions
        in closed "packed SCC bounded an unrelated ordinary acyclic DAG"
          (remove (x::word::bits) definitions) end
    in List.app packed [(false,false),(true,false),
         (false,true),(true,true)] end

  (* A checked self word identity is a closed law of the packed SCC, and
     a binder residue that mentions an assigned variable is normalized. *)
  fun packed_laws () =
    let
      val x = ``closure_packed_x:num``
      val f = ``closure_packed_f:num->num``
      val word = ``closure_packed_word:word4``
      val anchor = ``closure_packed_anchor:word4``
      val bits = List.tabulate (4,fn i => Term.mk_var
        ("closure_packed_bit" ^ Int.toString i,Type.bool))
      val vector = bitstringSyntax.mk_v2w
        (listSyntax.mk_list (bits,Type.bool),fcpSyntax.mk_int_numeric_type 4)
      val family = [boolSyntax.mk_eq (word,anchor),
        boolSyntax.mk_eq (word,vector)] @ List.tabulate (4,fn i =>
          boolSyntax.mk_eq (List.nth (bits,i),wordsSyntax.mk_word_bit
            (numSyntax.term_of_int (3-i),word)))
      val assignment = boolSyntax.mk_eq
        (x,``closure_packed_a + closure_packed_a:num``)
      val binder = boolSyntax.mk_eq (f,``\n:num. (closure_packed_x:num)``)
      fun remove identity =
        let
          val definitions = identity :: assignment :: binder :: family
          val theorem = List.foldl (fn (term,proof) =>
            Drule.ADD_ASSUM term proof) boolTheory.TRUTH definitions
        in Z3_ProofReplay.remove_definitions
          (HOLset.addList (Term.empty_tmset,definitions),
           HOLset.addList (Term.empty_tmset,f::x::word::bits),theorem) end
      val result = remove ``closure_packed_word =
        closure_packed_word && (closure_packed_word:word4)``
      val _ = require "packed SCC lost its identity law or binder definition"
        (Portable.pointer_eq (Thm.concl result,boolSyntax.T) andalso
         null (Thm.hyp result) andalso clean result)
      val refusal = (ignore (remove ``closure_packed_word =
          closure_packed_word + (1w:word4)``);"")
        handle Feedback.HOL_ERR detail => Feedback.message_of detail
    in require "refuted self word identity became a packed law"
      (String.isPrefix "no unreferenced variables" refusal andalso
       String.isSuffix "direct_self_candidate_count=1" refusal) end

  fun run () =
    (tprint "Bounded projection preserves isolation, Hyp, tags and fallback";
     projection_controls ();OK ();
     tprint "Definition closure preserves discarded binders and acyclic DAGs";
     no_new_refusals ();OK ();
     tprint "Packed SCC keeps checked word identities and affected binders";
     packed_laws ();OK ();
     tprint "Complete ground definitions retain checked legacy families";
     ground ();OK ();
     tprint "Legacy one-shot definition closure preserves unused/cycle policy";
     legacy_controls ();OK ())
end
