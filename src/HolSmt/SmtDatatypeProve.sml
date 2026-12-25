(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB datatype lemmas. *)

structure SmtDatatypeProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtDatatypeProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  val with_metis_limit = SmtResource.with_metis_limit

  (* The total cap on one exhaustiveness proof attempt's datatype case
     splits (see datatype_split_fixpoint_tac).  Every split simplifies its
     branches of the goal again, so the cap shrinks with the initial
     target's size: 256 splits up to 256-node targets, 65536 div the
     target's nodes beyond. *)
  val max_exhaustiveness_splits = 256
  val max_exhaustiveness_split_nodes = 65536
  fun exhaustiveness_split_cap t =
    Int.min (max_exhaustiveness_splits,
      Int.max (1, max_exhaustiveness_split_nodes div
        SmtResource.term_nodes_up_to max_exhaustiveness_split_nodes t))

  fun unsupported t =
    raise ERR "datatype_prove"
      ("unsupported th-lemma shape: theory=datatype; checked replay is only " ^
       "implemented for TypeBase datatype disjointness, injectivity, " ^
       "selector/tester, case-split reconstruction, exhaustiveness, " ^
       "and acyclicity lemmas; conclusion=" ^
       Library.term_to_string t)

  local
    fun closure_for initial =
      let
        val {type_id, ...} = SmtSkeletonProve.new_type_admission_context ()
        (* Initial types are already listed, but may still have unlisted
           arguments. IDs also identify equal, independently built types. *)
        val types = ref (Redblackmap.fromList Int.compare
          (List.map (fn ty => (type_id ty, false)) initial))
        fun visit (ty, tys) =
          let val id = type_id ty in
            case Redblackmap.peek (!types, id) of
              SOME true => tys
            | seen =>
                let
                  val _ = types := Redblackmap.insert (!types, id, true)
                  val tys = if Option.isSome seen then tys else ty :: tys
                in
                  if Type.is_vartype ty then tys
                  else List.foldl visit tys (#2 (Type.dest_type ty))
                end
          end
      in visit end
  in

  fun subterms t = HolKernel.find_terms (fn _ => true) t

  (* The types of [subterms t], in the order a fold over that list adds
     them.  That list holds every occurrence of a shared subterm, so each
     term object is visited once here instead, children before their
     parent and operands before operators, the list's order.  Objects are
     told apart by pointer: comparing two equal but separately built
     objects walks every path through them. *)
  fun term_types t =
    let
      val visit_type = closure_for []
      val table = ref (Array.array (64, [] : Term.term list))
      val entries = ref 0
      fun insert buckets tm =
        let val index = SmtResource.pointer_bucket (Array.length buckets) tm
        in Array.update (buckets, index, tm :: Array.sub (buckets, index)) end
      fun seen tm =
        List.exists (fn old => Portable.pointer_eq (old, tm))
          (Array.sub (!table,
             SmtResource.pointer_bucket (Array.length (!table)) tm))
      fun add tm =
        let
          val old = !table
          val _ =
            if !entries < 2 * Array.length old then () else
              let val grown = Array.array (2 * Array.length old, [])
              in Array.app (List.app (insert grown)) old; table := grown end
        in insert (!table) tm; entries := !entries + 1 end
      fun visit (tm, tys) =
        if seen tm then tys
        else
          let
            val _ = add tm
            val tys =
              if Term.is_abs tm then visit (Term.body tm, tys)
              else if Term.is_comb tm then
                let val (operator, operand) = Term.dest_comb tm
                in visit (operator, visit (operand, tys)) end
              else tys
          in visit_type (Term.type_of tm, tys) end
    in visit (t, []) end
  end

  fun has_constructors ty =
    case TypeBase.fetch ty of
      NONE => false
    | SOME tyi => not (List.null (TypeBasePure.constructors_of tyi))

  fun type_has_name thy tyop ty =
    let val {Thy, Tyop, ...} = Type.dest_thy_type ty
    in Thy = thy andalso Tyop = tyop end
    handle Feedback.HOL_ERR _ => false

  (* These TypeBase types have an earlier semantic owner in the replay
     ladder.  In particular, [num] must not make every arithmetic or word
     term look like a datatype obligation merely because it occurs as an
     index or subterm.  Lists, products, sums, and options stay here: their
     constructor laws are genuine datatype facts even when another rung
     owns operations over a related theory such as sequences. *)
  fun earlier_rung_type ty =
    ty = Type.bool orelse ty = numSyntax.num orelse
    type_has_name "smtfloat" "smtfp" ty orelse
    type_has_name "smtfloat" "smt_rounding" ty orelse
    type_has_name "binary_ieee" "float" ty

  fun datatype_owned_type ty =
    has_constructors ty andalso not (earlier_rung_type ty)

  fun constructors_of ty =
    case TypeBase.fetch ty of
      NONE => raise ERR "constructors_of" "type is not a datatype"
    | SOME tyinfo => List.map (TypeBasePure.cinst ty)
        (TypeBasePure.constructors_of tyinfo)

  (* HOL has no primitive tester constant.  The checked SMT encoding of a
     tester is its canonical TypeBase case expression. *)
  fun datatype_tester_term ty constructor scrutinee =
    let
      val constructors = constructors_of ty
      val _ = if Term.type_of scrutinee = ty andalso
          List.exists (Term.aconv constructor) constructors then () else
        raise ERR "datatype_tester_term"
          "tester constructor/scrutinee does not belong to datatype instance"
      fun clause constructor' =
        let
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor')
          val vars = List.map Term.genvar doms
          val pattern = Term.list_mk_comb (constructor', vars)
          val result =
            if Term.same_const constructor constructor' then boolSyntax.T
            else boolSyntax.F
        in
          (pattern, result)
        end
    in
      TypeBase.mk_case
        (scrutinee, List.map clause constructors)
    end

  (* Inferred endpoints depend on the declaration, not just the scrutinee's
     size. Admit the COMPLETE tester disjunction before any generic prover.
     The continuation belongs to the caller, not a process-wide policy. *)
  fun datatype_split_target admit scrutinee =
    let
      val _ = admit scrutinee
      val ty = Term.type_of scrutinee
      val testers = List.map (fn constructor =>
        let val tester = datatype_tester_term ty constructor scrutinee
            val _ = admit tester
        in tester end) (constructors_of ty)
      val target = boolSyntax.list_mk_disj testers
      val _ = admit target
    in target end

  fun datatype_types t =
    List.filter has_constructors (term_types t)

  (* A read-only syntactic index, NOT a simpset or a matching net. Equality
     patterns are indexed by their endpoint heads too: canonicalisation can
     add EQT wrappers or reverse a negated equality. A schematic head is a
     wildcard. Only admitted theorems become generic rewrite patterns. *)
  fun head_key tm =
    let val head = #1 (boolSyntax.strip_comb tm)
    in if Term.is_const head then
      let val {Thy,Name,...} = Term.dest_thy_const head
      in SOME (Thy ^ "." ^ Name) end
    else NONE end

  fun pattern_keys tm =
    if boolSyntax.is_eq tm then
      let
        val (l,r) = boolSyntax.dest_eq tm
        val keys = List.mapPartial Lib.I (pattern_keys l @ pattern_keys r)
      in if null keys then [head_key tm] else List.map SOME keys end
    else [head_key tm]

  fun rewrite_keys tm =
    if boolSyntax.is_forall tm then
      rewrite_keys (#2 (boolSyntax.dest_forall tm))
    else if boolSyntax.is_conj tm then
      let val (l,r) = boolSyntax.dest_conj tm
      in rewrite_keys l @ rewrite_keys r end
    else if boolSyntax.is_imp_only tm then
      let val (_,r) = boolSyntax.dest_imp_only tm
      in if Term.aconv r boolSyntax.F then [NONE] else rewrite_keys r end
    else if boolSyntax.is_eq tm then
      let val (l,r) = boolSyntax.dest_eq tm
      in pattern_keys
        (if Term.aconv l boolSyntax.T orelse Term.aconv l boolSyntax.F
         then r else l) end
    else if boolSyntax.is_neg tm then
      pattern_keys (boolSyntax.dest_neg tm)
    else if Term.aconv tm boolSyntax.F orelse
        boolSyntax.is_res_forall tm orelse
        (case Lib.total Term.dest_thy_const
            (#1 (boolSyntax.strip_comb tm)) of
           SOME {Thy="marker",Name="Abbrev",...} => true
         | _ => false) then [NONE]
    else pattern_keys tm

  (* Immutable leaf syntax only. Activity and canonical suffix predicates
     are attached from the CURRENT simpset, never frozen in this index. *)
  fun index_fragment fragment =
    let
      val sources = simpLib.frag_rewrites fragment
      val numbered = ListPair.zip
        (List.tabulate (length sources,Lib.I),sources)
      val leaves = List.concat (List.map (fn (source,th) =>
        List.map (fn leaf => (source,leaf)) (Drule.CONJUNCTS th)) numbered)
      val ranked = ListPair.zip (List.tabulate (length leaves,Lib.I),leaves)
      fun add ((rank,entry as (_,th)),index) =
        List.foldl (fn (key,index) =>
          let val saved = Option.getOpt (Redblackmap.peek (index,key),[])
          in Redblackmap.insert (index,key,(rank,entry)::saved) end)
          index (Lib.mk_set (rewrite_keys (Thm.concl th)))
    in List.foldr add (Redblackmap.mkDict (Lib.option_compare String.compare))
         ranked end

  val initial_rewrite_indices = List.map (fn fragment =>
    (fragment,index_fragment fragment))
    (simpLib.ssfrags_of (bossLib.srw_ss ()))

  (* Fixed std_ss conversion keys use bool (BETA/UNWIND) and arithmetic
     (REDUCE). Its remaining fragments contain source rewrites. A namespace
     superset is only a cheap proof of a miss, never matching authority. *)
  val standard_rewrite_theories = Lib.mk_set ("bool" :: "arithmetic" ::
    List.concat (List.map (fn fragment => List.concat
      (List.map (fn law => List.map (#Thy o Term.dest_thy_const)
        (HolKernel.find_terms Term.is_const (Thm.concl law)))
        (simpLib.frag_rewrites fragment)))
      (simpLib.ssfrags_of numLib.std_ss)))

  (* The simpset's source rewrites, fragment by fragment, with zero-based
     source slots. The predicate tests a canonical rewrite's one-based
     suffix against deletions AFTER this particular addition; NONE means
     all suffixes survive. Read-only: no canonicalization is performed. *)
  fun rewrite_sources ss =
    let
      fun tail (_,base) =
          let val last = List.last (String.fields (Lib.equal #".") base)
          in if size last > 0 andalso CharVector.all Char.isDigit last
             then SOME last else NONE end
      fun sources [] _ _ = []
        | sources (simpLib.RULE_EXCLUSIONS exclusions :: rest)
                  deleted suffixes =
            let val patterns = map #pattern exclusions
            in sources rest (patterns @ deleted)
                 (List.mapPartial tail patterns @ suffixes)
            end
        | sources (simpLib.FRAGMENT {fragment=frag,...} :: rest)
                  deleted suffixes =
            let
              val matches = simpLib.prepare_entry_name_match deleted
              fun source (rank,(name,th)) =
                  let
                    fun active suffix = null deleted orelse
                        let
                          val (thypart,base) = case name of
                              NONE => (NONE,"<anonymous>")
                            | SOME {Thy,Name} => (SOME Thy,Name ^ suffix)
                        in not (matches thypart ("rewrite:" ^ base)) end
                    (* Named entries ALWAYS have a generated suffix. Only
                       a prefix covering every child can remove the source
                       before canonicalization. In particular, the accepted
                       key "rewrite:name" matches no child of "name". *)
                    val removed = case name of
                        NONE => not (active "")
                      | SOME {Thy,Name} => List.exists (fn (thy,base) =>
                          (thy = NONE orelse thy = SOME Thy) andalso
                          String.isPrefix ("rewrite:" ^ base ^ ".")
                            ("rewrite:" ^ Name ^ ".")) deleted
                    val selective = List.exists
                      (fn suffix => not (active ("." ^ suffix))) suffixes
                  in if not removed then
                       SOME (rank,th,if selective then
                         SOME (fn n => active ("." ^ Int.toString n))
                         else NONE)
                     else NONE end
              val rewrs = #rewrs (simpLib.dest_ssfrag frag)
              val numbered = ListPair.zip
                (List.tabulate (length rewrs,Lib.I),rewrs)
            in (frag,List.mapPartial source numbered) ::
               sources rest deleted suffixes end
        | sources (_ :: rest) deleted suffixes = sources rest deleted suffixes
      (* dest_simpset lists oldest first; walk newest first so each
         addition sees only the deletions made after it *)
    in sources (rev (#history (simpLib.dest_simpset ss))) [] [] end

  fun index_sources (fragment,sources) =
    let
      val index = case List.find (fn (saved,_) =>
          Portable.pointer_eq (saved,fragment)) initial_rewrite_indices of
          SOME (_,index) => index
        | NONE => index_fragment fragment
      val active = Array.array (length (simpLib.frag_rewrites fragment),NONE)
      val _ = List.app (fn entry as (rank,_,_) =>
        Array.update (active,rank,SOME entry)) sources
    in (index,active) end

  fun constructor_headed tm =
    let
      val (head, _) = boolSyntax.strip_comb tm
      val constructors = constructors_of (Term.type_of tm)
    in
      List.exists (fn constructor => Term.same_const head constructor)
        constructors
    end
    handle Feedback.HOL_ERR _ => false

  fun named_datatype_operands t =
    let
      fun children term =
        if Term.is_comb term then
          let val (operator,operand) = Term.dest_comb term
          in [operator,operand] end
        else []
      fun operand term =
        let val ty = Term.type_of term in
          ty <> Type.bool andalso not (Lib.can Type.dom_rng ty) andalso
          not (constructor_headed term)
        end
    in
      if SmtPointerTable.shared_enough 32 children
        {hint=SmtReplayImport.pointer_code 4,same=Portable.pointer_eq} [t]
      then SmtReplayProof.named_operands operand t
      else NONE
    end

  (* Each invocation supplies its own admission continuation. Declaration
     bundles are projected by kernel CONJUNCT rules before generic matching;
     an unrelated large conjunction must not hide a useful small equation. *)
  fun checked_procedures_using_preflight source_ss local_conversion
      split_conversions preflight checkpoint check =
  let
  (* Admission/Work/observer failures must not become proof-search misses. *)
  exception AdmissionFailure of exn
  (* Simplification visits the same term objects many times; each one is
     checked once by the procedures built here, which keep their check.
     Failures are not cached. A bucket keeps
     only its eight latest terms: equal but distinct objects share a
     bucket, and an unbounded list makes each lookup linear. *)
  val admitted_buckets = 4093
  val admitted = Array.array (admitted_buckets,[] : Term.term list)
  fun admit term =
    let
      val index = SmtResource.pointer_bucket admitted_buckets term
      val bucket = Array.sub (admitted,index)
    in
      if List.exists (fn old => Portable.pointer_eq (old,term)) bucket then ()
      else
        (check term handle primary => raise AdmissionFailure primary;
         Array.update (admitted,index,
           term :: List.take (bucket,Int.min (7,length bucket))))
    end
  fun protect f x = f x handle AdmissionFailure primary => raise primary
  fun admit_thm th = (admit (Thm.concl th);List.app admit (Thm.hyp th))
  (* Traverse consumes conversion sides with kernel congruence/TRANS, not
     as a combined matching operand. Seq keeps each side under its original
     cap; charging their temporary equality wrapper as an input would newly
     refuse a fitting near-cap sequence. Source rewrite patterns above and
     all assumptions/conditions still receive full native admission. *)
  fun admit_conversion th = if not split_conversions then admit_thm th else
    let val (left,right) = boolSyntax.dest_eq (Thm.concl th)
    in List.app admit (left::right::Thm.hyp th) end
  fun fitting th =
    (admit_thm th;true) handle failure as
        AdmissionFailure (Feedback.HOL_ERR detail) =>
      if Feedback.top_structure_of detail = "SmtReplayArithmetic" andalso
         Feedback.message_of detail =
           "arithmetic operator schema exceeds local admission" then false
      else raise failure

  fun add_thm th thms =
    if List.exists (fn th' => Term.aconv (Thm.concl th') (Thm.concl th))
      thms then thms
    else th :: thms

  fun add_thms thms acc = List.foldl (fn (th, acc) => add_thm th acc)
    acc thms

  fun conjuncts th = Drule.CONJUNCTS th handle Feedback.HOL_ERR _ => [th]

  (* Only admitted leaves reach this helper. *)
  fun with_gsym ths = ths @ List.mapPartial (Lib.total Conv.GSYM) ths

  fun harvest_uncached ty =
    let
      val one_one = List.mapPartial (Lib.total TypeBase.one_one_of) [ty]
      val distinct = List.mapPartial (Lib.total TypeBase.distinct_of) [ty]
      val case_defs = List.mapPartial (Lib.total TypeBase.case_def_of) [ty]
      val accessors =
        Option.getOpt (Lib.total TypeBase.accessors_of ty, [])
      val updates = Option.getOpt (Lib.total TypeBase.updates_of ty, [])
      val destructors = case TypeBase.fetch ty of NONE => []
        | SOME tyi => SmtLib.replay_datatype_destructor_theorems tyi
      fun leaves ths = List.filter fitting
        (List.concat (List.map conjuncts ths))
      val one_one_expanded = leaves one_one
      val distinct_expanded = leaves distinct
    in
      one_one_expanded @ with_gsym distinct_expanded @ leaves case_defs @
      leaves (accessors @ updates @ destructors)
    end

  (* Nested instances share the SAME generic TypeBase facts. Project and
     admit those facts once per invocation, not once per type argument.
     Physical identity is only an admission-cache key, never proof evidence.
     Failed checks are not cached; no state survives this local procedure. *)
  val harvested = ref ([] : (TypeBasePure.tyinfo * Thm.thm list) list)
  fun harvest_for_type ty =
    case TypeBase.fetch ty of NONE => []
    | SOME metadata =>
        (case List.find (fn (saved,_) =>
            Portable.pointer_eq (saved,metadata)) (!harvested) of
           SOME (_,facts) => facts
         | NONE =>
             let val facts = harvest_uncached ty
                 val _ = harvested := (metadata,facts) ::
                   List.take (!harvested,Int.min (15,length (!harvested)))
             in facts end)

  fun datatype_rewrite_thms t =
    List.foldl (fn (ty, acc) => add_thms (harvest_for_type ty) acc)
      [] (datatype_types t)

  fun size_thms_for_type ty =
    case Lib.total TypeBase.size_of ty of
      NONE => []
    | SOME (_, th) => List.filter fitting (conjuncts th)

  fun datatype_size_thms t =
    List.foldl (fn (ty, acc) => add_thms (size_thms_for_type ty) acc)
      [] (List.filter datatype_owned_type (datatype_types t))

  (* Large enums omit distinct_of; TypeBase instead installs EnumType's
     representation conversion. Reconstruct that checked proof locally,
     selecting just the two representation equations by syntax. Never give
     the entire declaration bundle to a generic matcher or simplifier. *)
  val enum_facts = ref ([] : (TypeBasePure.tyinfo * Thm.thm list) list)
  fun enum_representation ty =
    case TypeBase.fetch ty of NONE => []
    | SOME metadata =>
        (case List.find (fn (saved,_) =>
            Portable.pointer_eq (saved,metadata)) (!enum_facts) of
           SOME (_,facts) => facts
         | NONE =>
             let
               (* TypeBase resolves and removes the EnumType extra sexp.
                  Its proved representation bundle remains in simpls_of. *)
               val facts = List.concat (List.map conjuncts
                 (#rewrs (TypeBasePure.simpls_of metadata)))
               val _ = enum_facts := (metadata,facts) ::
                 List.take (!enum_facts,Int.min (15,length (!enum_facts)))
             in facts end)

  fun enum_equality tm =
    let
      val (left,right) = boolSyntax.dest_eq tm
      val _ = if Term.is_const left andalso Term.is_const right andalso
          not (earlier_rung_type (Term.type_of left)) andalso
          not (Term.same_const left right) then () else raise Conv.UNCHANGED
      fun equation constructor th =
        case Lib.total (boolSyntax.dest_eq o Thm.concl) th of
          SOME (lhs,rhs) =>
            Term.is_comb lhs andalso Term.aconv (Term.rand lhs) constructor
            andalso numSyntax.is_numeral rhs
        | NONE => false
      (* A fitting distinctness law is both cheaper and more general than
         optional representation reconstruction. In particular its small
         caller cap need not admit the numerals of a high-index enum. *)
      val _ = case Lib.total TypeBase.distinct_of (Term.type_of left) of
          SOME _ => raise Conv.UNCHANGED
        | NONE => ()
      val facts = enum_representation (Term.type_of left)
      fun select constructor =
        case List.find (equation constructor) facts of
          SOME th => (admit_thm th;th)
        | NONE => raise Conv.UNCHANGED
      val lth = select left
      val rth = select right
      val rep = Term.rator (boolSyntax.lhs (Thm.concl lth))
      val _ = if Term.aconv rep (Term.rator (boolSyntax.lhs (Thm.concl rth)))
        then () else raise Conv.UNCHANGED
      val _ = admit rep
      val _ = admit (boolSyntax.mk_eq
        (Term.mk_comb (rep,left),Term.mk_comb (rep,right)))
      val numeric = boolSyntax.mk_eq
        (boolSyntax.rhs (Thm.concl lth),boolSyntax.rhs (Thm.concl rth))
      val _ = List.app admit [tm,numeric]
      val eq = Thm.AP_TERM rep (Thm.ASSUME tm)
      val numeric_eq = Thm.TRANS (Thm.SYM lth) (Thm.TRANS eq rth)
      val _ = admit_thm numeric_eq
      val falsity = Conv.CONV_RULE numLib.REDUCE_CONV numeric_eq
      val _ = admit_thm falsity
      val _ = List.app admit
        [boolSyntax.mk_imp (tm,boolSyntax.F),boolSyntax.mk_neg tm,
         boolSyntax.mk_eq (tm,boolSyntax.F)]
      val result = Drule.EQF_INTRO
        (Thm.NOT_INTRO (Thm.DISCH tm falsity))
      val _ = admit_thm result
    in result end

  (* Preserve pure srw rewrites and the bounded enum conversion above, not
     arbitrary dynamic TypeBase conversions. Ask for candidates at EACH
     redex, including new operators and side conditions. There is no
     all-exported admission/search pass. *)
  val exported_indices = ref NONE
  fun rewrite_indices () =
    let val current = source_ss ()
    in case !exported_indices of
        SOME (saved,indices) =>
          if Portable.pointer_eq (saved,current) then indices
          else fresh_indices current
      | NONE => fresh_indices current
    end
  and fresh_indices current =
    let val indices = List.map index_sources (rewrite_sources current)
        val _ = exported_indices := SOME (current,indices)
    in indices end

  (* Count canonical names for a skipped (oversize) source leaf using
     syntax only. It must still occupy its original suffixes: deleting a
     generated name must not delete a different, fitting sibling instead.
     This mirrors Cond_rewr's cardinality, not its proof construction. *)
  fun rewrite_count (th,control) =
    let
      val bounded = case control of BoundedRewrites.UNBOUNDED => false
        | _ => true
      fun eqcount hypotheses (l,r) =
        let
          val loops = if Term.is_var l then Term.free_in l r
            else HolKernel.can (HolKernel.find_term (Term.aconv l)) r
          fun literal t = Term.aconv t boolSyntax.T orelse
            Term.aconv t boolSyntax.F
          fun member v = List.exists (Term.aconv v) hypotheses
          val safe = not (Term.is_var l) orelse Term.type_of l <> Type.bool
            orelse member l orelse bounded
          val extra = List.exists (fn v => not (member v) andalso
              not (List.exists (Term.aconv v) (Term.free_vars l)))
            (Term.free_vars r)
          val left = if safe andalso not extra then l
            else boolSyntax.mk_eq (l,r)
          val right = if safe andalso not extra then r else boolSyntax.T
          fun simple t = case Lib.total boolSyntax.dest_eq t of
              NONE => true
            | SOME (a,b) =>
                (Term.is_var a andalso Term.is_const b) orelse
                (Term.is_const a andalso Term.is_var b)
        in if loops andalso not bounded then 2
           else if literal l then 1
           else if boolSyntax.is_eq left andalso simple right then 2 else 1
        end
      fun terminal hypotheses conditions tm =
        if boolSyntax.is_eq tm then eqcount hypotheses (boolSyntax.dest_eq tm)
        else if boolSyntax.is_neg tm then
          let val body = boolSyntax.dest_neg tm
          in if boolSyntax.is_eq body then 2
             else if Term.is_var body andalso
                 not (List.exists (Term.aconv body) hypotheses) then 0 else 1
          end
        else if Term.aconv tm boolSyntax.T then 0
        else if Term.is_var tm andalso
            not (List.exists (Term.aconv tm) hypotheses) then 0
        else if head_key tm = SOME "marker.Abbrev" then
          let
            (* Abbrev recursively canonicalizes an UNDISCHed theorem;
               unlike ordinary leaves, its recursive calls see conditions
               as actual hypotheses. *)
            val hypotheses = conditions @ hypotheses
            val body = Term.rand tm
            val (l,r) = boolSyntax.dest_eq body
            fun pointwise (l,r) =
              if Term.is_abs r then
                let
                  val (v,b) = Term.dest_abs r
                  val fresh = Term.variant
                    (hypotheses @ Term.free_varsl [l,r]) v
                  val body = Term.subst [{redex=v,residue=fresh}] b
                in pointwise (Term.mk_comb (l,fresh),body) end
              else (r,l)
            val base = eqcount hypotheses (r,l)
          in if Term.is_abs r then
              base + eqcount hypotheses (pointwise (l,r)) else base end
          handle Feedback.HOL_ERR _ => 0
        else 1
      (* Pay for source-syntax inspection before unbounded metadata queries
         such as FV/occurrence tests. These are not proof operands. Work and
         observer exceptions remain terminal, including on skipped facts. *)
      fun pay [] = ()
        | pay (tm::rest) =
            (admit boolSyntax.T;
             case Term.dest_term tm of
               Term.COMB (f,x) => pay (f::x::rest)
             | Term.LAMB (_,b) => pay (b::rest)
             | _ => pay rest)
      val _ = pay (Thm.concl th :: Thm.hyp th)
      val branch_cache = ref []
      fun branches tm =
        case List.find (fn (saved,_) => Portable.pointer_eq (saved,tm))
            (!branch_cache) of
          SOME (_,n) => n
        | NONE =>
            let
              val n = if boolSyntax.is_conj tm then
                  let val (l,r) = boolSyntax.dest_conj tm
                  in branches l * branches r end
                else if boolSyntax.is_disj tm then
                  let val (l,r) = boolSyntax.dest_disj tm
                  in branches l + branches r end
                else if boolSyntax.is_exists tm then
                  branches (#2 (boolSyntax.dest_exists tm))
                else 1
              val _ = branch_cache := (tm,n) :: !branch_cache
            in n end
      fun negative tm =
        if boolSyntax.is_conj tm then
          let val (l,r) = boolSyntax.dest_conj tm
          in branches l * negative r end
        else if boolSyntax.is_disj tm then
          let val (l,r) = boolSyntax.dest_disj tm
          in negative l + negative r end
        else if boolSyntax.is_exists tm then
          let val (v,b) = boolSyntax.dest_exists tm
              val fresh = Term.variant (Term.free_vars b) v
          in negative (Term.subst [{redex=v,residue=fresh}] b) end
        else terminal [] [] (boolSyntax.mk_neg tm)
      fun has_abbrev tm =
        (admit boolSyntax.T;
         case Term.dest_term tm of
            Term.CONST {Thy,Name,...} => Thy = "marker" andalso Name = "Abbrev"
          | Term.COMB (f,x) => has_abbrev f orelse has_abbrev x
          | Term.LAMB (_,b) => has_abbrev b
          | _ => false)
      fun remove terms hyps = List.filter
        (fn h => not (List.exists (Term.aconv h) terms)) hyps
      fun insert tm hyps =
        if List.exists (Term.aconv tm) hyps then hyps else tm :: hyps
      fun finish hyps ants tm =
        let val remaining = remove ants hyps
            val _ = pay (remaining @ ants)
        in terminal (Term.free_varsl remaining) (Term.free_varsl ants) tm end
      (* Retain actual Hyp terms, not just their FV: native DISCH can remove
         an ORIGINAL hypothesis too. Only hypothesis-free, non-Abbrev paths
         may multiply branch counts without enumerating their contexts. *)
      fun count hyps ants tm =
        (admit boolSyntax.T;
         if boolSyntax.is_conj tm then
          let val (l,r) = boolSyntax.dest_conj tm
          in count hyps ants l + count hyps ants r end
        else if boolSyntax.is_forall tm then
          let val (v,b) = boolSyntax.dest_forall tm
              val _ = pay hyps
              val fresh = Term.variant (Term.free_varsl (b::hyps)) v
          in count hyps ants (Term.subst [{redex=v,residue=fresh}] b) end
        else if boolSyntax.is_res_forall tm then
          let val (v,p,b) = boolSyntax.dest_res_forall tm
          in count hyps ants (boolSyntax.mk_forall (v,
               boolSyntax.mk_imp (boolSyntax.mk_IN (v,p),b))) end
        else if boolSyntax.is_imp_only tm then
          let val (a,b) = boolSyntax.dest_imp_only tm
          in if null (remove ants hyps) andalso not (has_abbrev b) then
               if Term.aconv b boolSyntax.F then negative a
               else let val n = count [] [] b
                    in if n = 0 then 0 else branches a * n end
             else if boolSyntax.is_conj a then
               let val (l,r) = boolSyntax.dest_conj a
               in count (remove [l,r] hyps) ants
                    (boolSyntax.mk_imp (l,boolSyntax.mk_imp (r,b))) end
             else if boolSyntax.is_disj a then
               let val (l,r) = boolSyntax.dest_disj a
               in count (remove [l] hyps) ants (boolSyntax.mk_imp (l,b)) +
                  count (remove [r] hyps) ants (boolSyntax.mk_imp (r,b)) end
             else if boolSyntax.is_exists a then
               let val (v,body) = boolSyntax.dest_exists a
                   val _ = pay hyps
                   val fresh = Term.variant (Term.free_varsl (tm::hyps)) v
                   val body = Term.subst [{redex=v,residue=fresh}] body
               in count (remove [body] hyps) ants
                    (boolSyntax.mk_imp (body,b)) end
             else if Term.aconv b boolSyntax.F then
               (* Native NOT_INTRO preserves actual Hyp; only the outer
                  DISCHes in finish remove accumulated antecedents. *)
               finish hyps ants (boolSyntax.mk_neg a)
             else count (insert a hyps) (a::ants) b
          end
        else finish hyps ants tm)
    in count (Thm.hyp th) [] (Thm.concl th) end

  fun rewrite_fallback_ss () =
    let
      val indices = rewrite_indices ()
      val lists = SmtDatatypeListConv.procedures admit
      val compiled = ref []
      val selected = ref []
      val interrupted = ref NONE
      val controls = ref []
      fun same_leaf (NONE,NONE) = true
        | same_leaf (SOME l,SOME r) = Portable.pointer_eq (l,r)
        | same_leaf _ = false
      fun compile (entry as (_,source,survives),picked) =
        case List.find (fn ((saved,leaf),_) =>
            Portable.pointer_eq (saved,entry) andalso same_leaf (leaf,picked))
            (!compiled) of
          SOME (_,conversions) => (conversions,true)
        | NONE =>
              let
                val complete = ref true
                val (untagged,fresh_control) =
                  BoundedRewrites.dest_tagged_rewrite
                    (Option.getOpt (picked,source))
                (* Canonical siblings of ONE bounded source share its
                   counter; distinct additions of the same theorem do not. *)
                val control = case List.find (fn (saved,_) =>
                    Portable.pointer_eq (saved,entry)) (!controls) of
                    SOME (_,control) => control
                  | NONE => (controls := (entry,fresh_control):: !controls;
                             fresh_control)
                val suffix = ref 0
                fun canonical leaf =
                  if fitting leaf then
                    let
                      val rewrites = Cond_rewr.mk_cond_rewrs (leaf,control)
                      fun keep rewrite =
                        (suffix := !suffix+1;
                         if case survives of NONE => true
                              | SOME active => active (!suffix)
                         then SOME rewrite else NONE)
                    in List.mapPartial keep rewrites end
                  else (complete := false;
                    case survives of NONE => ()
                      | SOME _ => suffix := !suffix +
                          rewrite_count (leaf,control);[])
                fun conversion (th,control) =
                  let val th = Drule.SPEC_ALL th
                  in if not (fitting th) then (complete := false;NONE)
                  else
                    let
                      val left = boolSyntax.lhs
                        (#2 (boolSyntax.strip_imp (Thm.concl th)))
                      val rigid = Term.free_varsl (Thm.hyp th)
                      val bounded = case control of
                          BoundedRewrites.UNBOUNDED => false | _ => true
                      val conv = Cond_rewr.COND_REWR_CONV
                        ("datatype exported rewrite",th) bounded
                      fun apply solver stack tm =
                        let
                          val _ = case control of
                              BoundedRewrites.BOUNDED n =>
                                if !n = 0 then raise Conv.UNCHANGED else ()
                            | _ => ()
                          fun checked_solver assumptions condition =
                            (List.app admit assumptions;admit condition;
                             solver assumptions condition)
                            handle AdmissionFailure primary =>
                              (interrupted := SOME primary;
                               raise Portable.Interrupt)
                          (* Inspect the canonical SPEC_ALL rule before native
                             matching/INST. HOL_ERR means a normal rule miss;
                             failures from admit stay terminal via the outer
                             AdmissionFailure/Interrupt restoration path. *)
                          val _ = case preflight of NONE => ()
                            | SOME inspect => inspect admit th tm
                          val result = conv checked_solver stack tm
                          val _ = admit_conversion result
                          val _ = case control of
                              BoundedRewrites.BOUNDED n => n := !n - 1
                            | _ => ()
                        in result end
                    in SOME (rigid,left,apply) end
                  end
                val conversions = List.mapPartial conversion
                  (List.concat (List.map canonical (conjuncts untagged)))
                val _ = if !complete then
                    compiled := ((entry,picked),conversions) :: !compiled
                  else ()
              in (conversions,!complete) end
      fun candidates tm =
        let
          (* Query syntax is not a declaration: do not strip its quantifiers
             or implications, which may themselves be rewrite heads. *)
          fun keys tm =
            if boolSyntax.is_eq tm then
              let val (l,r) = boolSyntax.dest_eq tm
              in head_key tm :: keys l @ keys r end
            else if boolSyntax.is_neg tm then
              head_key tm :: keys (boolSyntax.dest_neg tm)
            else [head_key tm]
          val keys = List.map SOME
            (Lib.mk_set (List.mapPartial Lib.I (keys tm))) @ [NONE]
          fun add (entry as (rank,_),entries) =
            if List.exists (fn (saved,_) => saved = rank) entries
            then entries else entry::entries
          fun select (index,active) =
            let
              val whole = ref []
              fun resolve (_, (source,leaf)) =
                case Array.sub (active,source) of
                    NONE => NONE
                  | SOME (entry as (_,_,NONE)) => SOME (entry,SOME leaf)
                  | SOME entry =>
                      if Lib.mem source (!whole) then NONE
                      else (whole := source :: !whole;SOME (entry,NONE))
            in List.mapPartial resolve (Listsort.sort
              (fn ((l,_),(r,_)) => Int.compare (l,r))
              (List.foldr (fn (key,entries) => List.foldr add entries
                (Option.getOpt (Redblackmap.peek (index,key),[]))) [] keys))
            end
        in case List.find (fn (saved,_) => saved = keys) (!selected) of
            SOME (_,net) => Ho_Net.lookup tm net
          | NONE =>
              let
                val rules = List.map compile
                  (List.concat (List.map select indices))
                (* Use the SAME specificity and declaration ordering as the
                   native simplifier. No unchecked pattern enters this net. *)
                val net = List.foldr (fn (entry,net) =>
                    Ho_Net.enter entry net) Ho_Net.empty
                  (List.concat (List.map #1 rules))
                val _ = if List.all #2 rules then
                    selected := (keys,net) :: !selected else ()
              in Ho_Net.lookup tm net end
        end
      val standard = simpLib.traversedata_for_ss numLib.std_ss
      val ordinary = Traverse.dest_reducer (hd (#rewriters standard))
      (* Bag's preflight route has no local conversion. Its exported net
         already includes arbitrary user rewrite heads. On a net miss the
         fixed std_ss can only rewrite an abstraction-headed beta redex or
         a constant from its own rule/conversion namespaces. In particular
         it cannot rewrite an unrelated free function or user constructor.
         Keep this conservative namespace test local to that route: the
         other adapters may supply arbitrary local conversions.

         BOOL/UNWIND conversions use bool; REDUCE uses arithmetic (including
         its numeral operators). All other std_ss fragments contain only
         rewrites. Include EVERY namespace in those current source laws,
         not a finite grammar of permitted operands or successful rules. *)
      fun ordinary_head tm =
        let val head = #1 (boolSyntax.strip_comb tm)
        in Term.is_abs head orelse
          (Term.is_const head andalso Lib.mem
            (#Thy (Term.dest_thy_const head)) standard_rewrite_theories) end
      (* A symbolic SUC spine is a REDUCE miss, but its namespace alone
         cannot certify that: std_ss also owns source rewrites. Compile a
         conservative net from those actual sources, not a list of allowed
         SUC operands. Failure to admit a source leaves the filter disabled;
         it must not remove an otherwise supported ordinary attempt. *)
      val suc_patterns = ref NONE
      fun standard_suc_patterns () =
        case !suc_patterns of SOME patterns => patterns
        | NONE =>
          let
            val complete = ref true
            fun canonical source =
              if fitting source then
                let val (law,control) =
                      BoundedRewrites.dest_tagged_rewrite source
                    val rules = Cond_rewr.mk_cond_rewrs (law,control)
                    fun pattern (rule,_) =
                      if fitting rule then
                        let val rule = Drule.SPEC_ALL rule
                        in if fitting rule then
                          let val left = boolSyntax.lhs
                                (#2 (boolSyntax.strip_imp (Thm.concl rule)))
                          in SOME (Term.free_varsl (Thm.hyp rule),left,())
                          end
                        else (complete := false;NONE) end
                      else (complete := false;NONE)
                in List.mapPartial pattern rules end
              else (complete := false;[])
            val patterns = List.concat (List.map canonical
              (List.concat (List.map simpLib.frag_rewrites
                (simpLib.ssfrags_of numLib.std_ss))))
            val net = List.foldr (fn (entry,net) => Ho_Net.enter entry net)
              Ho_Net.empty patterns
            val result = if !complete then SOME net else NONE
            val _ = suc_patterns := SOME result
          in result end
      (* REDUCE accepts exactly numerals and SUC chains of numerals. Keep
         one physical cursor, not a structural term map or a growing scan.
         A cached SUC result also describes its child, so descending as well
         as ascending visits of an unchanged spine take constant work. *)
      val reducible_cursor = ref NONE
      fun reducible tm =
        let
          val _ = admit boolSyntax.T
          val result = case !reducible_cursor of
              SOME (saved,result) =>
                if Portable.pointer_eq (saved,tm) orelse
                    (numSyntax.is_suc saved andalso
                     Portable.pointer_eq (Term.rand saved,tm)) then result
                else compute tm
            | NONE => compute tm
          val _ = reducible_cursor := SOME (tm,result)
        in result end
      and compute tm = numSyntax.is_numeral tm orelse
        (numSyntax.is_suc tm andalso reducible (Term.rand tm))
      fun standard_suc_miss tm =
        if not (numSyntax.is_suc tm) then false
        else case standard_suc_patterns () of NONE => false
          | SOME net => null (Ho_Net.lookup tm net) andalso not (reducible tm)
      fun checked_solver solver assumptions condition =
        (List.app admit assumptions;admit condition;
         solver assumptions condition)
        handle AdmissionFailure primary =>
          (interrupted := SOME primary;raise Portable.Interrupt)
      fun ordinary_step solver stack tm =
        let
          val _ = case preflight of NONE => () | SOME _ =>
            if ordinary_head tm andalso not (standard_suc_miss tm)
            then admit tm else raise Conv.UNCHANGED
          val result = #apply ordinary
            {solver=checked_solver solver,conv=fn _ => Conv.NO_CONV,
             context= #initial ordinary,stack=stack,
             relation=(boolSyntax.equality,Thm.REFL)} tm
          (* The standard reducer may return primitive REFL on the entire
             current input. Discard this no-op before admitting a doubled
             equality wrapper: neither side is a new generic operand. The
             theorem, not pointer identity, remains the proof authority. *)
          val (left,right) = boolSyntax.dest_eq (Thm.concl result)
          val _ = if split_conversions andalso
              Portable.pointer_eq (left,right) then raise Conv.UNCHANGED
            else ()
          val _ = admit_conversion result
        in result end
      fun rewrite solver stack tm =
        let
          val _ = case preflight of NONE => admit tm | SOME _ => ()
          val selected = candidates tm
          val _ = case preflight of NONE => ()
            | SOME _ => admit boolSyntax.T
          fun full_equality () = Conv.CHANGED_CONV (#equality lists) tm
          fun equality () =
            #closed_equality lists tm handle Feedback.HOL_ERR _ =>
              full_equality () | Conv.UNCHANGED => full_equality ()
          fun list_step () =
            #normalise lists tm handle Feedback.HOL_ERR _ => equality ()
              | Conv.UNCHANGED => equality ()
          fun local_step () =
            let val _ = case preflight of NONE => ()
                  | SOME _ => raise Conv.UNCHANGED
                val result = local_conversion tm
                val _ = admit_conversion result
            in result end
            handle Feedback.HOL_ERR _ =>
              if split_conversions then raise Conv.UNCHANGED else list_step ()
              | Conv.UNCHANGED =>
              if split_conversions then raise Conv.UNCHANGED else list_step ()
          fun after_enum () =
            ordinary_step solver stack tm handle Feedback.HOL_ERR _ =>
              local_step () | Conv.UNCHANGED => local_step ()
          fun attempt [] =
                (enum_equality tm handle Feedback.HOL_ERR _ => after_enum ()
                 | Conv.UNCHANGED => after_enum ())
            | attempt (conv::rest) = conv solver stack tm
                handle Feedback.HOL_ERR _ => attempt rest
                     | Conv.UNCHANGED => attempt rest
        in attempt selected end
        handle AdmissionFailure primary =>
          (* Traverse.mapfilter2 discards arbitrary reducer exceptions, but
             propagates Interrupt. Abort immediately and restore the exact
             admission/Work/observer exception outside that boundary. *)
          (interrupted := SOME primary;raise Portable.Interrupt)
      (* Do not put this dispatcher behind std_ss's keyed rewrites. A
         more-specific exported rule (e.g. LENGTH xs + 0) must get its native
         chance before a general standard rule (n + 0) erases that redex.
         Pure srw facts compete in the checked net above; only then try the
         fixed standard root conversions, never a recursive inner SIMP. *)
      val base = List.foldl (fn (proc,ss) =>
          simpLib.++ (ss,simpLib.dproc_ss proc))
        (simpLib.++ (pureSimps.pure_ss,boolSimps.CONG_ss))
        (#dprocs standard)
      val rewrite = case checkpoint of NONE => rewrite
        | SOME check => fn solver => fn stack => fn tm =>
            (check (); rewrite solver stack tm)
      val ss = simpLib.++ (base,simpLib.conv_ss
        {name="admitted datatype exports",key=NONE,trace=2,conv=rewrite})
    in (ss,interrupted) end

  fun with_exported_rewrites prove =
    let
      val (ss,interrupted) = rewrite_fallback_ss ()
      fun restore () = case !interrupted of NONE => ()
        | SOME primary => raise AdmissionFailure primary
      val result = prove ss handle primary => (restore ();raise primary)
      val _ = restore ()
    in result end

  fun with_rewrite_fallback fallback prove thms =
    prove numLib.std_ss thms handle primary as Feedback.HOL_ERR _ =>
      if not fallback then raise primary
      else with_exported_rewrites (fn ss => prove ss thms)

  fun datatype_simp_with_rewrites rewrites fallback t =
    let
      val _ = admit t
      (* Enum disjointness needs only two small representation equations,
         not the entire set of constructor case laws or a failed size proof.
         Discover checked local rewrites before generic simplification. The
         ordinary ladder remains available if these alone do not suffice. *)
      val enums = List.mapPartial (fn eq =>
        SOME (enum_equality eq) handle Feedback.HOL_ERR _ => NONE
          | Conv.UNCHANGED => NONE)
        (HolKernel.find_terms boolSyntax.is_eq t)
      fun ordinary () =
        let val thms = rewrites ()
        in if List.null thms then unsupported t
           else with_rewrite_fallback fallback
             (fn ss => fn facts => simpLib.SIMP_PROVE ss facts t) thms
        end
    in
      if null enums then ordinary ()
      else (simpLib.SIMP_PROVE numLib.std_ss enums t
        handle Feedback.HOL_ERR _ => ordinary ())
    end

  fun datatype_simp_prove t =
    datatype_simp_with_rewrites (fn () => datatype_rewrite_thms t) true t

  fun compare_term_size (left, right) =
    Int.compare (Term.term_size left, Term.term_size right)

  fun datatype_split_terms t =
    let
      val goal_vars = Term.free_vars t
      fun is_goal_var variable =
        List.exists (Term.aconv variable) goal_vars
      fun datatype_term tm =
        let val ty = Term.type_of tm
        in
          ty <> Type.bool andalso has_constructors ty andalso
          not (constructor_headed tm) andalso
          List.all is_goal_var (Term.free_vars tm)
        end
      fun add_tm (tm, acc) =
        if List.exists (fn tm' => Term.aconv tm' tm) acc then acc
        else tm :: acc
    in
      Listsort.sort compare_term_size
        (List.foldl add_tm [] (List.filter datatype_term (subterms t)))
    end

  fun nchotomy_for_term tm =
    let
      val _ = admit tm
      val pattern = TypeBase.nchotomy_of (Term.type_of tm)
      val _ = admit_thm pattern
      (* Check the substituted conclusion before ISPEC's matching/INST.
         Term substitution here constructs syntax only, never a proof. *)
      val (variable,body) = boolSyntax.dest_forall (Thm.concl pattern)
      val types = Type.match_type (Term.type_of variable) (Term.type_of tm)
      val variable = Term.inst types variable
      val body = Term.inst types body
      val _ = admit body
      val target = Term.subst [{redex=variable,residue=tm}] body
      val _ = admit target
    in Drule.ISPEC tm pattern end

  fun split_terms_of_goal (assumptions, conclusion) =
    let
      val target = boolSyntax.list_mk_conj (conclusion :: assumptions)
      val candidates = datatype_split_terms target
      val scrutinees = List.mapPartial
        (fn term => Option.map (fn (_, scrutinee, _) => scrutinee)
          (Lib.total TypeBase.dest_case term)) (subterms target)
      fun is_scrutinee candidate =
        List.exists (Term.aconv candidate) scrutinees
      val (active, other) = List.partition is_scrutinee candidates
    in
      active @ other
    end

  (* Rediscover after every substitution: splitting an innermost application
     changes each enclosing datatype application, so a precomputed list is
     stale immediately.  The initial candidate count is a per-branch depth
     budget; recursive datatypes can introduce fresh constructor fields, but
     no branch can case-split more often than that original finite count.
     The depth budget still allows exponentially many branches, so the
     splits of one proof attempt are also capped in total: past the cap the
     attempt fails and the caller's next replay route runs. *)
  fun admit_goal (assumptions,conclusion) =
    (List.app admit assumptions;admit conclusion)

  fun admit_split_substitutions term (assumptions,conclusion) =
    let
      fun branch constructor =
        let
          val (domains,_) = boolSyntax.strip_fun (Term.type_of constructor)
          val pattern = Term.list_mk_comb
            (constructor,List.map Term.genvar domains)
          val _ = admit pattern
          val _ = admit (boolSyntax.mk_eq (term,pattern))
          val substitution = [{redex=term,residue=pattern}]
        in List.app (admit o Term.subst substitution)
             (conclusion :: assumptions) end
    in List.app branch (constructors_of (Term.type_of term)) end

  fun datatype_split_fixpoint_tac ss thms cap splits budget goal =
    (admit_goal goal;
     Tactical.THEN
      (bossLib.FULL_SIMP_TAC ss thms,
       fn simplified =>
         (admit_goal simplified;
          if budget = 0 then Tactical.ALL_TAC simplified
         else
           case split_terms_of_goal simplified of
             [] => Tactical.ALL_TAC simplified
           | split_term :: _ =>
               if !splits >= cap then
                 raise ERR "exhaustiveness_prove"
                   ("more than " ^ Int.toString cap ^
                    " datatype case splits")
               else
               (splits := !splits + 1;
                admit_split_substitutions split_term simplified;
                Tactical.THEN
                 (profile "datatype(split)"
                    Tactic.FULL_STRUCT_CASES_TAC
                    (nchotomy_for_term split_term),
                  datatype_split_fixpoint_tac ss thms cap splits (budget - 1))
                 simplified))) goal)

  fun exhaustiveness_with_rewrites rewrites fallback t =
    let
      val _ = admit t
      val thms = rewrites ()
      val budget = List.length (datatype_split_terms t)
      val cap = exhaustiveness_split_cap t
    in
      if budget = 0 then unsupported t
      (* Retry simplification, never an entire split search: each branch
         must retain its original initial-subterm split budget. *)
      else if fallback then with_exported_rewrites (fn ss =>
        Tactical.default_prover (t,
          datatype_split_fixpoint_tac ss thms cap (ref 0) budget))
      else Tactical.default_prover (t,
        datatype_split_fixpoint_tac numLib.std_ss thms cap (ref 0) budget)
    end

  fun exhaustiveness_with_fallback fallback t =
    exhaustiveness_with_rewrites (fn () => datatype_rewrite_thms t) fallback t

  fun exhaustiveness_prove t = exhaustiveness_with_fallback true t

  (* The procedures below refute the negated target.  The assumptions of the
     goal are facts, all of them but the newest ones simplified already. *)
  fun datatype_equation tm =
    boolSyntax.is_eq tm andalso
    let val ty = Term.type_of (boolSyntax.lhs tm)
    in ty <> Type.bool andalso has_constructors ty end

  (* The equation turned so that its left side can be replaced by the right
     one everywhere: a variable, or else a term that no constructor heads. *)
  fun substitution th =
    if not (datatype_equation (Thm.concl th)) then NONE
    else
      let
        val (l,r) = boolSyntax.dest_eq (Thm.concl th)
        val forward = not (HolKernel.free_in l r)
        val backward = not (HolKernel.free_in r l)
      in
        if Term.is_var l andalso forward then SOME th
        else if Term.is_var r andalso backward then SOME (Thm.SYM th)
        else if not (constructor_headed l) andalso forward then SOME th
        else if not (constructor_headed r) andalso backward then
          SOME (Thm.SYM th)
        else NONE
      end

  exception Refuted of Thm.thm

  (* Close the facts under simplification with the datatype rewrites, which
     include injectivity and distinctness, and under substitution along
     their equations.  Only a fact that a substitution changes is simplified
     again. *)
  fun saturate conv (facts, []) = facts
    | saturate conv (facts, fact :: pending) =
        let
          val fact = Conv.CONV_RULE (Conv.QCONV conv) fact
          val tm = Thm.concl fact
          val _ = admit tm
        in
          if Term.aconv tm boolSyntax.F then raise Refuted fact
          else if Term.aconv tm boolSyntax.T then
            saturate conv (facts, pending)
          else if boolSyntax.is_conj tm then
            saturate conv (facts,
              Thm.CONJUNCT1 fact :: Thm.CONJUNCT2 fact :: pending)
          else
            case substitution fact of
              NONE => saturate conv (fact :: facts, pending)
            | SOME equation =>
                let
                  val l = boolSyntax.lhs (Thm.concl equation)
                  fun occurs th = HolKernel.free_in l (Thm.concl th)
                  fun replace th = Drule.SUBS [equation] th
                  val (hit,miss) = List.partition occurs facts
                in
                  saturate conv (miss, List.map replace hit @
                    List.map (fn th => if occurs th then replace th else th)
                      pending)
                end
        end

  (* Saturate the newest [count] assumptions against the others. *)
  fun saturate_tac conv count =
    Tactical.POP_ASSUM_LIST (fn facts => fn goal =>
      Tactical.MAP_EVERY Tactic.ASSUME_TAC
        (List.rev (saturate conv
          (List.drop (facts,count), List.take (facts,count)))) goal
      handle Refuted falsity => Tactic.ACCEPT_TAC falsity goal)

  (* Split on the term that [pick] selects from the facts and saturate each
     branch with the constructor equation that it gets, until [pick] selects
     none or [depth] splits were made; then [leaf]. *)
  fun split_search conv pick leaf depth (goal as (facts,_)) =
    case if depth = 0 then NONE else pick facts of
      NONE => leaf goal
    | SOME term =>
        Tactical.THEN
          (profile "datatype(split)" Tactic.STRIP_ASSUME_TAC
             (nchotomy_for_term term),
           Tactical.THEN (saturate_tac conv 1,
             split_search conv pick leaf (depth - 1))) goal

  fun refute conv search t =
    Tactical.TAC_PROOF (([],t),
      Tactical.THEN (Tactic.CCONTR_TAC,
        Tactical.THEN (saturate_tac conv 1, search)))

  fun simplification ss rewrites =
    simpLib.SIMP_CONV ss
      (boolTheory.DE_MORGAN_THM :: boolTheory.NOT_IMP :: rewrites)

  (* A term that a case split can replace by constructor terms: a datatype
     term no constructor heads, over the variables in [free]. *)
  fun splittable free tm =
    let val ty = Term.type_of tm in
      ty <> Type.bool andalso has_constructors ty andalso
      not (constructor_headed tm) andalso
      List.all (fn v => HOLset.member (free,v)) (Term.free_vars tm)
    end

  fun free_set terms =
    HOLset.fromList Term.compare (Term.free_varsl terms)

  (* The laws of the selectors and testers of [ty]. *)
  fun inspector_laws ty =
    case TypeBase.fetch ty of
      NONE => []
    | SOME tyinfo => List.filter fitting (List.concat (List.map conjuncts
        (SmtLib.replay_datatype_destructor_theorems tyinfo @
         TypeBasePure.recognizers_of tyinfo @
         Option.getOpt (Lib.total TypeBase.accessors_of ty, []))))

  (* The selector or tester that [th] is a law of. *)
  fun inspector th =
    let
      val body = #2 (boolSyntax.strip_forall (Thm.concl th))
      val atom = if boolSyntax.is_neg body then boolSyntax.dest_neg body
        else body
      val application = if boolSyntax.is_eq atom then boolSyntax.lhs atom
        else atom
      val (head,argument) = Term.dest_comb application
    in
      if Term.is_const head andalso constructor_headed argument then SOME head
      else NONE
    end handle Feedback.HOL_ERR _ => NONE

  (* The datatype rewrites of [t], with the laws of its selectors and
     testers, and the constants these are about. *)
  fun inspection_rewrites rewrites t =
    let
      val laws = List.concat (List.map inspector_laws (datatype_types t))
    in
      (add_thms laws (rewrites ()), List.mapPartial inspector laws)
    end

  (* The term that the tester [fact] is about. *)
  fun tested inspectors fact =
    let
      val atom = if boolSyntax.is_neg fact then boolSyntax.dest_neg fact
        else fact
    in
      case Lib.total TypeBase.dest_case atom of
        SOME (_,scrutinee,_) => SOME scrutinee
      | NONE =>
          if Term.is_comb atom andalso Term.type_of atom = Type.bool andalso
             List.exists (Term.same_const (Term.rator atom)) inspectors
          then SOME (Term.rand atom) else NONE
    end

  (* The size function for [ty]: its own one for a datatype, with those of
     the type arguments, and zero for anything else. *)
  fun size_function ty =
    if not (datatype_owned_type ty) then
      Term.mk_abs (Term.genvar ty, numSyntax.zero_tm)
    else
      let
        fun domains f = #1 (boolSyntax.strip_fun (Term.type_of f))
        val (generic,_) = TypeBase.size_of ty
        val generic = Term.inst
          (Type.match_type (List.last (domains generic)) ty) generic
        val arguments = List.take (domains generic,
          length (domains generic) - 1)
      in
        Term.list_mk_comb (generic,
          List.map (size_function o #1 o Type.dom_rng) arguments)
      end

  (* Refute the equations among the facts together: take the sizes of both
     sides of each, evaluate them on the constructors, and let arithmetic
     find the contradiction, with the size of any other term as a variable.
     Equations of a cycle add up to one that has no solution. *)
  fun size_tac size_thms (facts, w) =
    let
      fun sized fact =
        let val tm = Thm.concl fact in
          if datatype_equation tm andalso
             datatype_owned_type (Term.type_of (boolSyntax.lhs tm))
          then
            SOME (Conv.CONV_RULE
              (simpLib.SIMP_CONV numLib.std_ss size_thms)
              (Thm.AP_TERM
                (size_function (Term.type_of (boolSyntax.lhs tm))) fact)
              handle Conv.UNCHANGED => fact)
          else NONE
        end
      val equations =
        List.mapPartial (sized o Thm.ASSUME) facts
      val _ = not (List.null equations) orelse unsupported w
      val size_functions = List.mapPartial (fn th =>
        Lib.total (#1 o boolSyntax.strip_comb o boolSyntax.lhs o
          #2 o boolSyntax.strip_forall o Thm.concl) th) size_thms
      fun sizes (tm, found) =
        if Term.is_comb tm then
          if List.exists (Term.same_const (#1 (boolSyntax.strip_comb tm)))
               size_functions
          then
            if List.exists (Term.aconv tm o #redex) found then found
            else {redex = tm, residue = Term.genvar numSyntax.num} :: found
          else sizes (Term.rator tm, sizes (Term.rand tm, found))
        else found
      val variables =
        List.foldl (fn (th, found) => sizes (Thm.concl th, found)) []
          equations
      val target = List.foldr
        (fn (th, rest) =>
           boolSyntax.mk_imp (Term.subst variables (Thm.concl th), rest))
        boolSyntax.F equations
      val _ = admit target
      val instance = Thm.INST
        (List.map (fn {redex,residue} =>
           {redex = residue, residue = redex}) variables)
        (SmtArithProve.prove target)
    in
      Tactic.ACCEPT_TAC
        (List.foldl (fn (th, implication) => Thm.MP implication th)
          instance equations) (facts, w)
    end

  (* Refute an equation that holds only of a cyclic value: the equations
     that follow from the negated target, taken together.  A tester among
     the facts gives the constructor of its argument. *)
  fun refute_cycle t =
    let
      val (rewrites, inspectors) =
        inspection_rewrites (fn () => datatype_rewrite_thms t) t
      val size_thms = datatype_size_thms t
      val conv = simplification numLib.std_ss rewrites
      val testers = List.length (List.filter
        (fn tm => Option.isSome (tested inspectors tm))
        (subterms t))
      fun pick facts =
        let val free = free_set facts in
          List.find (splittable free)
            (List.mapPartial (tested inspectors) facts)
        end
    in refute conv (split_search conv pick (size_tac size_thms) testers) t end

  (* A cycle below other connectives: prove the negation of each equation
     with one side inside the other, and simplify the target with these. *)
  fun refute_cyclic_equations t =
    let
      fun cyclic tm =
        datatype_equation tm andalso
        let val (l,r) = boolSyntax.dest_eq tm in
          not (Term.aconv l r) andalso
          (HolKernel.free_in l r orelse HolKernel.free_in r l)
        end
      val equations = Lib.op_mk_set Term.aconv
        (HolKernel.find_terms cyclic t)
      val refuted = List.mapPartial (fn eq =>
        Lib.total refute_cycle (boolSyntax.mk_neg eq)) equations
    in
      if List.null refuted then unsupported t
      else case List.find (fn th => Term.aconv (Thm.concl th) t) refuted of
        SOME th => th
      | NONE => simpLib.SIMP_PROVE boolSimps.bool_ss refuted t
    end

  fun acyclicity_prove t =
    (admit t;
     refute_cycle t handle Feedback.HOL_ERR _ => refute_cyclic_equations t)

  datatype metis_mode = NoMetis | BoundedMetis | SharedMetis

  fun metis_datatype_prove mode t =
    let
      val _ = admit t
      val thms = datatype_rewrite_thms t
      fun compact () =
        case named_datatype_operands t of
           SOME (goal,restore) =>
             let
               val theorem = Thm.INST restore (profile "datatype(metis-compact)"
                 (metisLib.METIS_PROVE thms) goal)
             in
               if Term.aconv (Thm.concl theorem) t then theorem
               else raise Conv.UNCHANGED
             end
         | NONE => raise Conv.UNCHANGED
    in
      if null thms then unsupported t
      else if SmtResource.metis_admits t then
        with_metis_limit (fn () => metisLib.METIS_PROVE thms t) ()
      else if mode = SharedMetis then
        (with_metis_limit compact () handle Conv.UNCHANGED => unsupported t)
      else unsupported t
    end

  fun datatype_fragment_admits t =
    Library.exists_shared_subterm (datatype_owned_type o Term.type_of) t

  fun require_datatype_fragment t =
    if datatype_fragment_admits t then ()
    else unsupported t

  (* Syntax only: never match an unchecked exported pattern. Constructor
     cycles need size reasoning, not a second generic simp/split search.
     Defer (do not discard) exported rewrites: users may export constructor
     equations too. The direct simp/exhaustiveness APIs keep their fallback. *)
  fun constructor_only t =
    let
      fun allowed tm =
        if Term.is_comb tm then
          (* The traversal will also check any application in operator
             position, so this test need not strip the whole spine. *)
          let val operator = Term.rator tm
          in Term.is_comb operator orelse Term.is_const operator end
        else if not (Term.is_const tm) then true
        else
          let
            val {Thy,Name,...} = Term.dest_thy_const tm
            val (_,range) = boolSyntax.strip_fun (Term.type_of tm)
          in
            (Thy = "min" andalso Name = "=") orelse
            (Thy = "bool" andalso List.exists (fn name => Name = name)
              ["~","/\\","\\/","==>","!","?","T","F"]) orelse
            (has_constructors range andalso
             List.exists (Term.same_const tm) (constructors_of range))
          end
    in not (Library.exists_shared_subterm (not o allowed) t) end

  (* A lemma about a compound case scrutinee, such as
     [x = SOME (THE x) \/ ~IS_SOME x] or record eta for a large conditional
     [x], holds for every value of [x]: split each outermost such scrutinee
     as a fresh variable, then instantiate back.  Smallest-first splitting
     of [x]'s inner scrutinees exhausts the split cap. *)
  fun generalized_exhaustiveness fallback t =
    let
      val goal_vars = Term.free_vars t
      fun is_goal_var variable = List.exists (Term.aconv variable) goal_vars
      fun scrutinee tm =
        Option.map (fn (_, x, _) => x) (Lib.total TypeBase.dest_case tm)
      fun candidate x =
        not (Term.is_var x) andalso not (constructor_headed x) andalso
        has_constructors (Term.type_of x) andalso
        List.all is_goal_var (Term.free_vars x)
      val compound =
        List.filter candidate (List.mapPartial scrutinee (subterms t))
      fun inside x y = not (Term.aconv x y) andalso HolKernel.free_in x y
      val outermost = Lib.op_mk_set Term.aconv (List.filter
        (fn x => not (List.exists (inside x) compound)) compound)
      val _ = not (List.null outermost) orelse unsupported t
      val vars = List.map (Term.genvar o Term.type_of) outermost
      val general = Term.subst
        (ListPair.map (fn (x, v) => {redex = x, residue = v})
          (outermost, vars)) t
      val theorem = Thm.INST
        (ListPair.map (fn (v, x) => {redex = v, residue = x})
          (vars, outermost))
        (exhaustiveness_with_fallback fallback general)
    in
      if Term.aconv (Thm.concl theorem) t then theorem else unsupported t
    end
  (* METIS comes last: a rewrite or a size argument that proves the target
     is far cheaper than a failed search.  [further] rungs run before it. *)
  fun direct_datatype_prove further mode t =
    let val _ = admit t
        val _ = profile "datatype(fragment-precondition)"
          require_datatype_fragment t
        val immediate = not (constructor_only t)
        (* These rungs start from the same term. Reuse its checked rewrite
           facts after a successful collection and retry failed collections. *)
        val collected = Susp.delay (fn () => datatype_rewrite_thms t)
        fun rewrites () = Susp.force collected
        fun simplify fallback =
          profile "datatype(simp)"
            (datatype_simp_with_rewrites rewrites fallback) t
          handle Feedback.HOL_ERR _ =>
          profile "datatype(exhaustiveness)"
            (exhaustiveness_with_rewrites rewrites fallback) t
        fun rung prove = SmtResource.budget_rung prove
        val metis =
          case mode of NoMetis => []
          | _ => [rung (fn () =>
              profile "datatype(metis)" (metis_datatype_prove mode) t)]
    in
      SmtResource.budget_ladder (rung (fn () => simplify immediate))
        (rung (fn () => profile "datatype(acyclicity)" acyclicity_prove t) ::
         (if immediate then [] else [rung (fn () => simplify true)]) @
         List.map (fn prove => rung (fn () => prove t)) further @ metis)
      handle Feedback.HOL_ERR _ => unsupported t
    end
  fun datatype_prove t = direct_datatype_prove [] SharedMetis t
  (* Z3's datatype th-lemmas only: also generalize the lemma's outermost
     compound case scrutinees. *)
  fun datatype_prove_generalizing t =
    direct_datatype_prove
      [profile "datatype(generalized)" (generalized_exhaustiveness true)]
      BoundedMetis t
  (* Rewrite replay meets many targets no datatype procedure proves; a
     METIS search on each of them spends its whole limit, and a later rewrite
     rung proves the target instead. *)
  fun datatype_prove_without_metis t =
    direct_datatype_prove [] NoMetis t

  (* Establish a datatype consequence under its actual HOL assumptions.  The
     closed implication is proved from TypeBase facts and then instantiated
     with ASSUME, so callers never discard or manufacture hypotheses. *)
  fun datatype_consequence_prove (assumptions, conclusion) =
    let
      val _ = List.app admit (conclusion :: assumptions)
      val implication = List.foldr boolSyntax.mk_imp conclusion assumptions
      val _ = admit implication
      val theorem = direct_datatype_prove [] BoundedMetis implication
    in
      List.foldl
        (fn (assumption, thm) => Thm.MP thm (Thm.ASSUME assumption))
        theorem assumptions
    end

  in
    {prove=protect datatype_prove,
     prove_without_metis=protect datatype_prove_without_metis,
     prove_generalizing=protect datatype_prove_generalizing,
     simp=protect datatype_simp_prove,
     exhaustiveness=protect exhaustiveness_prove,
     acyclicity=protect acyclicity_prove,
     consequence=protect datatype_consequence_prove,
     split_terms=protect datatype_split_terms,
     rewrites=protect datatype_rewrite_thms,
     fragment=protect datatype_fragment_admits,
     metis=protect (metis_datatype_prove SharedMetis),
     with_simpset=fn prove => protect (fn () =>
       with_exported_rewrites prove) ()}
  end

  (* Existing clients do not opt into prospective rewrite admission. *)
  fun checked_procedures_using source_ss local_conversion
      split_conversions check =
    checked_procedures_using_preflight source_ss local_conversion
      split_conversions NONE NONE check

  fun checked_procedures check =
    checked_procedures_using bossLib.srw_ss (fn _ => raise Conv.UNCHANGED)
      false check

  (* Replay-local clients can retain their own pure rewrite sources while
     sharing checked redex/condition/result admission and list conversions.
     No update is made to the ambient simpset or TypeBase. *)
  fun with_checked_rewrites_using check source_ss conversion prove =
    #with_simpset
      (checked_procedures_using source_ss conversion true check) prove

  fun with_checked_rewrites_checkpoint checkpoint check source_ss
      conversion prove =
    #with_simpset
      (checked_procedures_using_preflight source_ss conversion true
        NONE (SOME checkpoint) check) prove

  (* The callback receives the protected admission continuation, the
     canonical SPEC_ALL theorem, and the redex. Use admit for terminal
     admission failures; raise HOL_ERR directly to try the next rule. *)
  fun with_checked_rewrites_preflight check source_ss preflight prove =
    #with_simpset
      (checked_procedures_using_preflight source_ss
        (fn _ => raise Conv.UNCHANGED) true (SOME preflight) NONE check) prove

  fun default_admission () = SmtReplayArithmetic.new_shared_term_check
    SmtResource.max_bv_replay_term_nodes
  fun datatype_prove_with_admission admit t =
    #prove (checked_procedures admit) t
  fun datatype_prove_without_metis_with_admission admit t =
    #prove_without_metis (checked_procedures admit) t
  fun datatype_prove_generalizing_with_admission admit t =
    #prove_generalizing (checked_procedures admit) t
  (* Only the owner constructing the default check receives this prover.
     Caller-supplied admission continues to use the ordinary checked API.
     Retrying uses the same check for the named exhaustion proof; kernel
     INST restores the original source operands. *)
  fun native_datatype_services () =
    let
      val admit = default_admission ()
      fun prove t =
        let
          fun retry () =
            (case named_datatype_operands t of
               NONE => NONE
             | SOME (goal,restore) =>
                 SOME (Thm.INST restore (profile "datatype(source-split)"
                   (#exhaustiveness (checked_procedures admit)) goal)))
            handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
        in
          SmtReplayArithmetic.with_native_source_limit admit [t]
            (fn check => datatype_prove_generalizing_with_admission check t)
            retry
        end
    in {admit=admit,prove=prove} end

  fun datatype_consequence_prove (assumptions,conclusion) =
    #consequence (checked_procedures (default_admission ()))
      (assumptions,conclusion)
  fun datatype_rewrite_thms_with_admission admit t =
    #rewrites (checked_procedures admit) t

  (* The result of normalizing both sides of an equation with the datatype
     rewrites of the whole equation: no admitted datatype facts for the
     equation's types, no side has a datatype redex, or the two checked
     side normalizations. *)
  datatype normalization =
    NoRewrites | NoRedex | Normalized of Thm.thm * Thm.thm

  (* [t] is an equation [l = r].  The caller admits [t]; this function does
     not.  Admission and resource errors propagate unchanged, except that a
     datatype fact over the size limit is dropped (so a tight limit can give
     [NoRewrites]).  With facts, [NoRedex] is returned when neither side is
     changed by one pass of them.  A side the checked traversal leaves
     unchanged is [REFL]. *)
  fun normalize_equation_with_admission admit t =
    let
      val (l, r) = boolSyntax.dest_eq t
      val thms = datatype_rewrite_thms_with_admission admit t
      fun reducible side =
        not (Term.aconv side (boolSyntax.rhs (Thm.concl
          (Conv.QCONV (Rewrite.PURE_ONCE_REWRITE_CONV thms) side))))
      fun normalize side =
        with_checked_rewrites_using admit
          (fn () => simpLib.++ (bossLib.srw_ss (), simpLib.rewrites thms))
          (fn _ => raise Conv.UNCHANGED)
          (fn ss => simpLib.SIMP_CONV ss [] side)
        handle Conv.UNCHANGED => Thm.REFL side
    in
      if List.null thms then NoRewrites
      else if not (reducible l orelse reducible r) then NoRedex
      else
        let
          val l_thm = normalize l
          val r_thm = normalize r
        in Normalized (l_thm, r_thm) end
    end

end
