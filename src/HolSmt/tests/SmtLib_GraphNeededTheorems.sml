(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphNeededTheorems :> SmtLib_GraphNeededTheorems =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure I = SmtReplayImport
  structure P = SmtReplayProof
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  structure D = SmtReplayOwnedTransport
  structure X = SmtLib_GraphSelectedAuxiliary
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphNeededTheorems"
  type request = {head : Term.term,ordinal : int,original : Thm.thm}
  (* Receipts shared by the int and policy collectors. The owner type 'o
     and the owner's own receipt part 'x (what only that owner exposes:
     the int owner's root stock heads, nothing for the policy owner) are
     what differ. *)
  datatype norm = Normalized of
    {original : Thm.thm,kept : (Thm.thm * P.closed_fact) option}
  datatype ('o,'x) pend = Pending of
    {owner : 'o,originals : Thm.thm list,own : 'x,
     requests : request list,
     selections : {selection : SmtLib_GraphNumericStock.selection,
                   ordinal : int} list,
     resumed : bool ref,
     continuation : norm list -> ('o,'x) outcome}
  and ('o,'x) outcome = Done of GP.validation | Need of ('o,'x) pend

  (* ---- Collector pieces shared by both owners. A kit is the owner's
     raw Work charge. The walkers, select_with (Source/auxiliary
     selection), finish_with, fixed_point and resume_pending are shared.
     Left to each owner are the operations they are instantiated with:
     the atom walk, the Type walk, the stock selector, the fixed-law
     disposition, the next-roots step, the finish preparation and the
     owner's receipt part, plus the collect preamble and the result
     lift. ---- *)
  type kit = IntInf.int -> unit
  fun spend1 (k : kit) () = k 1
  fun terms_of (k : kit) th = (k 1;Thm.concl th :: Thm.hyp th)
  fun compare_terms (k : kit) (a,b) = (k 1;Term.compare (a,b))
  fun compare_thms k (a,b) =
    List.collate (compare_terms k) (terms_of k a,terms_of k b)
  fun empty_terms k () = HOLset.empty (compare_terms k)
  fun empty_thms k () = HOLset.empty (compare_thms k)

  fun select_with (k : kit) {selections,type_walk,select} head =
    let
      val _ = type_walk (Term.type_of head)
      fun find [] = NONE
        | find ((old,selection)::rest) =
            (k 1;if compare_terms k (head,old)=EQUAL then
               SOME selection else find rest)
    (* Exact typed atomic head, private to THIS original N owner.
       The first genuine selector materializes its laws ONCE. Later
       batches request that SAME retained selection/theorem object;
       Stage's original-law pointer key is not relaxed. *)
    in case find (!selections) of SOME held => held
      | NONE =>
          let val _ = k 1
              val fresh = select head
              val _ = k 1
              val _ = selections := (head,fresh) :: !selections
          in fresh end
    end

  (* [prepare] attaches the checked laws to the portfolio; it is the only
     owner-specific step. *)
  fun finish_with (k : kit) prepare accumulated proofs =
    let
      val laws = HOLset.listItems accumulated
      val _ = List.app (fn _ => k 1) laws
      fun find th = case List.find
          (fn (original,_) => compare_thms k (th,original) = EQUAL) proofs of
          SOME (_,proof) => proof
        | NONE => raise ERR "finish"
            "normalized law lost its checked proof"
      val checked = List.map find laws
    in Done (prepare checked) end

  (* What the normalization loop does with one wanted original law that no
     request is needed for. *)
  datatype unchanged = Blocked | Dropped | Kept of P.closed_fact

  (* The fixed-point loop over wanted laws. [atoms] finds the stock heads
     of the roots, [selected] selects a head, [unchanged] disposes of a
     law that needs no request, [roots_of_added] gives the next roots from
     the newly added normalized laws and the proofs so far, [finish] ends
     the loop, and [own] makes the owner's own part of a request receipt
     from the stock heads (only when a request is issued). Returns the
     loop, to be started on the initial roots. *)
  fun fixed_point (k : kit) owner
      {atoms,selected,unchanged,roots_of_added,finish,own} =
    let
      val spend1 = spend1 k
      val empty_thms = empty_thms k
      fun loop [] accumulated proofs = finish accumulated proofs
        | loop roots accumulated proofs =
          let
            val heads = atoms roots
            val occurrences = ref ([] : (request *
              SmtLib_GraphNumericStock.selection) list)
            fun add (head,wanted) =
              let val selection = selected head
                  val laws = #laws
                    (SmtLib_GraphNumericStock.selection_data selection)
                  fun retain [] _ = ()
                    | retain (original :: rest) ordinal =
                        (spend1 ();occurrences :=
                           ({head = head,ordinal = ordinal,
                             original = original},
                            selection) :: !occurrences;
                         retain rest (ordinal+1))
                  val _ = retain laws 0
              in HOLset.addList (wanted,laws) end
            val wanted = HOLset.foldl add (empty_thms ()) heads
            (* Legacy normalizes ALL wanted originals first. Difference is
               taken against the NORMALIZED set only after that whole fold. *)
            val todo = HOLset.listItems wanted
            fun normalize [] next records blocked =
                  if null blocked then
                    let val added = HOLset.difference (next,accumulated)
                        val roots = roots_of_added added records
                    in loop roots (HOLset.union (accumulated,added))
                         records end
                  else
                    let
                      val originals = List.rev blocked
                      val ordered = List.rev (!occurrences)
                      fun origin th = case List.find
                          (fn (({original,...} : request),_) =>
                            (spend1 ();Portable.pointer_eq (th,original)))
                          ordered of
                          SOME pair => pair
                        | NONE => raise ERR "request"
                            "exact selected stock origin missing"
                      val origins = List.map origin originals
                      val requests = List.map #1 origins
                      val selections = List.map
                        (fn (({ordinal,...} : request),selection) =>
                          {ordinal = ordinal,selection = selection}) origins
                      fun continuation completed =
                        let
                          fun find original = case List.find
                              (fn Normalized {original = th,...} =>
                                Portable.pointer_eq (original,th)) completed of
                              SOME value => value
                            | NONE => raise ERR "resume"
                                "missing exact requested normalization"
                          fun insert [] next records =
                                normalize [] next records []
                            | insert (original :: rest) next records =
                                let val Normalized {kept,...} = find original
                                    val _ = spend1 ()
                                in case kept of NONE =>
                                      insert rest next records
                                  | SOME (th,proof) => insert rest
                                      (HOLset.add (next,th))
                                      ((th,proof) :: records) end
                        in insert originals next records end
                    in Need (Pending {owner = owner,originals = originals,
                      requests = requests,selections = selections,
                      own = own heads,resumed = ref false,
                      continuation = continuation}) end
              | normalize (th :: rest) next records blocked =
                  (spend1 ();case unchanged th of
                     Blocked => normalize rest next records (th :: blocked)
                   | Dropped => normalize rest next records blocked
                   | Kept proof => normalize rest (HOLset.add (next,th))
                       ((th,proof) :: records) blocked)
          in normalize todo (empty_thms ()) proofs [] end
    in loop end

  (* The completion of a pending request; it consumes the request. *)
  fun resume_pending work (Pending {resumed,continuation,...}) completed =
    W.with_step work (fn () =>
      (if !resumed then raise ERR "resume" "pending consumed"
       else resumed := true;
       continuation completed))

  (* The normalization of one selected law. [mk] receives the Work charge
     and returns the operations that differ: the int and policy
     transport/proof calls, the target's size measure, the footprint
     bound and its message. *)
  type norm_ops =
    {target : unit -> G.node,
     describe_law : unit -> {original : Thm.thm,canonical : Thm.thm,
       law : P.closed_fact},
     prelude : G.node -> unit,
     bounded : IntInf.int -> IntInf.int,open_abs : Term.term -> Term.term,
     amount_limit : unit -> IntInf.int,footprint_message : string,
     record_conversion : (Type.hol_type -> unit) -> unit,
     endpoints_theorem : unit -> Thm.thm,
     record : {node : G.node,theorem : Thm.thm,
       check_type : Type.hol_type -> unit} -> P.closed_fact}
  fun normalize_with {name,graph,work,kit = spend : kit,check_type}
      (mk : kit -> norm_ops) =
    let
      val ops = mk spend
      val (target,data) = W.with_step work (fn () =>
        let
          val target = #target ops ()
          val data = #describe_law ops ()
          val _ = #prelude ops target
          fun tywalk [] count = count
            | tywalk (ty :: rest) count =
                (spend 1;
                 if Type.is_vartype ty then
                   (spend (IntInf.fromInt
                      (String.size (Type.dest_vartype ty)));
                    tywalk rest (#bounded ops (count+1)))
                 else let val {Thy,Tyop,Args} = Type.dest_thy_type ty
                          val _ = spend (IntInf.fromInt
                            (String.size Thy+String.size Tyop))
                          val _ = List.app (fn _ => spend 1) Args
                      in tywalk (Args @ rest) (#bounded ops (count+1)) end)
          fun walk [] raw inclusive annotations = (raw,inclusive,annotations)
            | walk (current :: rest) raw inclusive annotations =
                (spend 1;
                 let val ty = Term.type_of current
                     val weight = tywalk [ty] (0 : IntInf.int)
                     val next = #bounded ops (annotations+weight)
                 in if Term.is_comb current then
                      let val (f,x) = Term.dest_comb current
                      in walk (f :: x :: rest) (raw+1) (inclusive+1) next end
                    else if Term.is_abs current then
                      let val (domain,_) = Type.dom_rng ty
                          val binder_weight = tywalk [domain] 0
                          val body = #open_abs ops current
                      in walk (body :: rest) (raw+1) (inclusive+2)
                           (#bounded ops (next+binder_weight)) end
                    else walk rest (raw+1) (inclusive+1) next end)
          val (raw,inclusive,ann) = walk [G.representative graph target]
            (0 : IntInf.int) 0 0
          (* New EQ_MP, identity P REFL/EQ_MP and outcome comparison syntax.
             Source/target equality recording is separately debited by D. *)
          val amount = 5*(raw+inclusive+ann)+15
          val _ = if amount <= #amount_limit ops () then spend amount
            else raise ERR name (#footprint_message ops)
        in (target,data) end)
      val _ = #record_conversion ops check_type
    in W.with_step work (fn () =>
        let
          val theorem = Thm.EQ_MP (#endpoints_theorem ops ()) (#canonical data)
          val proof = #record ops
            {node = target,theorem = theorem,check_type = check_type}
          val term = Thm.concl theorem
          (* Exact legacy successful-conversion/dest_eq outcome. Non-equality
             keeps ORIGINAL, even if a remaining forall body was converted.
             Other exceptions are never swallowed as semantic fallback. *)
          val kept = if boolSyntax.is_eq term then
              let val (a,b) = boolSyntax.dest_eq term
              in if Term.aconv a b then NONE else SOME (theorem,proof) end
            else SOME (#original data,#law data)
        in Normalized {original = #original data,kept = kept} end)
    end
    handle primary => (W.close work;raise primary)

  datatype owner = Owner of
    {work : W.portfolio,graph : G.graph,scope : G.scope,
     portfolio : F.validation,check_type : Type.hol_type -> unit,
     used : bool ref,
     selections : (Term.term * SmtLib_GraphNumericStock.selection) list ref}
  type pending = (owner,Term.term list) pend
  type normalized = norm
  datatype result = Complete of GP.validation
    | NeedsNormalization of pending
  fun lift (Done value) = Complete value
    | lift (Need pending) = NeedsNormalization pending

  fun kit (Owner {work,...}) : kit = fn n => W.spend work (IntInf.toInt n)
  fun begin work {portfolio,check_type} =
    let val sources = W.original_sources work
    in Owner {work = work,graph = S.owning_graph sources,
      scope = S.owning_scope sources,portfolio = portfolio,
      check_type = check_type,used = ref false,selections = ref []} end
    handle primary => (W.close work;raise primary)

  fun pending_originals (Pending {originals,...}) = originals
  fun begin_preprocessed work {preprocessed,check_type} =
    (case GP.portfolio_validation preprocessed of
       SOME portfolio => begin work
         {portfolio = portfolio,check_type = check_type}
     | NONE => raise ERR "begin_preprocessed"
         "legacy GP has no original dependency portfolio")
    handle primary => (W.close work;raise primary)
  fun pending_heads (Pending {own,...}) = own
  fun pending_requests (Pending {requests,...}) = requests
  fun pending_selections (Pending {selections,...}) = selections

  fun collect (owner as Owner
      {work,graph,scope,portfolio,check_type,used,selections,...}) =
    lift (W.with_step work (fn () =>
    let
      val _ = if !used then raise ERR "collect" "collector already consumed"
        else used := true
      val k = kit owner
      val spend = k
      val terms = terms_of k
      val empty_terms = empty_terms k
      val empty_thms = empty_thms k

      (* Count-body markers replace bound variables only. Constants, types,
         applications and beta recognition cannot depend on marker names.
         Public count_body's internal kernel/destructor envelope is a stated
         remaining private-cost prerequisite, not priced by one spend. *)
      fun atoms roots =
        let
          (* Exact physical sharing only. No table is allocated for a leaf-only
             query. The first compound uses a fraction of remaining SAME Work;
             its actual slots are charged before allocation. No cache crosses
             a policy or fixed-point pass, and every bucket hit checks pointer
             identity. A routing hint can never certify a missing stock
             head. *)
          val _ = spend 1
          val seen = ref
            (NONE : (Term.term list Array.array) option)
          fun table () = case !seen of SOME cells => cells
            | NONE =>
                let val remaining = W.work_limit work - #charged (W.audit work)
                    val slots = Int.max (1,Int.min (4093,remaining div 16))
                    val _ = spend (IntInf.fromInt slots)
                    val cells = Array.array (slots,[] : Term.term list)
                    val _ = seen := SOME cells
                in cells end
          fun first current =
            let val cells = table ()
                val _ = spend 1
                val bucket = I.pointer_bucket 4 (Array.length cells) current
                fun member [] = false
                  | member (held :: rest) =
                      (spend 1;Portable.pointer_eq (held,current) orelse
                       member rest)
            in if member (Array.sub (cells,bucket)) then false else
              (spend 1;Array.update (cells,bucket,
                 current :: Array.sub (cells,bucket));true) end
          fun walk [] found = found
            | walk (current :: rest) found =
              (spend 1;
               if Term.is_comb current then
                 if not (first current) then walk rest found else
                   let val (f,x) = Term.dest_comb current
                   in walk (f :: x :: rest) found end
               else if Term.is_abs current then
                 if not (first current) then walk rest found else
                   walk (I.count_body current :: rest) found
               else if Term.is_const current then
                 walk rest (HOLset.add (found,current))
               else walk rest found)
        in walk roots (empty_terms ()) end

      (* The selector does no conversion. Full type metadata is visited
         before its declaration/type dispatch. Semantic input/output limits
         are not used as a universal unfolded source cutoff. *)
      fun type_walk ty =
        let fun walk [] = ()
              | walk (current :: rest) =
                  (spend 1;
                   if Type.is_vartype current then walk rest else
                     let val (_,args) = Type.dest_type current
                         val _ = List.app (fn _ => spend 1) args
                     in walk (args @ rest) end)
        in walk [ty] end
      val selected = select_with k {selections = selections,
        type_walk = type_walk,select = SmtLib_GraphNumericStock.select}

      (* A fixed nonnumeric stock recipe, not a supplied normalizer. Every
         NUM transfer rewrite has a num/int/real-typed match position. This
         exact stock Boolean law has only bool/function-of-bool annotations,
         no eligible carrier and no beta redex, so its NUM_TO_INT result is
         unchanged. Both the successful non-equation fallback and an equality
         result retain the original law; no remaining-forall generalization
         is made. Other laws remain explicit normalization requests. *)
      fun bool_type ty =
        (type_walk ty;
         if Type.compare (ty,Type.bool) = EQUAL then true
         else if Type.is_vartype ty then false
         else case Type.dest_type ty of
           ("fun",[a,b]) => bool_type a andalso bool_type b
         | _ => false)
      fun unchanged_marker th =
        if not (Portable.pointer_eq (th,markerTheory.Abbrev_def)) then NONE
        else
          let
            val raw = ref 0 val inclusive = ref 0
            val types = ref ([] : Type.hol_type list)
            fun inspect current =
              (spend 1;raw := !raw+1;inclusive := !inclusive+1;
               let val ty = Term.type_of current
                   val _ = if bool_type ty then () else
                     raise ERR "marker" "fixed Boolean law annotation changed"
                   val _ = types := ty :: !types
               in if Term.is_comb current then
                    let val (f,x) = Term.dest_comb current
                        val _ = if Term.is_abs f then
                          raise ERR "marker" "fixed Boolean law acquired beta"
                          else ()
                    in inspect f;inspect x end
                  else if Term.is_abs current then
                    (inclusive := !inclusive+1;
                     inspect (I.count_body current))
                  else () end)
            val _ = inspect (Thm.concl th)
            val cap = #template_limit (W.semantic_limits work)
            val _ = if !raw <= cap andalso !inclusive <= cap andalso
                2 * IntInf.fromInt (!raw) + 3 <= IntInf.fromInt cap andalso
                2 * IntInf.fromInt (!inclusive) + 3 <= IntInf.fromInt cap
              then () else raise ERR "marker" "closed bridge exceeds template"
            val _ = if null (Thm.hyp th) then () else
              raise ERR "marker" "stock auxiliary has hypotheses"
            (* Quote equality raw/binder incidences before import/opening.
               This does not account private G/P maps or kernel traversals. *)
            val _ = spend (IntInf.fromInt (2 * !inclusive + 3))
            val _ = List.app check_type (!types)
            val imported = G.import graph scope cap (Thm.concl th)
            val opened = G.record_opened_view graph scope cap (#node imported)
          in SOME (P.record_closed_from_import graph scope
              {node = #node opened,theorem = th,template_limit = cap,
               check_type = check_type}) end

      (* Reflexive fixed-law results are dropped; the others are kept. *)
      fun unchanged th = case unchanged_marker th of NONE => Blocked
        | SOME proof =>
            let val term = Thm.concl th
                val reflexive = if boolSyntax.is_eq term then
                  let val (a,b) = boolSyntax.dest_eq term
                  in Term.aconv a b end else false
            in if reflexive then Dropped else Kept proof end
      fun roots_of_added added _ =
        HOLset.listItems (HOLset.foldl
          (fn (th,ts) => HOLset.addList (ts,terms th)) (empty_terms ()) added)
      val loop = fixed_point k owner
        {atoms = atoms,selected = selected,unchanged = unchanged,
         roots_of_added = roots_of_added,own = HOLset.listItems,
         finish = finish_with k (fn checked => GP.from_portfolio
           (F.prepend_recorded portfolio checked))}
      val (assumptions,goal) = F.processed_goal portfolio
    in loop (goal :: assumptions) (empty_thms ()) [] end))

  fun resume (pending as Pending {owner = Owner {work,...},...}) completed =
    lift (resume_pending work pending completed)

  (* The conversion is genuine SAME Work semantic evidence, not an exact
     NUM/SIMP policy certificate or a credit for its previous construction.
     The future numeric producer must build it from the required whole pass. *)
  fun normalize_result (Pending
      {owner = owner as Owner {work,graph,scope,check_type,...},...})
      {law,conversion,ordinal} =
    normalize_with
      {name = "normalize_result",graph = graph,work = work,
       kit = kit owner,check_type = check_type}
      (fn spend =>
        let
          val limits = W.semantic_limits work
          fun prelude target =
            List.app (fn (cap,label) => List.app (fn metric =>
              (spend 1;case G.unfolded_nodes graph metric cap target of
                  SOME n => if n <= cap then () else
                    raise ERR "normalize_result" label
                | NONE => raise ERR "normalize_result"
                    "target needs genuine syntax admission"))
              [G.RawNodes,G.BinderInclusiveNodes])
              [(#output_limit limits,
                "normalized output exceeds original cap"),
               (#template_limit limits,
                "normalized law exceeds recording cap")]
        in
          {target = fn () => #target (D.endpoints conversion),
           describe_law = fn () =>
             let val d = X.describe_for law
             in {original = #original d,canonical = #canonical_theorem d,
                 law = #law d} end,
           prelude = prelude,bounded = fn count => count,
           open_abs = I.count_body,
           amount_limit = fn () => IntInf.fromInt (W.work_limit work),
           footprint_message =
             "normalized proof footprint exceeds original Work",
           record_conversion = fn check_type => ignore
             (D.closed_fact conversion
              {ordinal = ordinal,check_type = check_type}),
           endpoints_theorem = fn () => #theorem (D.endpoints conversion),
           record = fn {node,theorem,check_type} =>
             P.record_closed graph scope
             {node = node,theorem = theorem,
              template_limit = #template_limit limits,
              check_type = check_type}}
        end)
  structure PolicyNeeded=
  struct
    structure NC=SmtReplayNativeContract
  datatype owner = Owner of
    {work : W.portfolio,native:NC.contract,
     profiles:G.policy_opaque_profile list,graph : G.graph,
     scope : G.scope,
     portfolio : F.validation,check_type : Type.hol_type -> unit,
     used : bool ref,
     selections : (Term.term * SmtLib_GraphNumericStock.selection) list ref}
  type pending = (owner,unit) pend
  type normalized = norm
  datatype result = PolicyComplete of GP.validation
    | PolicyNeedsNormalization of pending
  fun lift (Done value) = PolicyComplete value
    | lift (Need pending) = PolicyNeedsNormalization pending

  fun kit (Owner {work,...}) : kit = fn n => W.spend_policy work n
  fun begin work {portfolio,check_type,native_contract,profiles} =
    let val sources=W.original_sources work
    in Owner{work=work,native=native_contract,profiles=profiles,
      graph=S.owning_graph sources,scope=S.owning_scope sources,
      portfolio=portfolio,check_type=check_type,
      used=ref false,selections=ref[]}end
    handle primary=>(W.close work;raise primary)

  fun pending_originals (Pending {originals,...}) = originals
  fun begin_preprocessed work
      {preprocessed,check_type,native_contract,profiles}=
    (case GP.portfolio_validation preprocessed of
       SOME portfolio=>begin work {portfolio=portfolio,check_type=check_type,
         native_contract=native_contract,profiles=profiles}
     | NONE=>raise ERR "begin_preprocessed_with_policy"
         "legacy GP has no original dependency portfolio")
    handle primary=>(W.close work;raise primary)
  fun pending_requests (Pending {requests,...}) = requests
  fun pending_selections (Pending {selections,...}) = selections

  fun collect (owner as Owner
      {work,native,profiles,graph,scope,portfolio,used,selections,...}) =
    lift (W.with_step work (fn () =>
    let
      val _ = if !used then raise ERR "collect" "collector already consumed"
        else used := true
      val k = kit owner
      val spend = k
      val empty_terms = empty_terms k
      val empty_thms = empty_thms k
      val compare_thms = compare_thms k

      (* Only genuine graph/closure ports are traversed. An opaque leaf
         needs the retained profile from the same actual node; its heads
         were captured by the original profile walk, not re-opened. *)
      fun atoms roots =
        let val seen=ref(Redblackmap.mkDict
              (Lib.pair_compare (Int.compare,Int.compare)))
            fun opaque frame node found =
              let fun find []=raise ERR "atoms_with_policy"
                        "opaque Source lacks authentic retained heads"
                    | find(profile::rest)=
                      (spend 1;case G.opaque_profile_for_node_with_policy
                          graph frame node profile of NONE=>find rest
                        | SOME _=>profile)
                  val data=G.opaque_profile_heads_with_policy
                    graph frame (find profiles)
              in List.foldl(fn(head,acc)=>(spend 1;HOLset.add(acc,head)))
                found (#heads data)end
            fun walk [] found=found
              | walk((frame,node)::rest)found=
                let val _=spend 1
                    val key=(G.scope_id frame,G.node_id node)
                in case Redblackmap.peek(!seen,key)of SOME _=>walk rest found
                  | NONE=>
                    let val _=seen:=Redblackmap.insert(!seen,key,())
                    in case G.view graph node of
                        G.Application(left,right)=>
                          walk((frame,left)::(frame,right)::rest)found
                      | G.AdmittedBinder _=>
                          let val data=G.binder_closure_data graph frame
                                (G.binder_closure graph frame node)
                          in walk((#body_frame data,#body data)::rest)found end
                      | G.OpaqueRetained=>walk rest(opaque frame node found)
                      | G.Constant _=>walk rest(HOLset.add(found,
                          G.representative graph node))
                      | _=>walk rest found
                    end
                end
        in walk roots(empty_terms())end

      (* This declaration-only walk has no callbacks or repeated-occurrence
         admission meaning. Visit each actual immutable Type object once in
         this owned fixed point; physical hits still pay real lookup work. *)
      val inspected_types=ref([]:Type.hol_type list)
      fun inspected current []=(spend 1;false)
        | inspected current(held::rest)=
            (spend 1;Portable.pointer_eq(current,held)orelse
             inspected current rest)
      fun type_walk ty =
        let fun walk []=spend 1
              | walk(current::rest)=
                  (spend 1;
                   if inspected current(!inspected_types)then walk rest else
                     (spend 1;inspected_types:=current:: !inspected_types;
                      if Type.is_vartype current then walk rest else
                        let val(_,args)=Type.dest_type current
                            val _=List.app(fn _=>spend 1)args
                        in walk(args@rest)end))
        in walk[ty]end
      val selected = select_with k {selections = selections,
        type_walk = type_walk,
        select = fn head => SmtLib_GraphNumericStock.select_with_policy
          work native head}

      (* Every selected law is normalized by the genuine numeric pass.
         In particular the fixed Boolean marker is an actual request, not
         a caller-supplied no-op certificate or a skipped auxiliary. *)
      fun roots_of_added added records =
        let val next_terms = HOLset.foldl
              (fn (th,ts) => HOLset.add(ts,th)) (empty_thms ()) added
        in List.map(fn th=>
             let val proof=case List.find(fn(original,_)=>
                   compare_thms(th,original)=EQUAL)records of
                   SOME(_,proof)=>proof | NONE=>
                     raise ERR "loop" "normalized fact lost"
             in (scope,P.closed_node proof)end)
               (HOLset.listItems next_terms) end
      val loop = fixed_point k owner
        {atoms = atoms,selected = selected,unchanged = fn _ => Blocked,
         roots_of_added = roots_of_added,own = fn _ => (),
         finish = finish_with k (fn checked => GP.from_portfolio
           (F.prepend_recorded_with_policy work portfolio checked))}
      val {assumptions,goal}=F.processed_nodes_with_policy_for work portfolio
    in loop(List.map(fn node=>(scope,node))(goal::assumptions))
      (empty_thms())[] end))

  fun resume (pending as Pending {owner = Owner {work,...},...}) completed =
    lift (resume_pending work pending completed)

  (* A selected receipt and its actual owned conversion are mandatory. The
     outcome programme remains the legacy one: reflexive equation drops;
     nonreflexive equation keeps the normalized theorem; non-equation keeps
     ORIGINAL. No other exception is converted to semantic fallback. *)
  fun normalize_result (Pending
      {owner=owner as Owner{work,native,profiles,graph,scope,
         check_type,...},...}) {law,conversion,ordinal}=
    normalize_with
      {name="normalize_result_with_policy",graph=graph,work=work,
       kit=kit owner,check_type=check_type}
      (fn _=>
        let
          val native_data=NC.for_work native
          val native_limits= #semantic_limits native_data
          val metadata=W.semantic_policy work
          fun prelude target=
            let val measured=G.profiled_metric_data graph scope
                  (G.prepare_scoped_profiled_metric graph scope
                    {node=target,profiles=profiles})
            in List.app(fn cap=>
                if #raw measured<=IntInf.fromInt cap andalso
                   #inc measured<=IntInf.fromInt cap then ()else
                raise ERR "normalize_result_with_policy"
                  ("normalized auxiliary exceeds actual native "^
                   "output/template"))
                [#output_limit native_limits,#template_limit native_limits]
            end
          (* The real selected auxiliary is fully realized here. Preserve
             the old repeated annotation walk and its local quote; this is
             not a bound imposed on the unrelated original Source DAG. *)
          val ceiling=IntInf.fromInt(#type_work_limit native_data)
          fun bounded count=if count<=ceiling then count else
            raise ERR "normalize_result_with_policy"
              "normalized auxiliary Type programme exceeds native contract"
        in
          {target=fn()=> #target(D.endpoints_with_policy conversion),
           describe_law=fn()=>
             let val d=X.describe_with_policy_for law
             in {original= #original d,canonical= #canonical_theorem d,
                 law= #law d}end,
           prelude=prelude,bounded=bounded,
           open_abs=fn current=> #2(Term.dest_abs current),
           amount_limit=fn()=>ceiling,
           footprint_message=
             "normalized proof footprint exceeds actual native Work",
           record_conversion=fn check_type=>ignore
             (D.closed_fact_with_policy_for conversion
               {ordinal=ordinal,check_type=check_type}),
           endpoints_theorem=fn()=> #theorem(D.endpoints_with_policy
             conversion),
           record=fn{node,theorem,check_type}=>
             P.record_closed_with_policy_profiles graph scope
             {node=node,theorem=theorem,
              template_limit= #template_limit metadata,
              check_type=check_type,profiles=profiles}}
        end)
  end
  type policy_owner=PolicyNeeded.owner
  type policy_pending=PolicyNeeded.pending
  type policy_normalized=PolicyNeeded.normalized
  type policy_request=request
  datatype policy_result=datatype PolicyNeeded.result
  val begin_with_policy=PolicyNeeded.begin
  val begin_preprocessed_with_policy=PolicyNeeded.begin_preprocessed
  val collect_with_policy=PolicyNeeded.collect
  val normalize_result_with_policy=PolicyNeeded.normalize_result
  val resume_with_policy=PolicyNeeded.resume
  val pending_originals_with_policy=PolicyNeeded.pending_originals
  val pending_requests_with_policy=PolicyNeeded.pending_requests
  val pending_selections_with_policy=PolicyNeeded.pending_selections
end
