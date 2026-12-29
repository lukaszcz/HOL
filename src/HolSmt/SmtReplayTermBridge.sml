(* Checked local bridges shared by canonical discovery and assembly. *)
structure SmtReplayTermBridge =
struct

  (* Keep the semantic Type order: memoized pairs, never native Type.compare or
     allocation-order IDs. Metadata is routing, not equality evidence. *)
  fun new_type_order () =
    let
      val count = 4093
      val saved = ref (NONE :
        (Type.hol_type * Type.hol_type * order) list Array.array option)
      fun table () = case !saved of SOME pairs => pairs | NONE =>
        let val pairs = Array.array (count, [])
        in saved := SOME pairs; pairs end
      fun bucket ty = if Type.is_vartype ty then 0 else
        KernelSig.epoch_of (#Tyop (Type.dest_thy_typeid ty)) mod count
      fun arguments _ [] [] = EQUAL
        | arguments _ [] _ = LESS
        | arguments _ _ [] = GREATER
        | arguments compare (l::ls) (r::rs) =
            (case compare (l,r) of EQUAL => arguments compare ls rs
             | result => result)
      fun nodewise compare (left,right) =
        if Type.is_vartype left then
          if Type.is_vartype right then String.compare
            (Type.dest_vartype left,Type.dest_vartype right)
          else LESS
        else if Type.is_vartype right then GREATER
        else case KernelSig.id_compare
            (#Tyop (Type.dest_thy_typeid left),
             #Tyop (Type.dest_thy_typeid right)) of
            EQUAL => arguments compare (#2 (Type.dest_type left))
              (#2 (Type.dest_type right))
          | result => result
      (* The memo's buckets are keyed by outer Tyop, so the many pairs of
         word types one goal holds share a bucket and each lookup scans
         them all. Small Types compare directly instead; the memo keeps
         large shared Types from being unfolded. *)
      fun small ty =
        let
          fun walk (_,~1) = ~1
            | walk (ty,fuel) =
                if fuel = 0 then ~1
                else if Type.is_vartype ty then fuel-1
                else List.foldl walk (fuel-1) (#2 (Type.dest_type ty))
        in walk (ty,64) >= 0 end
      fun direct (left,right) =
        if Portable.pointer_eq (left,right) then EQUAL
        else nodewise direct (left,right)
      fun compare (left,right) =
        if Portable.pointer_eq (left,right) then EQUAL
        else if small left andalso small right then direct (left,right)
        else
          let val index = (bucket left + bucket right) mod count
              val pairs = table () in
            case List.find (fn (l,r,_) =>
                Portable.pointer_eq (left,l) andalso
                Portable.pointer_eq (right,r)) (Array.sub (pairs,index)) of
              SOME (_,_,result) => result
            | NONE =>
                let
                  val result = nodewise compare (left,right)
                  val _ = Array.update (pairs,index,
                    (left,right,result) :: Array.sub (pairs,index))
                in result end
          end
    in compare end

  (* REFL only classifies the prefix up to the first Type variable. Count
     that same prefix, including the multiplicity of shared occurrences. *)
  fun admit_type ty =
    let
      val maximum = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val operation = "canon-type-work"
      val check = SmtResource.check_effective_limit operation maximum
      fun native debit =
        let
          val visited = ref 0
          fun walk ty =
            (visited := !visited + 1; debit (!visited);
             Type.is_vartype ty orelse
             List.exists walk (#Args (Type.dest_thy_typeid ty)))
        in ignore (walk ty) end
      exception Large
      exception SummaryLimit
      fun summarize () =
        let
          val memo = ref ([] : (Type.hol_type * (bool * int)) list)
          val probes = ref 64
          fun find _ [] = NONE
            | find ty ((saved, result) :: rest) =
                (if !probes = 0 then raise SummaryLimit else ();
                 probes := !probes - 1;
                 if Portable.pointer_eq (ty, saved) then SOME result
                 else find ty rest)
          fun plus count work = if work <= maximum - count then count + work
            else SmtResource.node_limit operation maximum
          fun visit before_count ty =
            let val current = plus before_count 1 in
              probes := !probes + 4;
              case find ty (!memo) of
                SOME (poly, work) => (poly, plus before_count work)
              | NONE =>
                  let
                    fun children count [] = (false, count)
                      | children count (child :: rest) =
                          let val (poly, next) = visit count child in
                            if poly then (true, next) else children next rest
                          end
                    val (poly, after_count) = if Type.is_vartype ty
                      then (true, current)
                      else children current (#Args (Type.dest_thy_typeid ty))
                    val _ = memo := (ty, (poly, after_count - before_count))
                                    :: !memo
                  in (poly, after_count) end
            end
        in ignore (visit 0 ty) end
    in
      if SOME maximum = Int.maxInt then ()
      else
        (native (fn count =>
           (check count; if count > 64 then raise Large else ()))
         handle Large => (summarize () handle SummaryLimit => native check))
    end

  fun checked_refl term = (admit_type (Term.type_of term); Thm.REFL term)

  (* Count-only opening uses an atomic marker, not dest_abs's possible
     name-clash/free_vars path. Its only annotation traversal is REFL/Beta's
     short-circuit classification of the range Type on standard. The
     experimental opener only returns the body, without Type work. Keep
     this separate from native opening, comparison and abstraction. *)
  fun admit_count_type ty = if Thm.kernelid = "expknl" then ()
    else admit_type (#2 (Type.dom_rng ty))

  fun count_body term =
    (admit_count_type (Term.type_of term);
     SmtReplayImport.count_body term)

  fun admit_count_up_to operation maximum term =
    let val limit = SmtResource.scaled maximum in
      case SmtReplayImport.bounded_raw_size_with_type_check
          admit_count_type limit term of
        SOME _ => ()
      | NONE => SmtResource.node_limit operation limit
    end

  (* Native binder work can inspect every annotation. Visit raw Type
     incidences directly, admitting each BEFORE inspecting it. In particular
     neither an unbounded cache probe nor a postorder sum can run ahead of
     the gate. No routing/cache overhead becomes a new refusal. *)
  fun admit_native_up_to operation maximum term =
    let
      val ceiling = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val type_sizes = ref ([] : (Type.hol_type * int) list)
      val check = SmtResource.check_effective_limit operation ceiling
      exception SummaryLimit
      fun size visits calls probes ty =
        let
          val _ = calls := !calls + 1
          fun find [] = NONE
            | find ((saved,count)::rest) =
                (probes := !probes + 1;
                 if !probes > 64 + 4 * !calls then raise SummaryLimit
                 else if Portable.pointer_eq (ty,saved) then SOME count
                 else find rest)
        in case find (!type_sizes) of
          SOME count => count
        | NONE =>
            let
              val _ = check (!visits + 1)
              val _ = visits := !visits + 1
              (* Every child is checked before adding another incidence.
                 Exact-pointer reuse only summarizes native work; it never
                 authorizes equality or changes the unfolded Type gate. *)
              val children = if Type.is_vartype ty then []
                else #Args (Type.dest_thy_typeid ty)
              fun add (child,total) =
                let val count = size visits calls probes child
                in
                  if count <= ceiling - total then total + count
                  else if SOME ceiling = Int.maxInt then ceiling
                  else SmtResource.node_limit operation ceiling
                end
              val count = List.foldl add 1 children
              val _ = type_sizes := (ty,count) :: !type_sizes
            in count end
        end
      (* Keep small annotations on the allocation-free native walk. Large
         shared annotations need a prospective summary: walking up to two
         million incidences merely to decline optional binder interning
         was measurable hidden work on an otherwise unchanged binder. *)
      fun full ty =
        let
          exception Large
          val remaining = ref 64
          fun native () =
            let
              val visited = ref 0
              fun walk ty =
                (check (!visited + 1); visited := !visited + 1;
                 if Type.is_vartype ty then () else
                   List.app walk (#Args (Type.dest_thy_typeid ty)))
            in walk ty end
          fun small ty =
            if !remaining = 0 then raise Large
            else (remaining := !remaining - 1;
              if Type.is_vartype ty then () else
                List.app small (#Args (Type.dest_thy_typeid ty)))
        in small ty handle Large =>
          (check (size (ref 0) (ref 0) (ref 0) ty)
           (* Optional pointer probes have a linear envelope. Independent
              unshared Types fall back to the original native visitor,
              never quadratic cache scans or a new refusal. *)
           handle SummaryLimit => native ()) end
      val _ = full (Term.type_of term)
      val _ = admit_count_up_to operation maximum term
      fun atoms tm =
        if Term.is_comb tm then
          (atoms (Term.rator tm);atoms (Term.rand tm))
        else if Term.is_abs tm then
          let
            val (domain,_) = Type.dom_rng (Term.type_of tm)
            (* count_body substitutes only an atomic marker of this exact
               domain Type. Unlike standard dest_abs it cannot take the
               name-clash/free_vars branch before the body's annotations
               have been admitted. Count the binder annotation explicitly;
               the marker need not occur in a vacuous abstraction. *)
            val _ = full domain
          in atoms (count_body tm) end
        else full (Term.type_of tm)
    in atoms term end

  (* Atomic occurrence transport uses the owned, checked leaf programmes.
     A bounded routing probe may choose a slower programme but never refuse
     a proof. A matching metadata key alone never produces a theorem. *)
  fun leaf_equality types left right =
    let
      val lty = Term.type_of left and rty = Term.type_of right
      val _ = admit_type lty
      val _ = admit_type rty
      val _ = if SmtReplayLeafProof.same_atom left right andalso
          types (lty,rty) = EQUAL then () else
        raise Feedback.mk_HOL_ERR "Thm" "ALPHA"
          "Terms not alpha-convertible"
      exception RoutingLimit
      val remaining = ref (IntInf.fromInt
        SmtResource.max_bv_replay_term_nodes)
      fun debit amount =
        if amount <= !remaining then remaining := !remaining - amount
        else raise RoutingLimit
      val large =
        (if Thm.kernelid = "expknl" then
           SmtReplayLeafProof.large_type debit lty
         else SmtReplayLeafProof.large_type_pair debit lty rty)
        handle RoutingLimit => true
    in
      if not large then Thm.ALPHA left right
      else if Thm.kernelid = "expknl" andalso Term.is_var left andalso
          Portable.pointer_eq (lty,rty) then
        SmtReplayLeafProof.shared_variable left right
      else SmtReplayLeafProof.redex_equality left right
    end

  fun admit_native operation = admit_native_up_to operation
    SmtResource.max_bv_replay_term_nodes

  (* Reserve the abstraction constructor BEFORE executing ABS. *)
  fun admit_body_result term = admit_native_up_to "canon-binder-result"
    (SmtResource.max_bv_replay_term_nodes - 1) term

  fun free_variable_order types (left,right) =
    case String.compare (#1 (Term.dest_var left), #1 (Term.dest_var right)) of
      EQUAL => types (Term.type_of left, Term.type_of right)
    | result => result

  (* Share the same term and type comparison caches with callers that
     admit native binder comparisons differently. *)
  fun new_term_order_using variable_order binder_order () =
    let
      val types = new_type_order ()
      val count = 4093
      val memo = Array.array
        (count,[] : (Term.term * Term.term * order) list)
      fun rank term = if Term.is_var term then 0
        else if Term.is_const term then 1
        else if Term.is_comb term then 2 else 3
      fun compare (left,right) =
        if Portable.pointer_eq (left,right) then EQUAL
        else
          let
            val bucket = (SmtResource.pointer_bucket count left +
              SmtResource.pointer_bucket count right) mod count
          in case List.find (fn (a,b,_) =>
              Portable.pointer_eq (a,left) andalso
              Portable.pointer_eq (b,right)) (Array.sub (memo,bucket)) of
            SOME (_,_,result) => result
          | NONE =>
              let
                val result = case Int.compare (rank left,rank right) of
                    EQUAL =>
                      if Term.is_comb left then
                        (case compare (Term.rator left,Term.rator right) of
                           EQUAL => compare (Term.rand left,Term.rand right)
                         | result => result)
                      else if Term.is_var left then
                        variable_order types (left,right)
                      else if Term.is_const left then
                        (case KernelSig.id_compare
                            (#Name (Term.dest_thy_constid left),
                             #Name (Term.dest_thy_constid right)) of
                           EQUAL => types
                             (Term.type_of left,Term.type_of right)
                         | result => result)
                      else binder_order types (left,right)
                  | result => result
                val _ = Array.update (memo,bucket,
                  (left,right,result) :: Array.sub (memo,bucket))
              in result end
          end
    in compare end

  fun new_term_order_with_binder_order binder_order =
    new_term_order_using free_variable_order (Lib.K binder_order)

  fun new_term_order () =
    new_term_order_with_binder_order (fn (left,right) =>
      (admit_native "canon-binder-comparison" left;
       admit_native "canon-binder-comparison" right;
       Term.compare (left,right))) ()

  (* An opened binder's variable is ordered by its position, while free
     variables still use their names. A comparison cache belongs to one
     scope because the same variable syntax can be free in another scope. *)
  fun new_term_order_under [] = new_term_order ()
    | new_term_order_under bound =
      let
        fun position term =
          let
            fun find _ [] = NONE
              | find index (variable :: rest) =
                  if Term.aconv variable term then SOME index
                  else find (index + 1) rest
          in find 0 bound end
        fun variables types (left,right) =
          case (position left, position right) of
            (NONE, NONE) => free_variable_order types (left,right)
          | (NONE, SOME _) => LESS
          | (SOME _, NONE) => GREATER
          | (SOME i, SOME j) => Int.compare (i,j)
        fun binders types (left,right) =
          let
            val _ = List.app (admit_native "canon-binder-comparison")
              [left,right]
            val (domain,_) = Type.dom_rng (Term.type_of left)
            val (other,_) = Type.dom_rng (Term.type_of right)
          in
            case types (domain,other) of
              EQUAL =>
                let
                  fun fresh () =
                    let val v = Term.genvar domain in
                      if Term.free_in v left orelse Term.free_in v right
                      then fresh () else v
                    end
                  val v = fresh ()
                  fun open_body tm = Term.beta_conv (Term.mk_comb (tm,v))
                in
                  new_term_order_under (v :: bound)
                    (open_body left, open_body right)
                end
            | result => result
          end
      in new_term_order_using variables binders () end

  (* Each anchor compares just one freshly rebuilt application: its
     children already have the exact requested endpoint pointers. Never
     use ALPHA on a whole rebuilt application DAG. *)
  fun anchor_left term theorem = Thm.TRANS (checked_refl term) theorem
  fun anchor_right term theorem = Thm.TRANS theorem (checked_refl term)

  fun application_bridge original canonical left right =
    let
      val _ = admit_type (Term.type_of original)
      val _ = admit_type (Term.type_of canonical)
      (* One equality-conclusion ALPHA can anchor both outer constructors.
         Its generated equality annotation is small, and each actual child
         must already be the exact theorem endpoint. Thus native comparison
         stops at those children, including opaque binder/large-DAG islands.
         This is a kernel proof, never a pointer-based equality inference. *)
      fun small_type ty =
        let
          val remaining = ref 64
          fun visit ty =
            if !remaining=0 then false else
              (remaining := !remaining-1;
               if Type.is_vartype ty then
                 String.size (Type.dest_vartype ty)<=64
               else let val {Tyop,Args,...} = Type.dest_thy_typeid ty in
                 String.size (KernelSig.name_of Tyop)<=64 andalso
                 String.size (KernelSig.seg_of Tyop)<=64 andalso
                 List.all visit Args end)
        in visit ty end
      fun children term (operator,operand) = Term.is_comb term andalso
        Portable.pointer_eq (Term.rator term,operator) andalso
        Portable.pointer_eq (Term.rand term,operand)
      fun local_endpoints () =
        case (Lib.total boolSyntax.dest_eq (Thm.concl left),
              Lib.total boolSyntax.dest_eq (Thm.concl right)) of
          (SOME (f,g),SOME (x,y)) =>
            children original (f,x) andalso children canonical (g,y)
        | _ => false
    in
      if small_type (Term.type_of original) andalso
          small_type (Term.type_of canonical) andalso local_endpoints () then
        let val theorem = Thm.MK_COMB (left,right)
            val target = boolSyntax.mk_eq (original,canonical)
        in Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target) theorem end
      else anchor_right canonical
        (anchor_left original (Thm.MK_COMB (left,right)))
    end

  (* Transport an independently allocated endpoint without asking ALPHA or
     TRANS to rediscover equality through its unfolded application tree.
     Pointers route the cache only; every miss has a genuine kernel proof. *)
  fun nodewise_equality left right =
    let
      fun slow () =
        let
          val types = new_type_order ()
          val count = 4093
          (* Most endpoint repairs contain only an equality spine. Delay the
             hash table, and its sampled term hashes, until it is useful. *)
          val small = ref ([] : (Term.term * Term.term * Thm.thm) list)
          val large = ref (NONE :
            (Term.term * Term.term * Thm.thm) list Array.array option)
          fun bucket left right = (SmtResource.pointer_bucket count left +
            SmtResource.pointer_bucket count right) mod count
          fun put table (entry as (left,right,_)) =
            let val index = bucket left right
            in Array.update (table,index,entry :: Array.sub (table,index)) end
          fun lookup left right = List.find (fn (a,b,_) =>
              Portable.pointer_eq (a,left) andalso Portable.pointer_eq (b,right))
            (case !large of NONE => !small
             | SOME table => Array.sub (table,bucket left right))
          fun save entry = case !large of SOME table => put table entry
            | NONE => if length (!small) < 8 then small := entry :: !small
              else let val table = Array.array (count,[])
                       val _ = List.app (put table) (!small)
                       val _ = put table entry
                   in small := []; large := SOME table end
          fun visit left right =
            if Portable.pointer_eq (left,right) then checked_refl left
            else
              (case lookup left right of
                  SOME (_,_,theorem) => theorem
                | NONE =>
                    let
                      val theorem =
                        if Term.is_comb left andalso Term.is_comb right then
                          if Portable.pointer_eq (Term.rator left,
                                Term.rator right) andalso
                              Portable.pointer_eq (Term.rand left,Term.rand right)
                          then (admit_type (Term.type_of left);
                            admit_type (Term.type_of right);Thm.ALPHA left right)
                          else application_bridge left right
                            (visit (Term.rator left) (Term.rator right))
                            (visit (Term.rand left) (Term.rand right))
                        else if Term.is_abs left andalso Term.is_abs right then
                          (admit_native "canon-binder-bridge" left;
                           admit_native "canon-binder-bridge" right;
                           Thm.TRANS (Thm.REFL left) (Thm.REFL right))
                        else if (Term.is_var left andalso Term.is_var right)
                            orelse (Term.is_const left andalso
                                    Term.is_const right) then
                          leaf_equality types left right
                        else raise Feedback.mk_HOL_ERR "Thm" "ALPHA"
                          "Terms not alpha-convertible"
                      val _ = save (left,right,theorem)
                    in theorem end)
        in visit left right end
    in
      if Portable.pointer_eq (left,right) then
        checked_refl left
      else if Term.is_comb left andalso Term.is_comb right andalso
          Portable.pointer_eq (Term.rator left,Term.rator right) andalso
          Portable.pointer_eq (Term.rand left,Term.rand right) then
        (admit_type (Term.type_of left);
         admit_type (Term.type_of right);Thm.ALPHA left right)
      else slow ()
    end

  fun align_conclusion target theorem =
    if Portable.pointer_eq (target, Thm.concl theorem) then theorem
    else Thm.EQ_MP (nodewise_equality (Thm.concl theorem) target) theorem

  fun match_mp implication fact =
    Thm.MP implication
      (align_conclusion
        (#1 (boolSyntax.dest_imp (Thm.concl implication))) fact)

  fun match_eq_mp equation fact =
    Thm.EQ_MP equation
      (align_conclusion (boolSyntax.lhs (Thm.concl equation)) fact)

  fun exact_left term theorem =
    let val left = boolSyntax.lhs (Thm.concl theorem) in
      if Portable.pointer_eq (term,left) then theorem
      else Thm.TRANS (nodewise_equality term left) theorem
    end

  (* A tiny schema can carry enormous atomic annotations. Native term
     substitution matches each redex at each source occurrence; on the
     experimental kernel this can unfold an equal Type even on shared
     annotation roots. Admit the complete conservative portfolio first.
     Otherwise coalesce the compact schema/redex variables, then let INST
     perform its ordinary checked substitution. Sharing is not evidence. *)
  fun prepare_schema_substitution raw theorem substitution =
    let
      val maximum = SmtResource.max_bv_replay_term_nodes
      val comparisons = Int.max (1,raw) * Int.max (1,List.length substitution)
      val allowance = maximum div comparisons
      fun small_type ty =
        let
          fun visit [] n = true
            | visit ([] :: rest) n = visit rest n
            | visit ((ty :: siblings) :: rest) n =
                if n = allowance then false
                else if Type.is_vartype ty then
                  visit (siblings :: rest) (n + 1)
                else visit (#Args (Type.dest_thy_typeid ty) ::
                  siblings :: rest) (n + 1)
        in visit [[ty]] 0 end
      val hard = List.exists
        (fn {redex,residue} => not (small_type (Term.type_of redex)))
        substitution
    in
      if hard then PolyML.shareCommonData (theorem,substitution) else ()
    end
end
