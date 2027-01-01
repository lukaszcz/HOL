(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtReplayImport :> SmtReplayImport =
struct
  (* A bounded hint only. The observer pays actual public metadata
     steps; callers must still compare physical identity in every bucket.
     Binder bodies are never visited by this programme. *)
  fun pointer_bucket_observed (observe:IntInf.int -> unit) depth modulus root =
    let
      val _ = observe 1
      val _ = if modulus > 0 then () else
        raise Feedback.mk_HOL_ERR "SmtReplayImport" "pointer_bucket"
          "nonpositive bucket count"
      fun add pair = (observe 1;Word.+ pair)
      fun multiply pair = (observe 1;Word.* pair)
      fun previous value = (observe 1;value-1)
      fun name_hash name =
        let
          (* The pure fold has no callback or native mutation. Pay each
             byte's six metadata operations together, before traversing it.
             IntInf prevents machine overflow. *)
          val _ = observe 3
          val _ = observe (6*IntInf.fromInt (String.size name))
        in CharVector.foldl
          (fn (character, hash) => Word.+ (Word.* (hash, 0w33),
            Word.fromInt (Char.ord character))) 0w17 name end
      fun head term =
        (observe 1;if Term.is_var term then
          (observe 2;name_hash (#1 (Term.dest_var term)))
         else (observe 1;if Term.is_const term then
          (observe 4;Word.fromInt (KernelSig.epoch_of
            (#Name (Term.dest_thy_constid term))))
         else (observe 1;if Term.is_abs term then 0w19 else 0w17)))
      fun first_child operator operand =
        (observe 1;if Term.is_comb operator then
          (observe 2;#2 (Term.dest_comb operator)) else operand)
      fun sample 0 _ term = (observe 1;head term)
        | sample remaining first term =
            (observe 2;if not (Term.is_comb term) then head term else
            let
              val _ = observe 1
              val (operator,operand) = Term.dest_comb term
              val _ = observe 1
              val child = if first then first_child operator operand
                          else operand
            in add (multiply (head operator,0w37),
              add (multiply (0w17,sample (previous remaining) first child),
                0w29))
            end)
      fun samples 0 term =
            (observe 2;let val code = head term in (code,code) end)
        | samples remaining term =
            (observe 2;if not (Term.is_comb term) then
              (observe 1;let val code = head term in (code,code) end)
            else
              let
                val _ = observe 1
                val (operator,operand) = Term.dest_comb term
                val first = first_child operator operand
                val _ = observe 1
                val (left,right) = if Portable.pointer_eq (first,operand) then
                    samples (previous remaining) operand
                  else (sample (previous remaining) true first,
                        sample (previous remaining) false operand)
                val prefix = add (multiply (head operator,0w37),0w29)
                fun mix code = add (prefix,multiply (0w17,code))
              in observe 1;(mix left,mix right) end)
      val _ = observe 1
      val (left,right) = samples (Int.max (0,depth)) root
      val hash = add (multiply (0w37,left),right)
      val _ = observe 3
    in Word.toInt (Word.mod (hash,Word.fromInt modulus)) end
  (* The unmetered routing hint has the same word arithmetic and traversal,
     without constructing observer calls at every metadata instruction.
     Keep the paid programme above literal: its debits and first refusals
     are part of the resource contract. Neither route establishes equality. *)
  fun pointer_code depth root =
    let
      fun head term =
        if Term.is_var term then
          CharVector.foldl
            (fn (character,hash) => Word.+ (Word.* (hash,0w33),
              Word.fromInt (Char.ord character))) 0w17
            (#1 (Term.dest_var term))
        else if Term.is_const term then
          Word.fromInt (KernelSig.epoch_of
            (#Name (Term.dest_thy_constid term)))
        else if Term.is_abs term then 0w19 else 0w17
      fun first_child operator operand =
        if Term.is_comb operator then #2 (Term.dest_comb operator)
        else operand
      fun sample 0 _ term = head term
        | sample remaining first term =
            if not (Term.is_comb term) then head term else
              let
                val (operator,operand) = Term.dest_comb term
                val child = if first then first_child operator operand
                            else operand
              in Word.+ (Word.* (head operator,0w37),
                   Word.+ (Word.* (0w17,sample (remaining-1) first child),
                     0w29)) end
      fun samples 0 term = let val code = head term in (code,code) end
        | samples remaining term =
            if not (Term.is_comb term) then
              let val code = head term in (code,code) end
            else
              let
                val (operator,operand) = Term.dest_comb term
                val first = first_child operator operand
                val (left,right) = if Portable.pointer_eq (first,operand)
                  then samples (remaining-1) operand
                  else (sample (remaining-1) true first,
                        sample (remaining-1) false operand)
                val prefix = Word.+ (Word.* (head operator,0w37),0w29)
                fun mix code = Word.+ (prefix,Word.* (0w17,code))
              in (mix left,mix right) end
      val (left,right) = samples (Int.max (0,depth)) root
    in Word.+ (Word.* (0w37,left),right) end
  fun pointer_bucket depth modulus root =
    if modulus > 0 then
      Word.toInt (Word.mod (pointer_code depth root,Word.fromInt modulus))
    else
      raise Feedback.mk_HOL_ERR "SmtReplayImport" "pointer_bucket"
        "nonpositive bucket count"

  datatype traversal = Dag | Tree
  datatype free_variable_query = Collect
    | CollectShared of (traversal -> Term.term * Term.term HOLset.set ->
        Term.term HOLset.set)
    | Witness of {dag : Term.term list ref, tree : Term.term list ref}
  exception ExposedFreeVariable

  fun binder_cache new_entry =
    let
      fun compare (left, right) = if Portable.pointer_eq (left, right)
        then EQUAL else Term.compare (left, right)
      val known = ref (Redblackmap.mkDict compare)
      fun collect binder = case Redblackmap.peek (!known, binder) of
          SOME entry => entry
        | NONE =>
            let val entry = new_entry (Term.FVL [binder] Term.empty_tmset)
            in known := Redblackmap.insert (!known, binder, entry); entry end
    in collect end

  (* Either traversal can supply the answer. Share the kernel result while
     adding it once to each traversal's own accumulator. *)
  fun new_binder_union cache =
    let
      val inspect = cache (fn variables =>
        {variables = variables, dag = ref false, tree = ref false})
      fun add traversal (term, free) =
        let
          val {variables, dag, tree} = inspect term
          val added = case traversal of Dag => dag | Tree => tree
        in
          if !added then free
          else (added := true; HOLset.union (free, variables))
        end
    in add end

  (* Application sharing is context independent. Leave binders to the
     kernel's free-variable traversal rather than opening them with names.
     Advance an ordinary traversal at each cache comparison so collisions
     cannot make the identity cache slower than that traversal. *)
  fun free_variables query roots initial =
    let
      exception TreeComplete
      fun variable (term, free) = case query of
          Witness _ => raise ExposedFreeVariable
        | _ => HOLset.add (free, term)
      fun abstraction traversal (term, free) = case query of
          Collect => Term.FVL [term] free
        | CollectShared add => add traversal (term, free)
        | Witness {dag, tree} =>
            let val binders = case traversal of Dag => dag | Tree => tree
            in binders := term :: !binders; free end
      val tree_pending = ref roots
      val tree_free = ref initial
      fun tree_step () = case !tree_pending of
          [] => raise TreeComplete
        | term :: rest =>
            if Term.is_var term then
              (tree_pending := rest;
               tree_free := variable (term, !tree_free))
            else if Term.is_comb term then
              let val (operator, operand) = Term.dest_comb term
              in tree_pending := operator :: operand :: rest end
            else (tree_pending := rest;
              if Term.is_abs term then
                tree_free := abstraction Tree (term, !tree_free) else ())
      val bucket_count = 4093
      (* Keep short traversals allocation-light. Use the same slot and
         newest-first bucket order before and after allocating the array. *)
      datatype cache = Sparse of int * (int * Term.term) list
        | Dense of Term.term list Array.array
      val cache = ref (Sparse (0,[]))
      fun store buckets (slot,term) =
        Array.update (buckets,slot,term :: Array.sub (buckets,slot))
      fun seen term =
        let
          val _ = tree_step ()
          val slot = pointer_bucket 4 bucket_count term
          fun same other = (tree_step ();Portable.pointer_eq (term,other))
        in
          case !cache of
            Dense buckets =>
              if List.exists same (Array.sub (buckets,slot)) then true
              else (store buckets (slot,term); false)
          | Sparse (count,rows) =>
              if List.exists (fn (key,other) => key = slot andalso same other)
                  rows then true
              else if count < 8 then
                (cache := Sparse (count+1,(slot,term) :: rows); false)
              else
                let
                  val buckets = Array.array (bucket_count,[])
                  val _ = List.app (store buckets) (List.rev rows)
                  val _ = store buckets (slot,term)
                in cache := Dense buckets; false end
        end
      fun walk [] free = free
        | walk (term :: rest) free =
            if Term.is_var term then walk rest (variable (term, free))
            else if Term.is_comb term then
              if seen term then walk rest free
              else let val (operator, operand) = Term.dest_comb term
                   in walk (operator :: operand :: rest) free end
            else if Term.is_abs term then
              walk rest (abstraction Dag (term, free))
            else walk rest free
    in
      walk roots initial handle TreeComplete =>
        (case query of Witness {dag, tree} => dag := !tree | _ => ();
         !tree_free)
    end

  val FVL_dag = free_variables Collect

  fun free_variables_dag root = free_variables
    (CollectShared (new_binder_union binder_cache)) [root] Term.empty_tmset

  (* A binder is an opaque island in the application walk. Admit the
     kernel's traversal before reading its exact lexical free variables. *)
  fun free_variables_dag_ordered admit order root =
    let
      val empty = HOLset.empty order
      fun cache new_entry =
        let val seen = SmtPointerTable.new
          {hint = pointer_code 4, initial = 31, plateau = 4093}
        in fn binder => SmtPointerTable.memo seen binder (fn () =>
          (admit binder; new_entry (Term.FVL [binder] empty)))
        end
    in free_variables (CollectShared (new_binder_union cache)) [root] empty end

  fun free_variables_dag_using admit =
    free_variables_dag_ordered admit Term.compare

  (* Repeated queries share the exact support of application nodes. Count
     retained mask words as well as the entries, so a proof with many
     unrelated variables can fall back to the ordinary DAG traversal. *)
  fun new_free_variable_cache budget =
    let
      exception Full
      fun new_inventory () =
        let
          val nodes = SmtPointerTable.new
            {hint=pointer_code 16,initial=31,plateau=Array.maxLen}
          val variables = ref (Redblackmap.mkDict Term.compare)
          val unspent = ref budget
          fun record bits =
            let
              val words = if bits = 0 then 1
                          else 1 + IntInf.log2 bits div Word.wordSize
            in
              if words > !unspent then raise Full
              else (unspent := !unspent - words; bits)
            end
          fun atom variable =
            case Redblackmap.peek (!variables,variable) of
              SOME bit => bit
            | NONE =>
                let
                  val index = Redblackmap.numItems (!variables)
                  val bit = record (IntInf.<< (1,Word.fromInt index))
                in
                  variables := Redblackmap.insert (!variables,variable,bit);
                  bit
                end
          fun add (variable,set) = IntInf.orb (atom variable,set)
          (* Whole abstractions retain the kernel's lexical binding. *)
          val binder = binder_cache (HOLset.foldl add 0)
          fun join left right =
            if left = right orelse right = 0 then left
            else if left = 0 then right
            else IntInf.orb (left,right)
          fun collect term = SmtPointerTable.memo nodes term (fn () =>
            record (if Term.is_var term then atom term
              else if Term.is_comb term then
                let val (operator,operand) = Term.dest_comb term in
                  join (collect operator) (collect operand) end
              else if Term.is_abs term then binder term
              else 0))
          fun free term =
            let val bits = collect term in
              Redblackmap.foldl (fn (variable,bit,set) =>
                if IntInf.andb (bits,bit) <> 0 then HOLset.add (set,variable)
                else set) Term.empty_tmset (!variables)
            end
        in free end
      val inventory = ref (new_inventory ())
      fun free term = (!inventory) term handle Full =>
        (inventory := new_inventory (); free_variables_dag term)
    in free end

  (* An exposed variable is already a witness. Defer the kernel's binder
     walk until the application traversal finds no such variable. *)
  fun has_free_variables_dag root =
    let
      val binders = ref []
      val query = Witness {dag = binders, tree = ref []}
      fun any_binder binders =
        let val collect = binder_cache Lib.I
        in List.exists (not o HOLset.isEmpty o collect) binders end
    in
      (ignore (free_variables query [root] Term.empty_tmset);
       any_binder (!binders))
      handle ExposedFreeVariable => true
    end

  (* Stock standard dest_abs rebuilds its body. Beta on an atomic argument
     exposes the same syntax lazily, including when the input is a closure.
     Experimental dest_abs already returns its body without rebuilding it.
     A marker need not be fresh: replacement preserves syntax node count. *)
  fun count_body abstraction =
    if Thm.kernelid = "expknl" then #2 (Term.dest_abs abstraction)
    else
      let
        val (domain, _) = Type.dom_rng (Term.type_of abstraction)
        val marker = Term.mk_var ("smt_replay_count", domain)
        val application = Term.mk_comb (abstraction, marker)
      in
        boolSyntax.rhs (Thm.concl (Thm.Beta (Thm.REFL application)))
      end

  (* After the caller's raw/range-Type admission, open with exactly the
     stock destructor's names, but without its possible typed free_vars
     set. Standard all_atomsl visits the stored outer binder first, even
     for a closure. A singleton forces that first insertion through our
     comparator; no body or annotation is compared by this probe. FVL
     below collects only free names. Native variant also uses only names,
     so on a clash this chooses exactly the native dest_abs variant. *)
  fun dest_abs_preserving_names term =
    if Thm.kernelid = "expknl" then Term.dest_abs term
    else
      let
        exception Binder of Term.term
        val seed = Term.mk_var ("smt_replay_binder_probe",Type.bool)
        fun capture (left,right) = raise Binder
          (if Portable.pointer_eq (left,seed) then right else left)
        val variable =
          (ignore (Term.all_atomsl [term]
             (HOLset.add (HOLset.empty capture,seed)));
           raise Fail "abstraction without binder")
          handle Binder variable => variable
        fun names (left,right) = String.compare
          (#1 (Term.dest_var left),#1 (Term.dest_var right))
        val free = Term.FVL [term] (HOLset.empty names)
        val opened = if HOLset.member (free,variable) then
            Term.rename_bvar
              (#1 (Term.dest_var (Term.variant (HOLset.listItems free)
                variable))) term
          else term
      in Term.dest_abs opened end

  (* This is deliberately an unfolded visitor. Public closure destructors
     need not preserve physical sharing, and these callers require a tree
     budget. The worklist stops before exposing an unadmitted binder body. *)
  fun bounded_size_observed_program before_open visit_seen binder_slot
      binder_seen limit root =
    if limit < 0 then NONE
    else
      let
        fun walk ([], count) = (visit_seen ();SOME count)
          | walk (term :: rest, count) =
              (visit_seen ();
               if count >= limit then NONE
              else if Term.is_comb term then
                let val _ = visit_seen ()
                    val (operator, operand) = Term.dest_comb term
                    val _ = visit_seen ()
                in walk (operator :: operand :: rest, count + 1) end
              else if Term.is_abs term then
                if binder_slot andalso limit - count < 2 then NONE
                else (visit_seen ();binder_seen ();
                  (* Standard count_body constructs REFL/Beta at the range
                     Type. The caller must admit that work, not merely the
                     function Type's short-circuit classification. *)
                  before_open term;
                  walk (count_body term :: rest,
                    count + (if binder_slot then 2 else 1)))
              else (visit_seen ();walk (rest, count + 1)))
      in walk ([root], 0) end
  fun bounded_size_program binder_slot binder_seen limit root =
    bounded_size_observed_program (fn _ => ()) (fn () => ()) binder_slot
      binder_seen limit root

  fun bounded_size binder_slot limit root =
    bounded_size_program binder_slot (fn () => ()) limit root
  val bounded_raw_size = bounded_size false
  val bounded_tree_size = bounded_size true
  fun bounded_raw_size_observing_binders observe =
    bounded_size_observed_program (fn _ => ()) (fn () => ()) false observe
  fun bounded_raw_size_with_type_check check_type limit root =
    bounded_size_observed_program (check_type o Term.type_of)
      (fn () => ()) false (fn () => ()) limit root
  fun bounded_tree_size_with_type_check check_type limit root =
    bounded_size_observed_program (check_type o Term.type_of)
      (fn () => ()) true (fn () => ()) limit root
  fun bounded_raw_size_with_type_check_observed
      {check_type,observe,limit} root =
    bounded_size_observed_program (check_type o Term.type_of)
      observe false (fn () => ()) limit root

end
