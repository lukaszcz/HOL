(* Copyright (c) 2026 The HOL4 contributors. *)

(* Equations between concatenations.  An equation is read as two lists of
   components, elements and unknown segments, and the common components at
   both ends are cancelled.  The proof search refutes the negated goal: it
   substitutes solved equations, asks arithmetic about the lengths, and
   splits leading components whose lengths are unknown (Nielsen's method).
   It ends: a system of equations is not split if it was split before on the
   same branch, up to the names of the new unknowns, or if it has grown
   larger than the one split first. *)

structure SmtSeqEquations :> SmtSeqEquations =
struct

  open HolKernel

  val ERR = Feedback.mk_HOL_ERR "SmtSeqEquations"

  fun profile name f x = Profile.profile_with_exn_name name f x

  fun const thy name = Term.prim_mk_const {Thy = thy, Name = name}

  val smtstr_rep_tm = const "smtstring" "smtstr_rep"
  val smtstr_concat_tm = const "smtstring" "smtstr_concat"
  val smtstr_len_tm = const "smtstring" "smtstr_len"
  val smtstr_tm = const "smtstring" "SmtStr"
  val str_inj_tm = const "smtstring" "str_inj"
  val seq_eq_tm = const "smtstringz3" "seq_eq"
  val seq_unit_tm = const "smtstringz3" "seq_unit"
  val seq_nth_i_tm = const "smtstringz3" "seq_nth_i"
  val ord_tm = const "string" "ORD"

  val smtstr_ty = #1 (Type.dom_rng (Term.type_of smtstr_rep_tm))

  (* The arguments of [constant] in [term], if it is applied to [arity]. *)
  fun args_of constant arity term =
    let val (head, args) = boolSyntax.strip_comb term in
      if Term.is_const head andalso Term.same_const head constant andalso
         List.length args = arity
      then SOME args else NONE
    end

  (* Like [Term.free_in] and [Term.free_vars], but each shared subterm is
     visited once. *)
  fun occurs part term = SmtResource.exists_dag (Term.aconv part) term

  fun variables_of term =
    let
      val found = ref Term.empty_varset
      fun note t =
        (if Term.is_var t then found := HOLset.add (!found, t) else ();
         false)
    in
      ignore (SmtResource.exists_dag note term); !found
    end

  fun is_list term = Lib.can listSyntax.dest_list_type (Term.type_of term)
  fun is_string term = Term.type_of term = smtstr_ty

  fun is_list_equation term =
    boolSyntax.is_eq term andalso is_list (boolSyntax.lhs term)

  fun is_literal_element term =
    numSyntax.is_numeral term orelse intSyntax.is_int_literal term orelse
    stringSyntax.is_char_literal term orelse
    Term.aconv term boolSyntax.T orelse Term.aconv term boolSyntax.F

  fun rhs_of theorem = boolSyntax.rhs (Thm.concl theorem)

  fun rewr theorem = Conv.REWR_CONV theorem

  val [append_nil_left, append_cons] = Drule.CONJUNCTS listTheory.APPEND
  val [length_nil, length_cons] = Drule.CONJUNCTS listTheory.LENGTH
  val [append_11_left, append_11_right] =
    Drule.CONJUNCTS listTheory.APPEND_11
  val append_11_length =
    Thm.CONJUNCT1 listTheory.APPEND_11_LENGTH
  (* the cancellation rules with their variables bound, left side first *)
  fun closed theorem =
    List.foldr (Lib.uncurry Thm.GEN) theorem
      (Term.free_vars_lr (boolSyntax.lhs (Thm.concl theorem)))
  val append_eq_append = closed listTheory.APPEND_EQ_APPEND
  val smtstr_rep_11 = closed smtstringTheory.smtstr_rep_11
  val smtstr_rep_concat = closed smtstringTheory.smtstr_rep_concat
  val smtstr_rep_str_inj =
    Drule.GEN_ALL smtstringTheory.smtstr_rep_str_inj
  val smtstr_rep_bound = Drule.GEN_ALL smtstringTheory.smtstr_rep_bound
  val ord_bound = Drule.GEN_ALL smtstringTheory.ORD_unicode_bound
  val every_cons = Thm.CONJUNCT2 listTheory.EVERY_DEF
  val every_nil = Thm.CONJUNCT1 listTheory.EVERY_DEF
  val not_not = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES
  val [not_and, not_or] =
    Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)
  val cons_not_nil = Drule.EQF_INTRO (Drule.SPEC_ALL listTheory.NOT_CONS_NIL)

  (* The predicate [EVERY] takes in [smtstr_rep]'s bound. *)
  val code_point_predicate =
    let
      val (_, body) =
        boolSyntax.dest_forall (Thm.concl smtstringTheory.smtstr_rep_def)
      val (antecedent, _) = boolSyntax.dest_imp body
    in Term.rand (Term.rator antecedent) end

  val and_clean =
    Conv.TRY_CONV
      (Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
         [boolTheory.AND_CLAUSES])

  (* ------------------------------------------------------------------ *)
  (* Components                                                          *)
  (* ------------------------------------------------------------------ *)

  datatype component = Element of Term.term | Segment of Term.term

  fun same_component (Element a, Element b) = Term.aconv a b
    | same_component (Segment a, Segment b) = Term.aconv a b
    | same_component _ = false

  fun list_of element_ty components =
    List.foldr
      (fn (Element e, rest) => listSyntax.mk_cons (e, rest)
        | (Segment s, rest) => listSyntax.mk_append (s, rest))
      (listSyntax.mk_nil element_ty) components

  (* The components of a flattened side, where a trailing segment may stand
     without [++ []]. *)
  fun components term =
    if listSyntax.is_cons term then
      let val (head, tail) = listSyntax.dest_cons term
      in Element head :: components tail end
    else if listSyntax.is_append term then
      let val (first, rest) = listSyntax.dest_append term
      in Segment first :: components rest end
    else if listSyntax.is_nil term then []
    else [Segment term]

  (* The list theorem [theorem] at [terms].  The variables are
     instantiated together: [Drule.ISPECL] walks the terms put in before,
     which may be shared, as trees. *)
  fun at element_ty terms theorem =
    let
      val typed = Thm.INST_TYPE [Type.alpha |-> element_ty] theorem
      val variables = #1 (boolSyntax.strip_forall (Thm.concl typed))
    in
      Thm.INST (ListPair.mapEq (op |->) (variables, terms))
        (Drule.SPECL variables typed)
    end

  (* |- t ++ rest = flat, for a flattened [rest]; [opaque] concatenations
     are kept as segments. *)
  fun append_to opaque (t, rest) =
    let val at = at (listSyntax.dest_list_type (Term.type_of t)) in
    if listSyntax.is_cons t then
      let
        val (head, tail) = listSyntax.dest_cons t
        val below = append_to opaque (tail, rest)
        val step = at [tail, rest, head] append_cons
        val cons = Term.rator (listSyntax.mk_cons (head, tail))
      in Thm.TRANS step (Thm.AP_TERM cons below) end
    else if listSyntax.is_append t andalso not (opaque t) then
      let
        val (a, b) = listSyntax.dest_append t
        val assoc = Thm.SYM (at [a, b, rest] listTheory.APPEND_ASSOC)
        val second = append_to opaque (b, rest)
        val middle = rhs_of second
        val first = append_to opaque (a, middle)
        val into = Thm.AP_TERM
          (Term.rator (listSyntax.mk_append (a, middle))) second
      in Thm.TRANS assoc (Thm.TRANS into first) end
    else if listSyntax.is_nil t then at [rest] append_nil_left
    else Thm.REFL (listSyntax.mk_append (t, rest))
    end

  (* |- t = flat, which ends in [] *)
  fun flatten opaque t =
    let
      val element_ty = listSyntax.dest_list_type (Term.type_of t)
      val nil_tm = listSyntax.mk_nil element_ty
    in
      Thm.TRANS (Thm.SYM (at element_ty [t] listTheory.APPEND_NIL))
        (append_to opaque (t, nil_tm))
    end

  (* A shared concatenation is opened like any other term, unless writing
     the sides out would be much larger than they are as graphs.  Then the
     shared concatenations are segments of their own. *)
  fun opaque_for sides =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val shared = SmtReplayCanon.new_pointer_table ()
      val nodes = ref 0
      val large = 1000000000
      fun add (a, b) = if a >= large - b then large else a + b
      fun size t =
        if listSyntax.is_cons t then
          add (1, size (#2 (listSyntax.dest_cons t)))
        else if listSyntax.is_append t then
          case SmtPointerTable.probe seen t of
            SmtPointerTable.Bound n =>
              ((case SmtPointerTable.probe shared t of
                  SmtPointerTable.Bound () => ()
                | SmtPointerTable.Unbound place =>
                    SmtPointerTable.settle shared place t ());
               n)
          | SmtPointerTable.Unbound place =>
              let
                val (a, b) = listSyntax.dest_append t
                val n = add (size a, size b)
              in
                nodes := !nodes + 1;
                SmtPointerTable.settle seen place t n;
                n
              end
        else 1
      val total = List.foldl (fn (t, n) => add (n, size t)) 0 sides
    in
      if total <= 1000 + 4 * !nodes then (fn _ => false)
      else fn t =>
        case SmtPointerTable.probe shared t of
          SmtPointerTable.Bound () => true
        | SmtPointerTable.Unbound _ => false
    end

  (* |- (l = []) <=> conjunction of [x = []] for the segments x, or F *)
  fun nil_conv equation =
    let val l = boolSyntax.lhs equation in
      if listSyntax.is_cons l then rewr cons_not_nil equation
      else if listSyntax.is_nil l then
        Drule.EQT_INTRO (Thm.REFL l)
      else if listSyntax.is_append l then
        Conv.THENC
          (rewr (Thm.CONJUNCT2 listTheory.APPEND_eq_NIL),
           Conv.THENC (Conv.RAND_CONV nil_conv, and_clean)) equation
      else Thm.REFL equation
    end

  (* Drops the [++ []] at the end of a flattened side. *)
  fun end_conv t =
    if listSyntax.is_cons t then Conv.RAND_CONV end_conv t
    else if listSyntax.is_append t then
      if listSyntax.is_nil (#2 (listSyntax.dest_append t)) then
        rewr listTheory.APPEND_NIL t
      else Conv.RAND_CONV end_conv t
    else Conv.ALL_CONV t

  fun distinct_literals (Element a, Element b) =
        is_literal_element a andalso is_literal_element b andalso
        not (Term.aconv a b)
    | distinct_literals _ = false

  fun evaluate_distinct t =
    Conv.THENC (Conv.LAND_CONV computeLib.EVAL_CONV, and_clean) t

  (* |- (l = r) <=> nf, for the components [m] and [n] of two flattened
     sides without a common component at either end. *)
  fun decide opaque element_ty (m, n) =
    let
      val list = list_of element_ty
      val l = list m
      val r = list n
      val equation = boolSyntax.mk_eq (l, r)
      fun swapped () =
        let val swap = Conv.SYM_CONV equation
        in Thm.TRANS swap (decide opaque element_ty (n, m)) end
      val equality = Term.rator (Term.rator equation)
      fun occurs_in x side =
        List.exists (fn c => same_component (c, Segment x)) side
      (* x = a ++ x ++ b leaves nothing in a and b *)
      fun self x other =
        let
          fun split front (c :: back) =
                if same_component (c, Segment x) then (List.rev front, back)
                else split (c :: front) back
            | split _ [] = raise ERR "decide" "segment not found"
          val (front, back) = split [] other
          val a = list front
          val b = list back
          val grouped = listSyntax.mk_append (a, listSyntax.mk_append (x, b))
          val sides =
            Thm.MK_COMB
              (Thm.AP_TERM equality (Drule.ISPEC x listTheory.APPEND_NIL),
               Thm.SYM (flatten opaque grouped))
          val lemma =
            Drule.ISPECL [x, a, b] HolSmtTheory.list_eq_self_middle
          val empty =
            Conv.THENC (Conv.BINOP_CONV nil_conv, and_clean) (rhs_of lemma)
        in Thm.TRANS sides (Thm.TRANS lemma empty) end
      (* The last element apart: |- (l = r) <=> nf by [list_snoc_11] *)
      fun last_apart () =
        let
          fun snoc side =
            case (List.last side, List.take (side, length side - 1)) of
              (Element e, front) =>
                listSyntax.mk_append
                  (list front, listSyntax.mk_list ([e], element_ty))
            | _ => raise ERR "decide" "no last element"
          val sides =
            Thm.MK_COMB
              (Thm.AP_TERM equality (Thm.SYM (flatten opaque (snoc m))),
               Thm.SYM (flatten opaque (snoc n)))
        in
          Thm.TRANS sides
            (Conv.THENC
               (rewr HolSmtTheory.list_snoc_11,
                Conv.THENC
                  (Conv.RAND_CONV computeLib.EVAL_CONV, and_clean))
               (rhs_of sides))
        end
      fun ordered () =
        if Term.compare (l, r) = GREATER then swapped ()
        else Conv.QCONV (Conv.BINOP_CONV end_conv) equation
    in
      case (m, n) of
        ([], []) => Drule.EQT_INTRO (Thm.REFL l)
      | ([], _) => swapped ()
      | (_, []) => nil_conv equation
      | ([Segment x], _) =>
          if occurs_in x n then self x n else ordered ()
      | (_, [Segment y]) =>
          if occurs_in y m then swapped () else ordered ()
      | (first :: _, second :: _) =>
          if distinct_literals (first, second) then
            Conv.THENC
              (rewr listTheory.CONS_11, evaluate_distinct) equation
          else if distinct_literals (List.last m, List.last n) then
            last_apart ()
          else ordered ()
    end

  (* |- (lhs = rhs) <=> nf *)
  fun eq_normal (lhs, rhs) =
    let
      val opaque = opaque_for [lhs, rhs]
      val element_ty = listSyntax.dest_list_type (Term.type_of lhs)
      val list = list_of element_ty
      val left = flatten opaque lhs
      val right = flatten opaque rhs
      val equality = Term.rator (Term.rator (boolSyntax.mk_eq (lhs, rhs)))
      val flat = Thm.MK_COMB (Thm.AP_TERM equality left, right)
      fun common (x :: xs) (y :: ys) acc =
            if same_component (x, y) then common xs ys (x :: acc)
            else (List.rev acc, x :: xs, y :: ys)
        | common xs ys acc = (List.rev acc, xs, ys)
      val (front, m, n) =
        common (components (rhs_of left)) (components (rhs_of right)) []
      val (back, m', n') = common (List.rev m) (List.rev n) []
      val (m, n, back) = (List.rev m', List.rev n', List.rev back)
      val cancelled =
        if null front andalso null back then flat
        else
          let
            val p = list front
            val q = list back
            (* |- p ++ (middle ++ q) = the flattened side *)
            fun side middle =
              let
                val t = listSyntax.mk_append
                  (p, listSyntax.mk_append (list middle, q))
              in flatten opaque t end
            val sides =
              Thm.MK_COMB
                (Thm.AP_TERM equality (Thm.SYM (side m)), Thm.SYM (side n))
            (* |- (p ++ (m ++ q) = p ++ (n ++ q)) <=> (m = n), one end at
               a time, instantiating rather than matching *)
            val rest_m = listSyntax.mk_append (list m, q)
            val rest_n = listSyntax.mk_append (list n, q)
            val at = at element_ty
            val cancel =
              Thm.TRANS (at [p, rest_m, rest_n] append_11_left)
                (at [q, list m, list n] append_11_right)
          in
            Thm.TRANS flat (Thm.TRANS sides cancel)
          end
      val decided = decide opaque element_ty (m, n)
    in
      Thm.TRANS cancelled decided
    end


  (* ------------------------------------------------------------------ *)
  (* Reading strings as lists                                            *)
  (* ------------------------------------------------------------------ *)

  (* What a branch of the search knows: [solved] rewrites a term to what it
     was found equal to, [bounds] holds [|- e <= 196607] for elements, and
     [every] the same for all elements of a segment. *)
  type knowledge =
    {solved : (Term.term * Thm.thm) list,
     bounds : (Term.term * Thm.thm) list,
     every : (Term.term * Thm.thm) list}

  val nothing : knowledge = {solved = [], bounds = [], every = []}

  fun lookup entries t =
    Option.map #2 (List.find (fn (u, _) => Term.aconv u t) entries)

  (* |- P h, for the bound [P], from |- h <= 196607, and back *)
  fun to_predicate h bound =
    Thm.EQ_MP
      (Thm.SYM (Thm.BETA_CONV
         (Term.mk_comb (code_point_predicate, h)))) bound

  fun from_predicate theorem =
    Conv.CONV_RULE Thm.BETA_CONV theorem

  (* |- e <= 196607 *)
  fun bound_of (known : knowledge) e =
    case lookup (#bounds known) e of
      SOME theorem => SOME theorem
    | NONE =>
        if numSyntax.is_numeral e then
          Lib.total (fn () => Drule.EQT_ELIM (computeLib.EVAL_CONV
            (numSyntax.mk_leq
               (e, numSyntax.mk_numeral (Arbnum.fromInt 196607))))) ()
        else
          case args_of seq_nth_i_tm 2 e of
            SOME [string, index] =>
              SOME (Drule.ISPECL [string, index]
                      smtstringz3Theory.seq_nth_i_bound)
          | _ =>
              case args_of ord_tm 1 e of
                SOME [c] =>
                  SOME (Drule.ISPEC c ord_bound)
              | _ => NONE

  (* |- EVERY (\c. c <= 196607) l *)
  fun every_of (known : knowledge) l =
    case lookup (#every known) l of
      SOME theorem => SOME theorem
    | NONE =>
        if listSyntax.is_nil l then
          SOME (Drule.EQT_ELIM
                  (Drule.ISPEC code_point_predicate every_nil))
        else if listSyntax.is_cons l then
          let val (h, t) = listSyntax.dest_cons l in
            case (bound_of known h, every_of known t) of
              (SOME first, SOME rest) =>
                SOME (Thm.EQ_MP
                  (Thm.SYM (Drule.ISPECL [code_point_predicate, h, t]
                              every_cons))
                  (Thm.CONJ (to_predicate h first) rest))
            | _ => NONE
          end
        else if listSyntax.is_append l then
          let val (a, b) = listSyntax.dest_append l in
            case (every_of known a, every_of known b) of
              (SOME first, SOME rest) =>
                SOME (Thm.EQ_MP
                  (Thm.SYM (Drule.ISPECL [code_point_predicate, a, b]
                              listTheory.EVERY_APPEND))
                  (Thm.CONJ first rest))
            | _ => NONE
          end
        else
          case args_of smtstr_rep_tm 1 l of
            SOME [s] =>
              SOME (Drule.ISPEC s smtstr_rep_bound)
          | _ => NONE

  (* What [|- EVERY P l] says about the parts of [l]. *)
  fun note_every theorem (known : knowledge) =
    let
      val l = Term.rand (Thm.concl theorem)
      val {solved, bounds, every} = known
    in
      if listSyntax.is_nil l then known
      else if listSyntax.is_cons l then
        let
          val (h, t) = listSyntax.dest_cons l
          val (first, rest) = Drule.CONJ_PAIR (Thm.EQ_MP
            (Drule.ISPECL [code_point_predicate, h, t] every_cons) theorem)
        in
          note_every rest
            {solved = solved, every = every,
             bounds = (h, from_predicate first) :: bounds}
        end
      else if listSyntax.is_append l then
        let
          val (a, b) = listSyntax.dest_append l
          val (first, rest) = Drule.CONJ_PAIR (Thm.EQ_MP
            (Drule.ISPECL [code_point_predicate, a, b]
               listTheory.EVERY_APPEND) theorem)
        in note_every rest (note_every first known) end
      else
        {solved = solved, bounds = bounds, every = (l, theorem) :: every}
    end

  fun el_conv t =
    let val (index, _) = listSyntax.dest_el t in
      if Arbnum.toInt (numSyntax.dest_numeral index) = 0 then
        Conv.THENC (rewr (Thm.CONJUNCT1 listTheory.EL),
                    rewr listTheory.HD) t
      else
        Conv.THENC
          (Conv.RATOR_CONV (Conv.RAND_CONV numLib.num_CONV),
           Conv.THENC
             (rewr (Thm.CONJUNCT2 listTheory.EL),
              Conv.THENC (Conv.RAND_CONV (rewr listTheory.TL), el_conv))) t
    end

  (* |- t = t', where strings are read as lists of code points, lengths of
     lists are sums, and solved terms are replaced.  Each shared subterm is
     rewritten once. *)
  fun tidy (known : knowledge) =
    let
      val reps = SmtReplayCanon.new_pointer_table ()
      val lengths = SmtReplayCanon.new_pointer_table ()
      fun memo table f t =
        case SmtPointerTable.probe table t of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let val result = f t
            in SmtPointerTable.settle table place t result; result end
      fun join operator (first, second) =
        Thm.MK_COMB (Thm.AP_TERM operator first, second)
      fun operator_of t = Term.rator (Term.rator t)

      (* |- smtstr_rep x = list *)
      fun rep x = memo reps rep_of x
      and rep_of x =
        let val term = Term.mk_comb (smtstr_rep_tm, x) in
          case lookup (#solved known) term of
            SOME theorem => theorem
          | NONE =>
              case args_of smtstr_concat_tm 2 x of
                SOME [a, b] =>
                  let
                    val step = Drule.ISPECL [a, b] smtstr_rep_concat
                  in
                    Thm.TRANS step
                      (join (operator_of (rhs_of step)) (rep a, rep b))
                  end
              | _ => rep_value term x
        end
      and rep_value term x =
        case args_of smtstr_tm 1 x of
          SOME [l] =>
            (case every_of known l of
               SOME every =>
                 Thm.MP (Drule.ISPEC l smtstringTheory.smtstr_rep_def) every
             | NONE => Thm.REFL term)
        | _ =>
            case args_of str_inj_tm 1 x of
              SOME [s] =>
                if stringSyntax.is_string_literal s then
                  let
                    val step =
                      Drule.ISPEC s smtstr_rep_str_inj
                  in
                    Conv.CONV_RULE (Conv.RAND_CONV computeLib.EVAL_CONV) step
                  end
                else Thm.REFL term
            | _ => Thm.REFL term

      (* |- LENGTH l = sum *)
      fun length l = memo lengths length_of l
      and length_of l =
        if listSyntax.is_append l then
          let
            val (a, b) = listSyntax.dest_append l
            val step = Drule.ISPECL [a, b] listTheory.LENGTH_APPEND
          in
            Thm.TRANS step
              (join (operator_of (rhs_of step)) (length a, length b))
          end
        else if listSyntax.is_cons l then
          let
            val (h, t) = listSyntax.dest_cons l
            val step = Drule.ISPECL [h, t] length_cons
          in
            Thm.TRANS step
              (Thm.AP_TERM (Term.rator (rhs_of step)) (length t))
          end
        else if listSyntax.is_nil l then
          rewr length_nil (listSyntax.mk_length l)
        else Thm.REFL (listSyntax.mk_length l)

      fun changed theorem =
        if Term.aconv (boolSyntax.lhs (Thm.concl theorem)) (rhs_of theorem)
        then NONE else SOME theorem

      fun string_equation (a, b) =
        let
          val step = Thm.SYM
            (Drule.ISPECL [a, b] smtstr_rep_11)
          val equality = operator_of (rhs_of step)
        in Thm.TRANS step (join equality (rep a, rep b)) end

      fun string_length x =
        let
          val step = Drule.ISPEC x smtstringTheory.smtstr_len_def
          val list = rep x
          val sum = Thm.TRANS
            (Thm.AP_TERM (Term.rator (Term.rand (rhs_of step))) list)
            (length (rhs_of list))
        in
          Thm.TRANS step (Thm.AP_TERM (Term.rator (rhs_of step)) sum)
        end

      fun nth (string, index) =
        let
          val list = rep string
          val l = rhs_of list
          val (elements, _) = listSyntax.dest_list l
          val i = numSyntax.dest_numeral index
          val _ = Arbnum.< (i, Arbnum.fromInt (List.length elements)) orelse
            raise ERR "nth" "index out of range"
          val in_l = Drule.EQT_ELIM (computeLib.EVAL_CONV
            (numSyntax.mk_less (index, listSyntax.mk_length l)))
          val in_range = Thm.EQ_MP
            (Thm.AP_TERM (Term.rator (Thm.concl in_l))
               (Thm.AP_TERM (Term.rator (listSyntax.mk_length l))
                  (Thm.SYM list)))
            in_l
          val step = Thm.MP
            (Drule.ISPECL [string, index] smtstringz3Theory.seq_nth_i_def)
            in_range
          val into = Thm.TRANS step
            (Thm.AP_TERM (Term.rator (rhs_of step)) list)
        in
          Thm.TRANS into (el_conv (rhs_of into))
        end

      fun word_value t =
        let
          val e = wordsSyntax.dest_n2w (wordsSyntax.dest_w2n t) |> #1
          val bound = Option.valOf (bound_of known e)
          val theorem = Drule.MATCH_MP
            smtstringz3Theory.char_word18_w2n_n2w bound
        in
          if Term.aconv (boolSyntax.lhs (Thm.concl theorem)) t then theorem
          else raise ERR "word_value" "not a character word"
        end

      fun node t =
        if boolSyntax.is_eq t then
          let val (a, b) = boolSyntax.dest_eq t in
            if is_string a then SOME (string_equation (a, b))
            else if is_literal_element a andalso is_literal_element b then
              SOME (computeLib.EVAL_CONV t)
            else NONE
          end
        else
          case args_of seq_eq_tm 2 t of
            SOME [a, b] =>
              let
                val step = Drule.ISPECL [a, b] smtstringz3Theory.seq_eq_def
              in SOME (Thm.TRANS step (string_equation (a, b))) end
          | _ =>
          case args_of seq_unit_tm 1 t of
            SOME [c] =>
              SOME (Drule.ISPEC c smtstringz3Theory.seq_unit_def)
          | _ =>
          case args_of smtstr_len_tm 1 t of
            SOME [x] => SOME (string_length x)
          | _ =>
          case args_of smtstr_rep_tm 1 t of
            SOME [x] => changed (rep x)
          | _ =>
          case args_of seq_nth_i_tm 2 t of
            SOME [string, index] => Lib.total nth (string, index)
          | _ =>
          if listSyntax.is_length t then
            changed (length (listSyntax.dest_length t))
          else if numSyntax.is_numeral t then NONE
          else if intSyntax.is_Num t andalso
                  intSyntax.is_int_literal (intSyntax.dest_Num t) then
            Lib.total computeLib.EVAL_CONV t
          else if wordsSyntax.is_w2n t then Lib.total word_value t
          else NONE

      val rewrite = SmtReplayCanon.rewrite_shared
        {whole = fn t => Option.map SOME (lookup (#solved known) t),
         node = node}
    in
      fn t => case rewrite t of SOME theorem => theorem | NONE => Thm.REFL t
    end

  fun normal_conv t =
    let
      val _ =
        boolSyntax.is_eq t andalso
        (is_list (boolSyntax.lhs t) orelse is_string (boolSyntax.lhs t))
        orelse raise ERR "normal_conv" "not an equation between sequences"
      val read = tidy nothing t
      val (l, r) = boolSyntax.dest_eq (rhs_of read)
    in
      Thm.TRANS read (eq_normal (l, r))
    end

  (* ------------------------------------------------------------------ *)
  (* The search                                                          *)
  (* ------------------------------------------------------------------ *)

  (* The facts of a branch, whose contradiction is sought. *)
  type state =
    {known : knowledge,
     equations : Thm.thm list,   (* between lists, in normal form *)
     disequations : Thm.thm list,
     literals : Thm.thm list,
     disjunctions : Thm.thm list}

  val start : state =
    {known = nothing, equations = [], disequations = [], literals = [],
     disjunctions = []}

  (* |- F, found while facts are added *)
  exception Closed of Thm.thm
  (* a branch that no rule takes further *)
  exception Open

  fun with_equation th ({known, equations, disequations, literals,
                         disjunctions} : state) : state =
    {known = known, equations = equations @ [th],
     disequations = disequations, literals = literals,
     disjunctions = disjunctions}

  fun with_disequation th ({known, equations, disequations, literals,
                            disjunctions} : state) : state =
    {known = known, equations = equations,
     disequations = disequations @ [th], literals = literals,
     disjunctions = disjunctions}

  fun with_literal th ({known, equations, disequations, literals,
                        disjunctions} : state) : state =
    {known = known, equations = equations, disequations = disequations,
     literals = literals @ [th], disjunctions = disjunctions}

  fun with_disjunctions disjunctions ({known, equations, disequations,
                                       literals, ...} : state) : state =
    {known = known, equations = equations, disequations = disequations,
     literals = literals, disjunctions = disjunctions}

  fun contradiction negative positive =
    Thm.MP (Thm.NOT_ELIM negative) positive

  fun is_atom t =
    not (listSyntax.is_cons t orelse listSyntax.is_nil t orelse
         listSyntax.is_append t)

  fun add (st : state) theorem =
    let
      val th = Thm.EQ_MP (tidy (#known st) (Thm.concl theorem)) theorem
      val c = Thm.concl th
      fun continue rule = add st (Conv.CONV_RULE rule th)
    in
      if Term.aconv c boolSyntax.F then raise Closed th
      else if Term.aconv c boolSyntax.T then st
      else if boolSyntax.is_conj c then
        add (add st (Thm.CONJUNCT1 th)) (Thm.CONJUNCT2 th)
      else if boolSyntax.is_disj c then
        with_disjunctions (#disjunctions st @ [th]) st
      else if boolSyntax.is_neg c then add_negation st th
      else if boolSyntax.is_imp_only c then
        continue (rewr boolTheory.IMP_DISJ_THM)
      else if boolSyntax.is_cond c then continue (rewr boolTheory.COND_EXPAND)
      else if boolSyntax.is_eq c then
        let val (a, b) = boolSyntax.dest_eq c in
          if Term.type_of a = Type.bool then
            continue (rewr boolTheory.EQ_EXPAND)
          else if is_list a then add_equation st th
          else if Term.is_var a andalso not (occurs a b) then
            solve st a th
          else if Term.is_var b andalso not (occurs b a) then
            solve st b (Thm.SYM th)
          else add_literal st th
        end
      else add_literal st th
    end

  and add_negation st th =
    let
      val body = boolSyntax.dest_neg (Thm.concl th)
      fun continue rule = add st (Conv.CONV_RULE rule th)
    in
      if Term.aconv body boolSyntax.T then
        raise Closed (contradiction th boolTheory.TRUTH)
      else if Term.aconv body boolSyntax.F then st
      else if boolSyntax.is_neg body then continue (rewr not_not)
      else if boolSyntax.is_disj body then continue (rewr not_or)
      else if boolSyntax.is_conj body then continue (rewr not_and)
      else if boolSyntax.is_imp_only body then
        continue (rewr boolTheory.NOT_IMP)
      else if boolSyntax.is_cond body then
        continue (Conv.RAND_CONV (rewr boolTheory.COND_EXPAND))
      else if boolSyntax.is_eq body andalso
              Term.type_of (boolSyntax.lhs body) = Type.bool then
        continue (rewr HolSmtTheory.not_iff_cases)
      else if is_list_equation body then
        let
          val (a, b) = boolSyntax.dest_eq body
          val normal = eq_normal (a, b)
          val nf = rhs_of normal
        in
          if Term.aconv nf boolSyntax.T then
            raise Closed (contradiction th
              (Thm.EQ_MP (Thm.SYM normal) boolTheory.TRUTH))
          else if Term.aconv nf boolSyntax.F then st
          else with_disequation th st
        end
      else add_literal st th
    end

  and add_literal (st : state) th =
    let
      val c = Thm.concl th
      val negated =
        if boolSyntax.is_neg c then boolSyntax.dest_neg c
        else boolSyntax.mk_neg c
    in
      case List.find (Term.aconv negated o Thm.concl) (#literals st) of
        SOME other =>
          raise Closed
            (if boolSyntax.is_neg c then contradiction th other
             else contradiction other th)
      | NONE => with_literal th st
    end

  and add_equation st th =
    let
      val (l, r) = boolSyntax.dest_eq (Thm.concl th)
      val normal = eq_normal (l, r)
      val reduced = Thm.EQ_MP normal th
      val c = Thm.concl reduced
    in
      if not (is_list_equation c) then add st reduced
      else
        let val (a, b) = boolSyntax.dest_eq c in
          if is_atom a andalso not (occurs a b) then
            solve st a reduced
          else if is_atom b andalso not (occurs b a) then
            solve st b (Thm.SYM reduced)
          else
            case (components a, components b) of
              (Element _ :: _, Element _ :: _) =>
                add st (Conv.CONV_RULE (rewr listTheory.CONS_11) reduced)
            | (m, n) =>
                case (List.last m, List.last n) of
                  (Element _, Element _) => add_last st reduced (m, n)
                | _ => with_equation reduced st
        end
    end

  (* Both sides end in an element: the elements and the rest are equal. *)
  and add_last st th (m, n) =
    let
      val (l, r) = boolSyntax.dest_eq (Thm.concl th)
      val element_ty = listSyntax.dest_list_type (Term.type_of l)
      fun snoc (side, components) =
        case (List.last components,
              List.take (components, List.length components - 1)) of
          (Element e, front) =>
            let
              val apart = listSyntax.mk_append
                (list_of element_ty front,
                 listSyntax.mk_list ([e], element_ty))
              val keep = opaque_for [side]
            in
              Thm.TRANS (flatten keep side) (Thm.SYM (flatten keep apart))
            end
        | _ => raise ERR "add_last" "no last element"
      val equality = Term.rator (Term.rator (Thm.concl th))
      val apart = Thm.EQ_MP
        (Thm.MK_COMB (Thm.AP_TERM equality (snoc (l, m)), snoc (r, n))) th
    in
      add st (Conv.CONV_RULE (rewr HolSmtTheory.list_snoc_11) apart)
    end

  (* [th] is |- v = e with v not in e: replace v everywhere. *)
  and solve (st : state) v th =
    let
      val {solved, bounds, every} = #known st
      val known = {solved = solved, bounds = bounds, every = every}
      val known =
        case every_of known v of
          SOME theorem =>
            note_every
              (Thm.EQ_MP (Thm.AP_TERM (Term.rator (Thm.concl theorem)) th)
                 theorem) known
        | NONE => known
      val replace = tidy {solved = [(v, th)], bounds = #bounds known,
                          every = #every known}
      val solved =
        (v, th) ::
        List.map (fn (u, uth) =>
                    (u, Thm.TRANS uth (replace (rhs_of uth))))
          (#solved known)
      val empty : state =
        {known = {solved = solved, bounds = #bounds known,
                  every = #every known},
         equations = [], disequations = [], literals = [],
         disjunctions = []}
    in
      List.foldl (fn (fact, st) => add st fact) empty
        (#equations st @ #disequations st @ #literals st @
         #disjunctions st)
    end

  fun extend st fact continue =
    continue (add st fact) handle Closed theorem => theorem

  fun has_number t =
    SmtResource.exists_dag (Library.is_number_type o Term.type_of) t

  fun sides th = boolSyntax.dest_eq (Thm.concl th)

  (* |- LENGTH a = LENGTH b, as sums *)
  fun lengths_of st th =
    let
      val (l, _) = sides th
      val length = Term.rator (listSyntax.mk_length l)
    in
      Thm.EQ_MP
        (tidy (#known st) (Thm.concl (Thm.AP_TERM length th)))
        (Thm.AP_TERM length th)
    end

  (* ~(LENGTH a = 0) for a disequation ~(a = []) *)
  fun nonzero_length th =
    let
      val (a, b) =
        boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl th))
      fun from (x, not_nil) =
        SOME (Thm.EQ_MP
          (Thm.AP_TERM boolSyntax.negation
             (Thm.SYM (Drule.ISPEC x listTheory.LENGTH_NIL))) not_nil)
    in
      if listSyntax.is_nil b then from (a, th)
      else if listSyntax.is_nil a then from (b, Drule.NOT_EQ_SYM th)
      else NONE
    end

  (* |- goal, from the facts about numbers and lengths.  [refused] holds the
     questions that arithmetic declined before. *)
  fun arithmetic refused (st : state) goal =
    let
      val numeric =
        List.filter (has_number o Thm.concl) (#literals st)
      val nonzero = List.mapPartial nonzero_length (#disequations st)
      fun has_element th =
        let
          val (l, r) = sides th
          fun element (Element _) = true
            | element (Segment _) = false
        in
          List.exists element (components l) orelse
          List.exists element (components r)
        end
    in
      if Term.aconv goal boolSyntax.F andalso null numeric andalso
         null nonzero andalso not (List.exists has_element (#equations st))
      then NONE
      else
        let
          val lengths = List.map (lengths_of st) (#equations st)
          val about = goal :: List.map Thm.concl (lengths @ numeric)
          val bounds =
            List.mapPartial (fn (e, theorem) =>
              if List.exists (occurs e) about then SOME theorem
              else NONE) (#bounds (#known st))
          val facts = lengths @ nonzero @ numeric @ bounds
          val terms = goal :: List.map Thm.concl facts
          val found =
            List.foldl (fn (t, found) =>
              HOLset.addList (found,
                HolKernel.find_terms listSyntax.is_length t))
              Term.empty_tmset terms
          val names =
            List.map (fn t => (t, Term.genvar numSyntax.num))
              (HOLset.listItems found)
          val abstract =
            Term.subst (List.map (fn (t, v) => t |-> v) names)
          val question = boolSyntax.list_mk_imp
            (List.map (abstract o Thm.concl) facts, abstract goal)
        in
          if List.exists (Term.aconv
               (boolSyntax.list_mk_imp (List.map Thm.concl facts, goal)))
               (!refused)
          then NONE
          else
            let
              val answer = SmtArithProve.prove question
              val instance = Thm.INST
                (List.map (fn (t, v) => v |-> t) names) answer
            in
              SOME (List.foldl (fn (fact, th) => Thm.MP th fact)
                      instance facts)
            end
            handle Feedback.HOL_ERR _ =>
              (refused :=
                 boolSyntax.list_mk_imp (List.map Thm.concl facts, goal)
                 :: !refused;
               NONE)
        end
    end

  (* A normalized disequation that is one of the equations. *)
  fun disagreement (st : state) =
    Lib.get_first (fn th =>
      let
        val (a, b) =
          boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl th))
        val normal = eq_normal (a, b)
        val nf = rhs_of normal
      in
        Option.map (fn same =>
          contradiction th (Thm.EQ_MP (Thm.SYM normal) same))
          (List.find (Term.aconv nf o Thm.concl) (#equations st))
      end) (#disequations st)

  (* |- LENGTH a = n for a segment a of an equation or disequation *)
  fun known_length (st : state) =
    let
      fun used a =
        List.exists (occurs a o Thm.concl)
          (#equations st @ #disequations st)
      fun read th =
        let val (l, r) = sides th in
          if intSyntax.is_injected l andalso intSyntax.is_injected r then
            read (Conv.CONV_RULE (rewr integerTheory.INT_INJ) th)
          else if numSyntax.is_numeral l then read (Thm.SYM th)
          else
            let
              val a = listSyntax.dest_length l
              val n = numSyntax.dest_numeral r
            in
              if is_atom a andalso used a andalso
                 Arbnum.<= (n, Arbnum.fromInt 1000)
              then SOME (a, n, th)
              else NONE
            end
        end
    in
      Lib.get_first (fn th => read th handle Feedback.HOL_ERR _ => NONE)
        (#literals st)
    end

  (* Runs [continue] on the witness of an existential theorem. *)
  fun choose existential continue =
    let
      val (v, body) = boolSyntax.dest_exists (Thm.concl existential)
      val witness = Term.genvar (Term.type_of v)
      val assumed = Thm.ASSUME (Term.subst [v |-> witness] body)
    in
      Thm.CHOOSE (witness, existential) (continue assumed)
    end

  fun cases disjunction first second =
    let val (p, q) = boolSyntax.dest_disj (Thm.concl disjunction) in
      Thm.DISJ_CASES disjunction (first (Thm.ASSUME p))
        (second (Thm.ASSUME q))
    end

  (* The sides of the equations as components, with the unknowns that are
     not [original] named by occurrence.  A segment is named only if it is
     itself an unknown, so no shared concatenation is walked. *)
  fun shape_of original equations =
    let
      fun name (t, (unknowns, named)) =
        if not (Term.is_var t) orelse HOLset.member (original, t) then
          (unknowns, t :: named)
        else
          case List.find (Term.aconv t o #1) unknowns of
            SOME (_, known) => (unknowns, known :: named)
          | NONE =>
              let
                val fresh = Term.mk_var
                  ("%" ^ Int.toString (List.length unknowns), Term.type_of t)
              in ((t, fresh) :: unknowns, fresh :: named) end
      fun name_all (side, (unknowns, sides)) =
        let val (unknowns, named) = List.foldl name (unknowns, []) side
        in (unknowns, List.rev named :: sides) end
      fun names sides = List.rev (#2 (List.foldl name_all ([], []) sides))
      fun term (Element e) = e
        | term (Segment segment) = segment
      fun sides_of th =
        let val (l, r) = boolSyntax.dest_eq (Thm.concl th)
        in [List.map term (components l), List.map term (components r)] end
      val compare = List.collate (List.collate Term.compare)
      val sorted =
        List.map #2
          (Listsort.sort (fn ((a, _), (b, _)) => compare (a, b))
             (List.map (fn th =>
                let val sides = sides_of th in (names sides, sides) end)
                equations))
    in
      names (List.concat sorted)
    end

  fun same_shape (a, b) =
    ListPair.allEq (ListPair.allEq (fn (t, u) => Term.aconv t u)) (a, b)

  fun size_of equations =
    List.foldl (fn (th, n) =>
      let val (l, r) = sides th
      in n + List.length (components l) + List.length (components r) end)
      0 equations

  type history =
    {original : Term.term HOLset.set,  (* the variables of the goal *)
     refused : Term.term list ref,     (* what arithmetic declined *)
     split_before : Term.term list list list, (* shapes split here *)
     bound : int option}               (* the size first split *)

  (* A concatenation that [opaque_for] kept whole.  The lengths and splits
     of the search would write it out as a tree. *)
  fun has_shared_segment th =
    let
      val (l, r) = sides th
      fun shared (Segment t) = listSyntax.is_append t
        | shared (Element _) = false
    in
      List.exists shared (components l) orelse
      List.exists shared (components r)
    end

  fun search (history as {refused, ...} : history) (st : state) =
    let
      val again = search history
    in
      case disagreement st of
        SOME theorem => theorem
      | NONE =>
      if List.exists has_shared_segment (#equations st) then raise Open
      else
      case arithmetic refused st boolSyntax.F of
        SOME theorem => theorem
      | NONE =>
      case #disjunctions st of
        disjunction :: rest =>
          let val without = with_disjunctions rest st in
            cases disjunction
              (fn p => extend without p again)
              (fn q => extend without q again)
          end
      | [] =>
      case known_length st of
        SOME found => split_length again st found
      | NONE => split history st
    end

  and split_length again st (a, n, th) =
    if n = Arbnum.zero then
      extend st
        (Thm.EQ_MP (Drule.ISPEC a listTheory.LENGTH_NIL) th) again
    else
      let
        val suc = numLib.num_CONV (#2 (sides th))
        val m = numSyntax.dest_suc (rhs_of suc)
        val parts = Thm.EQ_MP
          (Drule.ISPECL [a, m] listTheory.LENGTH_CONS) (Thm.TRANS th suc)
      in
        choose parts (fn inner =>
          choose inner (fn both =>
            extend st (Thm.CONJUNCT2 both) (fn st =>
              extend st (Thm.CONJUNCT1 both) again)))
      end

  and split ({original, refused, split_before, bound} : history)
        (st : state) =
    let
      val equations = #equations st
      val _ = not (null equations) orelse raise Open
      val size = size_of equations
      val bound = Option.getOpt (bound, size)
      val _ = size <= bound orelse raise Open
      val shape = shape_of original equations
      val _ =
        not (List.exists (fn other => same_shape (shape, other)) split_before)
        orelse raise Open
      val again = search
        {original = original, refused = refused,
         split_before = shape :: split_before, bound = SOME bound}
      fun heads th =
        let val (l, r) = sides th
        in (List.hd (components l), List.hd (components r)) end
      fun element_head th =
        case heads th of
          (Element _, Segment x) => SOME x
        | (Segment x, Element _) => SOME x
        | _ => NONE
    in
      case Lib.get_first element_head equations of
        SOME x => split_first again st x
      | NONE => split_segments (refused, again) st (List.hd equations)
    end

  (* x = [] \/ x = h :: t *)
  and split_first again st x =
    cases (Drule.ISPEC x listTheory.list_CASES)
      (fn empty => extend st empty again)
      (fn cons =>
         choose cons (fn inner =>
           choose inner (fn parts => extend st parts again)))

  (* x ++ X = y ++ Y: by the lengths of x and y *)
  and split_segments (refused, again) st th =
    let
      val (l, r) = sides th
      val keep = opaque_for [l, r]
      val equality = Term.rator (Term.rator (Thm.concl th))
      val apart = Thm.EQ_MP
        (Thm.MK_COMB
           (Thm.AP_TERM equality (flatten keep l), flatten keep r)) th
      val (left, right) = sides apart
      val (x, rest_x) = listSyntax.dest_append left
      val (y, rest_y) = listSyntax.dest_append right
      val same_length = boolSyntax.mk_eq
        (listSyntax.mk_length x, listSyntax.mk_length y)
    in
      case arithmetic refused st same_length of
        SOME equal =>
          extend st
            (Thm.EQ_MP
               (Thm.MP
                  (Drule.ISPECL [x, rest_x, y, rest_y] append_11_length)
                  equal) apart) again
      | NONE =>
          let
            fun branch existential =
              choose existential (fn both =>
                extend st (Thm.CONJUNCT1 both) (fn st =>
                  extend st (Thm.CONJUNCT2 both) again))
          in
            cases
              (Thm.EQ_MP
                 (Drule.ISPECL [x, rest_x, y, rest_y]
                    append_eq_append) apart)
              branch branch
          end
    end

  fun is_concatenation t =
    listSyntax.is_cons t orelse listSyntax.is_append t orelse
    Option.isSome (args_of smtstr_concat_tm 2 t) orelse
    Option.isSome (args_of seq_unit_tm 1 t) orelse
    (case args_of str_inj_tm 1 t of
       SOME [s] => stringSyntax.is_string_literal s
     | _ => false) orelse
    (case args_of smtstr_tm 1 t of
       SOME [l] => listSyntax.is_cons l
     | _ => false)

  fun has_concatenation_equation goal =
    SmtResource.exists_dag (fn t =>
      let
        val sides =
          if boolSyntax.is_eq t then
            let val (a, b) = boolSyntax.dest_eq t
            in if is_list a orelse is_string a then [a, b] else [] end
          else Option.getOpt (args_of seq_eq_tm 2 t, [])
      in List.exists is_concatenation sides end) goal

  fun prove goal =
    let
      val _ = has_concatenation_equation goal orelse
        raise ERR "prove" "no equation between concatenations"
      val negated = Thm.ASSUME (boolSyntax.mk_neg goal)
      val history : history =
        {original = variables_of goal,
         refused = ref [], split_before = [], bound = NONE}
      val refuted =
        extend start negated (search history)
        handle Open =>
          raise ERR "prove" "the search ended without a contradiction"
    in
      Thm.CCONTR goal refuted
    end

end
