(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtNonlinearAbstract :> SmtNonlinearAbstract =
struct

  datatype operation = Product | Quotient | Remainder | SmtQuotient

  fun operation_index Product = 0
    | operation_index Quotient = 1
    | operation_index Remainder = 2
    | operation_index SmtQuotient = 3

  val smt_quotient = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvudiv"}

  (* The operation that [tm] applies, with its operands, if neither of them
     is a literal. *)
  fun nonlinear tm =
    if not (Term.is_comb tm andalso Term.is_comb (Term.rator tm)) then NONE
    else
      let
        val (operator,b) = Term.dest_comb tm
        val (head,a) = Term.dest_comb operator
        val operation =
          if Term.same_const head wordsSyntax.word_mul_tm then SOME Product
          else if Term.same_const head wordsSyntax.word_div_tm
          then SOME Quotient
          else if Term.same_const head wordsSyntax.word_mod_tm
          then SOME Remainder
          else if Term.same_const head smt_quotient then SOME SmtQuotient
          else NONE
      in
        case operation of NONE => NONE
        | SOME operation =>
            if wordsSyntax.is_word_literal a orelse
               wordsSyntax.is_word_literal b
            then NONE else SOME (operation,a,b)
      end

  type class =
    {operation : operation, term : Term.term, left : Term.term,
     right : Term.term}

  val pair_compare = Lib.pair_compare (Int.compare, Int.compare)

  (* Leave binder bodies alone: their operands can mention bound variables. *)
  fun outside_binders node =
    SmtReplayCanon.rewrite_shared
      {whole = fn tm => if Term.is_abs tm then SOME NONE else NONE,
       node = node}

  (* Index products before matching the low slices of their operands.
     The source product must already occur in this scope. *)
  fun project_products index goal =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val products = ref (Redblackmap.mkDict pair_compare)
      fun key (left,right) =
        case (index left,index right) of
          (SOME a,SOME b) => SOME (Int.min (a,b), Int.max (a,b))
        | _ => NONE
      fun scan tm =
        if Term.is_comb tm andalso SmtPointerTable.mark seen tm then
          (case nonlinear tm of
             SOME (Product,a,b) => Option.app (fn k =>
               products := Redblackmap.insert (!products,k,(tm,a)))
               (key (a,b))
           | _ => ();
           scan (Term.rator tm); scan (Term.rand tm))
        else ()
      val _ = scan goal
      val admission = Susp.delay SmtWordGraph.new_type_admission
      fun projection lookup tm a b =
        let
          val (hi,lo,x,dimension) = wordsSyntax.dest_word_extract a
          val (other_hi,other_lo,y,_) = wordsSyntax.dest_word_extract b
          val _ = numSyntax.is_numeral hi andalso
            Term.aconv hi other_hi andalso
            Term.aconv lo numSyntax.zero_tm andalso
            Term.aconv other_lo numSyntax.zero_tm orelse raise Conv.UNCHANGED
          val (wide,first) = case Option.mapPartial lookup (key (x,y)) of
              SOME record => record
            | NONE => raise Conv.UNCHANGED
          val _ = List.app (SmtWordGraph.admit_primitive_type
            (Susp.force admission) o Term.type_of) [wide,tm]
          val wide_dimension = wordsSyntax.dim_of wide
          val left = Term.genvar (Term.type_of wide)
          val right = Term.genvar (Term.type_of wide)
          val law = Drule.ISPECL [left,right,hi]
            (Thm.INST_TYPE [{redex=Type.alpha,residue=wide_dimension},
                           {redex=Type.beta,residue=dimension}]
               wordsTheory.WORD_EXTRACT_OVER_MUL)
          val condition = Lib.fst (boolSyntax.dest_imp (Thm.concl law))
          val side = Drule.EQT_ELIM (bossLib.EVAL condition)
          val projected = Thm.INST [{redex=left,residue=x},
                                   {redex=right,residue=y}]
            (Thm.SYM (Thm.MP law side))
          val aligned = if index x = index first then projected
            else Thm.TRANS projected (Thm.AP_TERM
              (Term.rator (boolSyntax.rhs (Thm.concl projected)))
              (Drule.ISPECL [x,y] wordsTheory.WORD_MULT_COMM))
          val result = wordsSyntax.mk_word_extract (hi,lo,wide,dimension)
          val exact = SmtSkeletonProve.exact_equality tm result aligned
        in SOME (exact,wide,result) end
        handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
      fun original k = Redblackmap.peek (!products,k)
      fun normalize extra =
        let
          fun project lookup visit tm a b =
            Option.map (fn (exact,wide,result) =>
              case visit wide of NONE => exact
              | SOME normalized => Thm.TRANS exact
                  (Thm.AP_TERM (Term.rator result) normalized))
              (projection lookup tm a b)
          fun secondary visit tm a b = Option.mapPartial
            (fn lookup => project lookup visit tm a b) extra
          (* Removing an extraction from both operands and inserting at
             most one around the product decreases the term tree even at
             equal widths. Every projection edge visits a smaller term. *)
          fun whole visit tm =
            if Term.is_abs tm then SOME NONE
            else case nonlinear tm of
                SOME (Product,a,b) => SOME
                  (case project original visit tm a b of
                     SOME theorem => SOME theorem
                   | NONE =>
                       let val left = visit a and right = visit b in
                         case (left,right) of
                           (NONE,NONE) => secondary visit tm a b
                         | _ =>
                             let
                               val head = Term.rator (Term.rator tm)
                               val congruence = Thm.MK_COMB
                                 (Thm.MK_COMB (Thm.REFL head,
                                   Option.getOpt (left,Thm.REFL a)),
                                  Option.getOpt (right,Thm.REFL b))
                               val product = boolSyntax.rhs
                                 (Thm.concl congruence)
                               val left = Term.rand (Term.rator product)
                               val right = Term.rand product
                               val projected = case project original visit
                                   product left right of
                                   SOME theorem => SOME theorem
                                 | NONE => secondary visit product left right
                             in SOME (case projected of NONE => congruence
                                  | SOME theorem =>
                                      Thm.TRANS congruence theorem) end
                       end)
              | _ => NONE
        in SmtReplayCanon.shared_rewriter SmtSkeletonProve.anchor_left
             {whole=whole,node=Lib.K NONE} end
      (* Prepare alternative keys only on a miss. This pass uses the raw
         index throughout and shares its postorder results across sources.
         Index only products that remain products after normalization. *)
      val normalized = Susp.delay (fn () =>
        let
          val normalize_original = normalize NONE
          fun add (_, (source,_), table) =
            case normalize_original source of
              NONE => table
            | SOME theorem =>
                let val product = boolSyntax.rhs (Thm.concl theorem) in
                  case nonlinear product of
                    SOME (Product,a,b) =>
                      (case key (a,b) of
                         NONE => table
                       | SOME k => Redblackmap.insert (table,k,(product,a)))
                  | _ => table
                end
        in Redblackmap.foldl add (Redblackmap.mkDict pair_compare)
             (!products) end)
      fun lookup k = Redblackmap.peek (Susp.force normalized,k)
    in
      if Redblackmap.numItems (!products) < 2 then NONE
      else normalize (SOME lookup) goal
    end

  (* Only the applications reachable in the current schematic goal become
     proof parameters. When one parameter covers another, stop at the outer
     application. *)
  fun prove base goal =
    let
      val index = SmtResource.new_bounded_term_index_with_types
        {admit_binder=fn _ => false, intern_type=NONE} Array.maxLen
      val groups = ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare, Type.compare)))
      val classes = ref ([] : class list)
      val recognized = ref (Redblackmap.mkDict Int.compare)
      val comparisons = ref (Redblackmap.mkDict pair_compare)
      val exact = ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare,pair_compare)))
      fun operands_key operation left right =
        case (index left,index right) of
          (SOME a,SOME b) => SOME (operation_index operation,(a,b))
        | _ => NONE
      fun member term =
        case index term of
          SOME identity => Redblackmap.peek (!recognized, identity)
        | NONE =>
            Option.map #term (List.find (fn {term=source,...} =>
              Portable.pointer_eq (source,term)) (!classes))
      fun abstractly t =
        let
          val atoms = ref []
          val seen = SmtReplayCanon.new_pointer_table ()
          val selected = SmtReplayCanon.new_pointer_table ()
          fun visit term =
            if SmtPointerTable.mark seen term then
              case if Option.isSome (nonlinear term) then member term
                   else NONE of
                SOME source =>
                  if SmtPointerTable.mark selected source then
                    atoms := source :: !atoms
                  else ()
              | NONE =>
                  if Term.is_comb term then
                    (visit (Term.rator term); visit (Term.rand term))
                  else ()
            else ()
          val _ = visit t
        in
          case !atoms of [] => base t
          | sources => Library.prove_abstracting_atoms_with
              {native_fallback=false} base sources t
        end

      (* The classes inside an operand are fixed by the time its parent is
         visited. Later classes cannot change a previous schematic query. *)
      datatype comparison = Compared of Thm.thm option | LimitDecline
      exception ComparisonBreach

      fun compare (left,right) =
        if Portable.pointer_eq (left,right) then SOME (Thm.REFL left)
        else
          let
            fun search () =
              let
                (* Preserve steering of the caller's budget if a refused
                   comparison leaves the remaining classes eligible. *)
                fun on_breach _ =
                  (SmtResource.budget_breached (); raise ComparisonBreach)
                fun prove () = abstractly (boolSyntax.mk_eq (left,right))
              in Compared (SOME (SmtResource.scoped_rung on_breach prove
                     (SmtResource.current_budget ()))) end
              handle ComparisonBreach => LimitDecline
                   | Feedback.HOL_ERR error =>
                       if SmtResource.is_limit error then LimitDecline
                       else Compared NONE
            fun checked save =
              case search () of
                Compared result => (save result; result)
              | LimitDecline => NONE
            fun exact theorem =
              SmtSkeletonProve.exact_equality left right theorem
          in
            case (index left, index right) of
              (SOME lhs, SOME rhs) =>
                if lhs = rhs then
                  SOME (SmtSkeletonProve.nodewise_equality left right)
                else (case Redblackmap.peek (!comparisons,(lhs,rhs)) of
                    SOME result => Option.map exact result
                  | NONE => checked (fn result =>
                      let
                        val table = Redblackmap.insert
                          (!comparisons, (lhs,rhs),result)
                      in comparisons := Redblackmap.insert
                          (table,(rhs,lhs),Option.map Thm.SYM result) end))
            | _ =>
                if Term.aconv left right then SOME (Thm.ALPHA left right)
                else checked (Lib.K ())
          end

      fun same (x,y) =
        Portable.pointer_eq (x,y) orelse
        (case (index x, index y) of
           (SOME a, SOME b) => a = b
         | _ => false)
      fun join (payload : class list) tm (operation,a,b) =
        let
          val head = Term.rator (Term.rator tm)
          fun apply (x, y) =
            Thm.MK_COMB (Thm.MK_COMB (Thm.REFL head, x), y)
          fun pair (left, right) (x,y) =
            case compare (left,x) of
              NONE => NONE
            | SOME first => Option.map (fn second => (first,second))
                (compare (right,y))
          fun matches {term,left,right,...} =
            case pair (a,b) (left,right) of
              SOME equations => SOME (term,apply equations)
            | NONE =>
                if operation <> Product orelse same (a,b) orelse
                   same (left,right) then NONE
                else
                  Option.map (fn equations => (term,Thm.TRANS
                    (Drule.ISPECL [a,b] wordsTheory.WORD_MULT_COMM)
                    (apply equations))) (pair (b,a) (left,right))
          fun lookup left right = Option.mapPartial
            (fn key => Redblackmap.peek (!exact,key))
            (operands_key operation left right)
          val direct = lookup a b
          val swapped =
            if isSome direct orelse operation <> Product orelse same (a,b)
            then NONE else lookup b a
          fun first [] = NONE
            | first (entry::rest) =
                case matches entry of NONE => first rest | result => result
        in
          case direct of SOME entry => matches entry
          | NONE => case swapped of SOME entry => matches entry
                    | NONE => first payload
        end

      fun node tm =
        case nonlinear tm of
          NONE => NONE
        | SOME (operation,a,b) =>
            let
              val key = (operation_index operation,Term.type_of tm)
              val prior = Option.getOpt (Redblackmap.peek (!groups,key),[])
            in
              case join prior tm (operation,a,b) of
                SOME (term,equation) =>
                  if same (tm,term) then NONE
                  else SOME (SmtSkeletonProve.anchor_right term
                    (SmtSkeletonProve.anchor_left tm equation))
              | NONE =>
                  let
                    val entry = {operation=operation, term=tm, left=a, right=b}
                    val _ = classes := entry :: !classes
                    val _ = groups := Redblackmap.insert
                      (!groups,key,entry::prior)
                    val _ = Option.app (fn key => exact :=
                      Redblackmap.insert (!exact,key,entry))
                      (operands_key operation a b)
                    val _ = case index tm of NONE => ()
                      | SOME identity => recognized :=
                          Redblackmap.insert (!recognized,identity,tm)
                  in NONE end
            end

      val projected = project_products index goal
      val source = case projected of NONE => goal
        | SOME equation => boolSyntax.rhs (Thm.concl equation)
      val merged = outside_binders node source
      fun transport equation theorem = case equation of NONE => theorem
        | SOME eq => Thm.EQ_MP (Thm.SYM eq) theorem
      fun division_facts ({operation,left,right,...} : class) =
        let
          fun quotient bound division =
            let
              val remainder_group = Option.getOpt (Redblackmap.peek (!groups,
                (operation_index Remainder,Term.type_of left)),[])
              val related = List.exists (fn {left=a,right=b,...} =>
                same (left,a) andalso same (right,b)) remainder_group
            in
              Drule.ISPECL [left,right] bound ::
              (if related then [Drule.ISPECL [left,right] division] else [])
            end
        in
          case operation of
            Quotient => quotient HolSmtTheory.word_div_ls_dividend
              HolSmtTheory.word_div_mod_division
          | SmtQuotient => quotient HolSmtTheory.smt_bvudiv_ls_dividend
              HolSmtTheory.smt_bvudiv_mod_division
          | _ => []
        end

      fun reduced_proof () =
        let
          val reduced = case merged of NONE => source
            | SOME equation => boolSyntax.rhs (Thm.concl equation)
          fun with_facts error =
            case List.concat (List.map division_facts (!classes)) of
              [] => raise Feedback.HOL_ERR error
            | facts =>
                let
                  val implication = abstractly (boolSyntax.list_mk_imp
                    (List.map Thm.concl facts,reduced))
                in List.foldl (fn (fact,th) => Thm.MP th fact)
                  implication facts
                end
          val theorem = abstractly reduced
            handle Feedback.HOL_ERR error => with_facts error
        in
          transport merged theorem
        end
    in
      if List.null (!classes) then base goal
      else transport projected (reduced_proof ())
        handle Feedback.HOL_ERR _ => base goal
    end

end
