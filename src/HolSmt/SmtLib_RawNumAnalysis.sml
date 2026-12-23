structure SmtLib_RawNumAnalysis :> SmtLib_RawNumAnalysis =
struct
  datatype expectation = Unspecified | OpaqueNum | IntBacked

  type z3_context =
    {dest_let : Term.term -> (Term.term * Term.term) list * Term.term,
     datatype_case_head : Term.term -> bool,
     constructed_bag_read : Term.term -> bool,
     mark_int_case : Term.term -> unit}

  fun collect_terms
      {is_bag, is_integer_coercion, is_num_head, is_bag_card_head}
      (z3 : z3_context option) initial roots =
    let
      val numbers = ref (Redblackset.empty Term.compare)
      val branches = Array.array (127, [])
      fun cached expected term compute =
        let
          val index = SmtReplayImport.pointer_bucket 1
            (Array.length branches) term
          fun matches (saved, context) = context = expected andalso
            Portable.pointer_eq (saved, term)
        in
          if List.exists matches (Array.sub (branches, index)) then ()
          else
            let
              val _ = compute ()
              val entries = case Array.sub (branches, index) of
                  first :: second :: third :: _ => [first,second,third]
                | rest => rest
              (* A completed visit only adds markers to the query-wide set.
                 Keep collisions bounded even on identical-looking branches. *)
            in Array.update (branches,index,(term,expected)::entries) end
        end

      fun is_num ty = Type.compare (ty, numSyntax.num) = EQUAL
      fun expected_type ty = if is_num ty then OpaqueNum else Unspecified
      val term_type = expected_type o Term.type_of
      fun compound term = Term.is_comb term orelse Term.is_abs term
      fun is_unary_num_application term =
        Term.is_comb term andalso is_num_head (Term.rator term)

      fun int_bag_read term =
        case z3 of
          NONE => false
        | SOME {constructed_bag_read,...} =>
            term_type term = OpaqueNum andalso
            ((Term.is_comb term andalso is_bag (Term.rator term)) orelse
             constructed_bag_read term)
      fun operand_type left right =
        if int_bag_read left orelse int_bag_read right then IntBacked
        else term_type left
      fun result_type expected term =
        if expected = IntBacked then IntBacked else term_type term
      fun mark term = numbers := Redblackset.add (!numbers,term)

      fun visit expected term =
        if Term.is_abs term then
          cached expected term (fn () =>
            let val (_,range) = Type.dom_rng (Term.type_of term)
                val body_expectation =
                  if expected = IntBacked then IntBacked
                  else if not (is_bag term) then expected_type range
                  else if Option.isSome z3 then IntBacked else Unspecified
            in visit body_expectation (Term.body term) end)
        else if Term.is_comb term then
          let
            val (rator,rand) = Term.dest_comb term
            fun ordinary () =
              let
                val (domain,_) = Type.dom_rng (Term.type_of rator)
                val numeric_arg = is_num domain andalso
                  (not (is_integer_coercion rator) orelse
                   is_unary_num_application rand)
              in
                visit (if expected = IntBacked then IntBacked
                       else Unspecified) rator;
                visit (if numeric_arg then OpaqueNum else Unspecified) rand;
                if expected = OpaqueNum andalso (is_num_head rator orelse
                   is_bag_card_head rator orelse is_bag rator) then mark term
                else ()
              end
            fun descend () =
              case z3 of
                NONE => ordinary ()
              | SOME {dest_let,datatype_case_head,mark_int_case,...} =>
                  if boolSyntax.is_eq term then
                    let val (left,right) = boolSyntax.dest_eq term
                        val image = operand_type left right
                    in visit image left; visit image right end
                  else if boolSyntax.is_cond term then
                    let val (guard,left,right) = boolSyntax.dest_cond term
                        val image = if expected = IntBacked then IntBacked
                                    else operand_type left right
                    in visit (term_type guard) guard;
                       visit image left; visit image right end
                  else if combinSyntax.is_update_comb term then
                    let val ((index,value),base) =
                          combinSyntax.dest_update_comb term
                        val image = if is_bag term orelse is_bag base
                                    then IntBacked else term_type value
                    in visit (term_type index) index;
                       visit image value; visit (term_type base) base end
                  else if boolSyntax.is_let term then
                    (case Lib.total dest_let term of
                       SOME (bindings,body) =>
                         (List.app (fn (binder,value) =>
                            visit (term_type binder) value) bindings;
                          visit (result_type expected body) body)
                     | NONE => ordinary ())
                  else if expected = IntBacked orelse term_type term = OpaqueNum then
                    let val (head,args) = boolSyntax.strip_comb term in
                      case args of
                        scrutinee :: branches =>
                          if datatype_case_head head andalso length branches =
                             length (TypeBase.constructors_of (Term.type_of scrutinee))
                          then
                            (if expected = IntBacked then mark_int_case term else ();
                             visit (term_type scrutinee) scrutinee;
                             List.app (fn branch =>
                               visit (result_type expected branch) branch) branches)
                          else ordinary ()
                      | [] => ordinary ()
                    end
                  else ordinary ()
          in
            (* Only forks can revisit both sides of a shared subterm. *)
            if Term.is_comb rator andalso compound rand andalso
               compound (Term.rand rator) then cached expected term descend
            else descend ()
          end
        else ()
    in
      List.app (visit initial) roots;
      !numbers
    end
end
