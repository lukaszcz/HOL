(* Arithmetic remains owned by the existing checked procedures. This adapter
   changes their operands, not their mathematical fragment or solver ladder. *)
structure SmtReplayArithmetic :> SmtReplayArithmetic =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtReplayArithmetic"

  (* Admission is terminal through nested workers' HOL_ERR fallback ladders.
     Only the outer consumer restores the original exception. Keep the
     carrier here so each arithmetic invocation can unwrap its own callback
     without exposing that callback's payload to intermediate alternatives. *)
  exception TerminalAdmission of exn
  val admission_scopes = ThreadCell.new (fn () => 0)
  fun with_admission_errors f =
    let
      val depth = admission_scopes ()
      val previous = !depth
      val _ = depth := previous + 1
      val result = Exn.capture f ()
      val _ = depth := previous
    in case result of
        Exn.Exn (TerminalAdmission primary) =>
          if previous = 0 then raise primary
          else raise TerminalAdmission primary
      | _ => Exn.release result
    end

  fun replay_step name f x =
    SmtResource.replay_step name
      (fn y => with_admission_errors (fn () => f y)) x

  (* A callback may reenter an admitted worker. Its failure is already
     terminal in the enclosing consumer: never add a second envelope. *)
  fun propagate_admission_error (primary as TerminalAdmission _) =
        raise primary
    | propagate_admission_error primary =
        if !(admission_scopes ()) = 0 then raise primary
        else raise TerminalAdmission primary

  (* A native owner may retry exactly the raw size refusal of its
     original input. Give it a private marker, without changing ordinary
     admission or its terminal behavior through a replay ladder. *)
  fun with_native_source_limit admit roots run retry =
    let
      exception SourceLimit of exn
      fun original_source term =
        List.exists (fn root => Portable.pointer_eq (root,term)) roots
      fun check term = admit term
        handle error as Feedback.HOL_ERR detail =>
          if Feedback.top_structure_of detail = "SmtReplayArithmetic" andalso
             Feedback.message_of detail =
               "arithmetic operator schema exceeds local admission" andalso
             original_source term then raise SourceLimit error
          else raise error
      fun resume original restore =
        case retry () handle TerminalAdmission (Feedback.HOL_ERR _) => NONE of
          SOME value => value
        | NONE => restore original
    in
      run check
      handle TerminalAdmission (SourceLimit original) =>
        resume original (fn error => raise TerminalAdmission error)
      | SourceLimit original => resume original (fn error => raise error)
    end

  (* Syntax-only admission: word dimensions need not be evaluable when an
     arithmetic procedure discards that operand. Retain a bounded physical
     cache of successful checks, not a structural Type comparison. Repeated
     annotations must not repeatedly unfold the same shared Type tree. *)
  fun new_type_check observe =
    let
      val recent = ref ([] : Type.hol_type list)
      val limit = SmtResource.max_bv_replay_term_nodes
      fun hit _ [] = false
        | hit ty (saved::rest) =
            (observe ();Portable.pointer_eq (ty,saved) orelse hit ty rest)
      fun walk [] _ = ()
        | walk (ty::rest) count =
            (observe ();
             SmtResource.check_limit "word-graph-primitive-type-tree"
               limit (count+1);
             walk ((if Type.is_vartype ty then [] else
               #2 (Type.dest_type ty)) @ rest) (count+1))
    in fn ty =>
      (observe ();
       if hit ty (!recent) then () else
         (walk [ty] 0;
          recent := ty :: List.take (!recent,Int.min (15,length (!recent)))))
    end

  fun new_annotation_check unique observe check_type =
    let
      val recent = ref ([] : Term.term list)
      fun hit term [] = false
        | hit term (old::rest) =
            (observe ();Portable.pointer_eq (term,old) orelse hit term rest)
      fun annotations term =
        if unique andalso hit term (!recent) then () else
          (observe ();check_type (Term.type_of term);
           if Term.is_comb term then
             let val (f,x) = Term.dest_comb term
             in annotations f;annotations x end
           else if Term.is_abs term then
             let val (v,b) = SmtReplayImport.dest_abs_preserving_names term
             in annotations v;annotations b end else ();
           if unique then recent := term ::
             List.take (!recent,Int.min (7,length (!recent))) else ())
    in annotations end

  fun raw_admission_limit () =
    (SmtResource.step_breached ();
     raise ERR "prove" "arithmetic operator schema exceeds local admission")

  fun new_term_check_using unique {limit,observe} =
    let
      val check_type = new_type_check observe
      val annotations = new_annotation_check unique observe check_type
    in fn term =>
      (case SmtReplayImport.bounded_raw_size_with_type_check_observed
          {check_type=check_type,observe=observe,
           limit=SmtResource.scaled limit} term of
         SOME _ => annotations term
       | NONE => raw_admission_limit ())
    end

  val new_term_check = new_term_check_using false

  (* For a check kept over a whole replay.  Every subterm of an admitted
     term is admitted, with its own raw size, so admitted applications and
     abstractions are recorded by pointer with their sizes. Later terms
     built from recorded parts are walked only through their new nodes.
     A proven raw size refusal uses new_term_check's diagnostic directly.
     Other failures are decided by new_term_check. Each bucket holds its
     eight latest entries: equal but distinct terms share a bucket. *)
  fun new_shared_term_check limit =
    let
      val full = new_term_check {limit=limit,observe=fn () => ()}
      val check_type = new_type_check (fn () => ())
      val buckets = 16381
      val table = ref (NONE : (Term.term * int) list Array.array option)
      exception Exceeds of bool
      fun recorded term = case !table of
          NONE => NONE
        | SOME array => Option.map #2 (List.find
            (fn (old,_) => Portable.pointer_eq (old,term))
            (Array.sub (array,SmtResource.pointer_bucket buckets term)))
      fun record term size =
        let
          val array = case !table of
              SOME array => array
            | NONE =>
                let val array = Array.array (buckets,[])
                in table := SOME array;array end
          val index = SmtResource.pointer_bucket buckets term
          val bucket = Array.sub (array,index)
        in
          Array.update (array,index,
            (term,size) :: List.take (bucket,Int.min (7,length bucket)))
        end
      (* The raw size of [term] if it is at most [budget].  Under a binder
         already bounded ([bounded]), every term is within the budget. *)
      fun size bounded budget term =
        if budget < 1 then raise Exceeds (not bounded)
        else case recorded term of
          SOME n =>
            if n <= budget then n
            else raise Exceeds (not bounded andalso Term.is_comb term)
        | NONE =>
            (check_type (Term.type_of term);
             if Term.is_comb term then
               let
                 val (operator,operand) = Term.dest_comb term
                 val m = size bounded (budget - 1) operator
                 val n = 1 + m + size bounded (budget - 1 - m) operand
               in record term n;n end
             else if Term.is_abs term then
               let
                 fun open_body () =
                   let val (variable,body) =
                         SmtReplayImport.dest_abs_preserving_names term
                   in
                     check_type (Term.type_of variable);
                     1 + size true (budget - 1) body
                   end
                 (* Opening walks the whole body: bound the outermost binder
                    first, once, so nested binders aren't walked again. *)
                 val n =
                   if bounded then open_body ()
                   else case
                       SmtReplayImport.bounded_raw_size_with_type_check_observed
                         {check_type=check_type,observe=fn () => (),
                          limit=budget} term of
                     NONE => raise Exceeds true
                   | SOME _ => open_body ()
               in record term n;n end
             else 1)
    in
      fn term => ignore (size false (SmtResource.scaled limit) term)
        (* Outside an opened binder we follow the native preorder
           and remaining raw count. An admitted application has already
           passed the binder checks for its whole tree. If its cached
           size is too large for the remaining count, the native scan
           of any prefix of it has the same size refusal. An explicit
           binder preflight returning NONE already ran that scan. *)
        handle Exceeds true => raw_admission_limit ()
             | Exceeds false => full term
             | Feedback.HOL_ERR _ => full term
    end

end
