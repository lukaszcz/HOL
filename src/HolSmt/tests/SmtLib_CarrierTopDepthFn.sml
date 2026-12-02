signature SmtLib_CarrierTraversalTransport =
sig
  (* Required trusted implementation, not a caller theorem callback record.
     Every focus retains its exact node, actual frames and admission recipe. *)
  type owner
  type focus
  type conversion
  datatype shape = Atomic | Application of focus * focus | Binder of focus

  val retire : owner -> unit
  (* Debit the SAME invocation work portfolio before each control transition.
     This is not a bound for the internal work of the other operations. *)
  val control : owner -> unit

  val view : owner -> focus -> shape
  val carrier : owner -> focus -> conversion option
  val beta : owner -> focus -> conversion option
  val target : owner -> conversion -> focus
  val compose : owner -> conversion -> conversion -> conversion
  val lift_application : owner -> focus ->
    conversion option * conversion option -> conversion
  val lift_binder : owner -> focus -> conversion -> conversion
  (* Checked, bounded alpha equivalence, not node-ID inequality. *)
  val alpha_changed : owner -> focus -> conversion -> bool
end

signature SmtLib_CarrierTopDepth =
sig
  type owner
  type focus
  type conversion
  type session
  (* The owner is already established; this creates no Source or budget. *)
  val start : owner -> focus -> session
  val run : session -> conversion option
  val close : session -> unit
end

functor SmtLib_CarrierTopDepthFn
  (T : SmtLib_CarrierTraversalTransport) :>
    SmtLib_CarrierTopDepth
      where type owner = T.owner
      where type focus = T.focus
      where type conversion = T.conversion =
struct
  type owner = T.owner
  type focus = T.focus
  type conversion = T.conversion
  datatype session = Session of {owner : owner, original : focus}

  fun after owner original NONE = original
    | after owner original (SOME conversion) = T.target owner conversion

  fun join owner NONE second = second
    | join owner first NONE = first
    | join owner (SOME first) (SOME second) =
        (T.control owner; SOME (T.compose owner first second))

  fun probe owner root focus = (T.control owner; root owner focus)

  fun repeat owner root original =
    let
      fun next current accumulated =
        case probe owner root current of
          NONE => (current, accumulated)
        | SOME conversion =>
            next (T.target owner conversion)
              (join owner accumulated (SOME conversion))
    in next original NONE end

  (* Exact TOP_DEPTH order: repeated root, children, changed-child root retry.
     The retry is ONE root call; success restarts the entire top traversal. *)
  fun top owner root original =
    let
      val _ = T.control owner
      val (middle, initial) = repeat owner root original
    in
      case descend owner root middle of
        NONE => initial
      | SOME conversion =>
          if not (T.alpha_changed owner middle conversion) then initial
          else
            let
              val target = T.target owner conversion
              val prefix = join owner initial (SOME conversion)
            in
              case probe owner root target of
                NONE => prefix
              | SOME retry =>
                  let
                    val restarted = T.target owner retry
                    val prefix = join owner prefix (SOME retry)
                  in join owner prefix (top owner root restarted) end
            end
    end
  and descend owner root original =
    (T.control owner;
     case T.view owner original of
       T.Atomic => NONE
     | T.Application (rator, rand) =>
         let
           (* COMB2_CONV evaluates RATOR before the original RAND. *)
           val left = top owner root rator
           val right = top owner root rand
         in
           case (left, right) of
             (NONE, NONE) => NONE
           | _ =>
               (T.control owner;
                SOME (T.lift_application owner original (left, right)))
         end
     | T.Binder body =>
         (case top owner root body of
            NONE => NONE
          | SOME conversion =>
              (T.control owner;
               SOME (T.lift_binder owner original conversion))))

  fun start owner original = Session {owner = owner, original = original}

  fun close (Session {owner, ...}) = T.retire owner handle _ => ()

  fun run (session as Session {owner, original}) =
    let
      val carrier = top owner T.carrier original
      val middle = after owner original carrier
      (* No beta operation runs before carrier traversal finishes. *)
      val beta = top owner T.beta middle
    in join owner carrier beta end
    handle primary => (close session; raise primary)
end

(* Qualified value hint makes the functor visible to Holdep consumers. *)
structure SmtLib_CarrierTopDepthFn = struct val loaded = () end
