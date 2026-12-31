structure memoUtil :> memoUtil =
struct

(* A long list of Poly/ML thread-local keys slows even unrelated
   lookups on that thread. Share one key between the search states,
   not the states themselves: each thread owns an extensible array,
   each slot has its own type witness. *)
structure Local =
struct
  type 'a t = int * ('a -> UniversalType.t) * (UniversalType.t -> 'a option)

  val next = Portable.make_counter {init = 0, inc = 1}
  val cells : UniversalType.t option Dynarray.array ThreadLocal.t =
    ThreadLocal.new ()

  fun new () =
    let val (wrap, unwrap) = UniversalType.embed ()
    in (next (), wrap, unwrap) end

  fun get (i, _, unwrap) =
    case ThreadLocal.get cells of
        SOME a => Option.mapPartial unwrap (Dynarray.sub (a, i))
      | NONE => NONE

  fun set ((i, wrap, _), value) =
    let
      val a =
        case ThreadLocal.get cells of
            SOME a => a
          | NONE =>
              let val a = Dynarray.array (i + 1, NONE)
              in ThreadLocal.set (cells, a); a end
    in
      Dynarray.update (a, i, SOME (wrap value))
    end
end

fun per_thread make =
  let
    val cell = Local.new ()
  in
    fn () =>
      case Local.get cell of
          SOME state => state
        | NONE =>
            let val state = make ()
            in Local.set (cell, state); state end
  end

fun per_thread_function make =
  let val own = per_thread make
  in fn argument => own () argument end

(* The values are an immutable list, the thread that came last first, so
   it is read without the lock that guards an update. *)
fun per_thread_held make =
  let
    val held = Sref.new []
    fun switch_to me =
      let
        fun mine (thread, _) = ThreadLocal.equal (thread, me)
        val value =
          case List.find mine (Sref.value held) of
              SOME (_, value) => value
            | NONE => make ()
        fun other_running (entry as (thread, _)) =
          not (mine entry) andalso ThreadLocal.isActive thread
      in
        Sref.update held
          (fn entries => (me, value) :: List.filter other_running entries);
        value
      end
  in
    fn () =>
      let val me = ThreadLocal.self ()
      in
        case Sref.value held of
            (thread, value) :: _ =>
              if ThreadLocal.equal (thread, me) then value else switch_to me
          | [] => switch_to me
      end
  end

(* A false key comparison costs a recomputation and nothing else, so the
   cache cell needs no more synchronization than the source it is read
   against. *)
fun keyed_memo same compute =
  let
    val cache = ref NONE
    fun recompute key =
      let
        val value = compute key
      in
        cache := SOME (key, value); value
      end
  in
    fn key =>
      case !cache of
          SOME (recorded, value) =>
            if same recorded key then value else recompute key
        | NONE => recompute key
  end

(* The cache is most-recent-first.  A hit is removed from it and put
   back in front. *)
fun bounded_memo n same compute =
  if n < 1 then compute
  else
    let
      val cache = ref (0, [])
      fun without_last (entry :: (rest as _ :: _)) =
            entry :: without_last rest
        | without_last _ = []
      fun extract _ [] = NONE
        | extract key ((entry as (recorded, _)) :: rest) =
            if same recorded key then SOME (entry, rest)
            else
              Option.map (fn (found, others) => (found, entry :: others))
                         (extract key rest)
      fun recompute key =
        let
          val value = compute key
          (* Computing may have made recursive calls to this memo. *)
          val (size, entries) = !cache
          val entry = (key, value)
        in
          cache :=
            (if size < n then (size + 1, entry :: entries)
             else (size, entry :: without_last entries));
          value
        end
    in
      fn key =>
        case !cache of
            state as (size, (first as (recorded, value)) :: rest) =>
              if same recorded key then (cache := state; value)
              else
                (case extract key rest of
                     SOME (entry as (_, value), others) =>
                       (cache := (size, entry :: first :: others); value)
                   | NONE => recompute key)
          | _ => recompute key
    end

fun answer_tables n same =
  bounded_memo n same (fn _ => ref Termtab.empty)

fun same_statements recorded context =
  Lib.list_eq
    (fn left => fn right =>
      Portable.pointer_eq (left, right) orelse
      Term.aconv (Thm.concl left) (Thm.concl right))
    recorded context

fun within_hypotheses context theorem =
  HOLset.isEmpty (Thm.hypset theorem) orelse
  HOLset.isSubset
    (Thm.hypset theorem,
     List.foldl (fn (premise, set) => HOLset.union (Thm.hypset premise, set))
       Term.empty_tmset context)

fun identity_memo n compare =
  let
    val memo = ref (Redblackmap.mkDict compare)
  in
    fn key => fn object => fn derive =>
      case Redblackmap.peek (!memo, key) of
          SOME (known, derived) =>
            if Portable.pointer_eq (known, object) then derived
            else
              let val derived = derive object
              in memo := Redblackmap.insert (!memo, key, (object, derived));
                 derived
              end
        | NONE =>
            let
              val derived = derive object
              val current =
                if Redblackmap.numItems (!memo) < n then !memo
                else Redblackmap.mkDict compare
            in
              memo := Redblackmap.insert (current, key, (object, derived));
              derived
            end
  end

end
