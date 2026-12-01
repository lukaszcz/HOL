structure ThreadCell :> ThreadCell =
struct

(* All of a thread's cells live in one array in one thread-local slot,
   indexed by a number each cell takes when it is made: Poly/ML finds a
   thread-local value by a linear search of the thread's slots, so one
   slot per cell would make each read search all of them.  The slot holds
   a ref to the array, so a thread running on carried cells grows the
   carrier's array. *)
type row = exn option Array.array ref

val slot : row ThreadLocal.t = ThreadLocal.new ()

val next_index = Portable.make_counter {init = 0, inc = 1}

fun new_row () : row = ref (Array.array (16, NONE))

fun row () =
  case ThreadLocal.get slot of
      SOME cells => cells
    | NONE =>
      let val cells = new_row ()
      in ThreadLocal.set (slot, cells); cells end

fun new (init : unit -> 'a) =
  let
    exception Cell of 'a ref
    val i = next_index ()
    fun fresh () =
      let
        val r = ref (init ())
        (* init may itself use cells and grow the row *)
        val cells = row ()
        val n = Array.length (!cells)
        val () =
          if i < n then ()
          else
            let val bigger = Array.array (Int.max (i + 1, 2 * n), NONE)
            in
              Array.copy {src = !cells, dst = bigger, di = 0};
              cells := bigger
            end
      in
        Array.update (!cells, i, SOME (Cell r)); r
      end
    fun get () =
      let val cells = !(row ())
      in
        if i < Array.length cells then
          case Array.sub (cells, i) of
              SOME (Cell r) => r
            | _ => fresh ()
        else fresh ()
      end
  in
    get
  end

fun carry () =
  let
    val cells = row ()
  in
    fn f =>
      let
        val own = ThreadLocal.get slot
        fun restore () =
          ThreadLocal.set (slot, case own of SOME r => r | NONE => new_row ())
        (* Installed inside the protected part, so an interrupt can't
           leave this thread on the caller's row. *)
        fun run () = (ThreadLocal.set (slot, cells); f ())
      in
        Portable.finally restore run ()
      end
  end

end
