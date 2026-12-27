(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtPointerTable :> SmtPointerTable =
struct
  (* A bucket: entries newest first, each with its key's code.  A table of
     one bucket is a list whose entries carry no code (0w0). *)
  datatype ('key, 'a) chain =
    Empty
  | Entry of 'key * 'a * word * ('key, 'a) chain

  type ('key, 'a) keyed_table =
    {hint : 'key -> word, plateau : int,
     buckets : ('key, 'a) chain Array.array ref, entries : int ref}
  type 'a table = (Term.term, 'a) keyed_table

  (* A single bucket grows once it holds more than this many keys. *)
  val list_entries = 64

  (* A hinted array grows once it holds more than this many keys a
     bucket. *)
  val load = 2

  (* An array leaves the plateau when its average load exceeds this value.
     Bucket scans in a bounded table accumulate quadratically with load.
     Moving the stored entries grows linearly with their number and pays
     for allocating the larger array. The exit rows for a 4093-bucket
     plateau favour a load of 192 over 128. *)
  val plateau_load = 192

  fun peek_with same entries key =
    case List.find (fn (saved, _) => same (key, saved)) entries of
      NONE => NONE
    | SOME (_, value) => SOME value

  fun peek entries term = peek_with Portable.pointer_eq entries term

  (* The bucket of [code] in an array of [size] buckets. *)
  fun slot size code = Word.toInt (Word.mod (code, Word.fromInt size))

  (* The bucket of [code] in [current]: a list has one. *)
  fun index current code =
    case Array.length current of 1 => 0 | size => slot size code

  fun find same chain key =
    case chain of
      Empty => NONE
    | Entry (saved, value, _, rest) =>
        if same (key, saved) then SOME value else find same rest key

  (* The size after [size], as the doubling of the bounded table it
     replaces: growth lands on that table's sizes and entry counts. *)
  fun larger size = 2 * size + 1

  fun new {hint, initial, plateau} : ('key, 'a) keyed_table =
    {hint = hint, plateau = plateau,
     buckets = ref (Array.array (initial, Empty)), entries = ref 0}

  (* Past the plateau, a grown array is [larger] applied this many
     times. *)
  val growth = 2

  (* The entries an array of [size] buckets holds before it grows. *)
  fun capacity plateau size =
    if size = 1 then list_entries
    else if size = plateau then plateau_load * size
    else load * size

  (* [key]'s code for [current]: a listed key is not hinted. *)
  fun code_of hint current key =
    if Array.length current = 1 then 0w0 else hint key

  (* The chain [key] belongs to, for a lookup that needs no code. *)
  fun chain_of hint current key =
    Array.sub (current,
      case Array.length current of 1 => 0 | size => slot size (hint key))

  fun lookup ({hint, buckets, ...} : ('key, 'a) keyed_table) key =
    find Portable.pointer_eq (chain_of hint (!buckets) key) key

  fun lookup_counted ({hint, buckets, ...} : ('key, 'a) keyed_table)
        cap key =
    let
      fun scan Empty depth = (NONE, depth)
        | scan (Entry (saved, value, _, rest)) depth =
            if depth >= cap then (NONE, depth)
            else if Portable.pointer_eq (key, saved)
            then (SOME value, depth + 1)
            else scan rest (depth + 1)
    in scan (chain_of hint (!buckets) key) 0 end

  (* Move every entry of [current] into a larger array: below the
     plateau, the first larger size that holds the entries at [load], but
     never past the plateau, as a bounded table grows; leaving the
     plateau, [growth] sizes past the first that holds them at [load];
     past it, [growth] sizes larger.  Leaving the list hints the listed
     keys; every other entry keeps its code. *)
  fun grow ({hint, plateau, buckets, entries} : ('key, 'a) keyed_table)
        current =
    let
      val old_size = Array.length current
      val listed = old_size = 1
      fun step 0 size = size
        | step n size = step (n - 1) (larger size)
      fun fit size =
        if !entries > load * size then fit (larger size) else size
      val size =
        if old_size < plateau then Int.min (fit (larger old_size), plateau)
        else if old_size = plateau then step growth (fit old_size)
        else step growth old_size
      val grown = Array.array (size, Empty)
      (* Oldest first, so each bucket stays newest first. *)
      fun move Empty = ()
        | move (Entry (key, value, code, rest)) =
            let
              val _ = move rest
              val code = if listed then hint key else code
              val target = slot size code
            in
              Array.update (grown, target,
                Entry (key, value, code, Array.sub (grown, target)))
            end
    in
      Array.app move current;
      buckets := grown
    end

  (* Cons onto bucket [slot], the bucket of [code], of [current], which
     is the current array, growing if needed. *)
  fun place
        (table as {plateau, entries, ...} : ('key, 'a) keyed_table)
        current slot code key value =
    (Array.update (current, slot,
       Entry (key, value, code, Array.sub (current, slot)));
     entries := !entries + 1;
     if !entries > capacity plateau (Array.length current) then
       grow table current
     else ())

  fun insert (table as {hint, buckets, ...} : ('key, 'a) keyed_table)
        key value =
    let
      val current = !buckets
      val code = code_of hint current key
    in place table current (index current code) code key value end

  fun clear ({buckets, entries, ...} : ('key, 'a) keyed_table) =
    (Array.modify (fn _ => Empty) (!buckets); entries := 0)

  fun mark (table as {hint, buckets, ...} : ('key, unit) keyed_table) key =
    let
      val current = !buckets
      val code = code_of hint current key
      val slot = index current code
    in
      case find Portable.pointer_eq (Array.sub (current, slot)) key of
        SOME () => false
      | NONE => (place table current slot code key (); true)
    end

  (* A hinted bucket that holds this many keys restarts with the newest
     in [remember]. *)
  val remembered = 8

  fun bucket_length n Empty = n
    | bucket_length n (Entry (_, _, _, rest)) = bucket_length (n + 1) rest

  (* A full hinted bucket restarts with the newest binding. Account for
     every binding it replaced, including any installed by [insert]. *)
  fun forget (table as {entries, ...} : ('key, 'a) keyed_table)
        current slot code key value =
    if Array.length current = 1 then place table current slot code key value
    else
      let val length = bucket_length 0 (Array.sub (current, slot)) in
        if length < remembered then place table current slot code key value
        else
          (Array.update (current, slot, Entry (key, value, code, Empty));
           entries := !entries - length + 1)
      end

  (* How a missing key's value is bound: by [place] or by [forget]. *)
  datatype store = Place | Forget

  (* Bind [key] to [value] by [how] in the array [compute] left: [slot]
     and [code] are the key's in [current], the array before [compute];
     if [compute] grew the table, a listed key gets its hint. *)
  fun bind how (table as {hint, buckets, ...} : ('key, 'a) keyed_table)
        current slot code key value =
    let
      val latest = !buckets
      val (slot, code) =
        if Portable.pointer_eq (latest, current) then (slot, code)
        else
          let
            val code =
              if Array.length current = 1 then code_of hint latest key
              else code
          in (index latest code, code) end
    in
      case how of
        Place => place table latest slot code key value
      | Forget => forget table latest slot code key value
    end

  type ('key, 'a) place = ('key, 'a) chain Array.array * int * word
  datatype ('key, 'a) probe = Bound of 'a | Unbound of ('key, 'a) place

  fun probe_with same ({hint, buckets, ...} : ('key, 'a) keyed_table) key =
    let
      val current = !buckets
      val code = code_of hint current key
      val slot = index current code
    in
      case find same (Array.sub (current, slot)) key of
        SOME value => Bound value
      | NONE => Unbound (current, slot, code)
    end

  fun probe table key = probe_with Portable.pointer_eq table key

  fun probe_counted ({hint, buckets, ...} : ('key, 'a) keyed_table) key =
    let
      val current = !buckets
      val code = code_of hint current key
      val slot = index current code
      fun scan count Empty = (Unbound (current, slot, code), count)
        | scan count (Entry (saved, value, _, rest)) =
            if Portable.pointer_eq (key, saved) then (Bound value, count + 1)
            else scan (count + 1) rest
    in scan 0 (Array.sub (current, slot)) end

  fun settle table (current, slot, code) key value =
    bind Place table current slot code key value

  (* A private depth-aware memo keeps large same-code families in their own
     tables. Ordinary pointer tables have no additional lookup path. *)
  fun memo_deepening {hint, same, depth, initial, plateau} =
    let
      datatype ('key, 'a) level = Level of
        {depth : int, storage : ('key, 'a) keyed_table,
         routes : (word, ('key, 'a) level) Redblackmap.dict ref,
         postponed : (word, int) Redblackmap.dict ref, next : int ref}
      (* Re-coding is paid for by a scan of the same-code bucket. An
         active level's deeper code and largest bucket together must be
         cheaper than that scan. The estimate prices the sampled paths. *)
      fun price ordinal = 5 * (2 * ordinal + 1)
      fun crowded depth = Int.max (192, 2 * price (8 * depth))
      fun make depth = Level {depth = depth,
        storage = new {hint = hint depth, initial = initial, plateau = plateau},
        routes = ref (Redblackmap.mkDict Word.compare),
        postponed = ref (Redblackmap.mkDict Word.compare),
        next = ref (crowded depth)}
      val root = make depth
      fun siblings Empty _ saved = saved
        | siblings (Entry (key, value, code, rest)) chosen saved =
            siblings rest chosen
              (if code = chosen then (key,value) :: saved else saved)
      fun adapt (Level {depth, storage = {buckets, ...},
                       routes, postponed, ...}) code count =
        let
          val next = 8 * depth
          val floor = crowded depth
          val wait = Option.getOpt (Redblackmap.peek (!postponed,code), floor)
        in
          if count < wait then ()
          else
            let
              val current = !buckets
              val entries = siblings (Array.sub (current, index current code))
                code []
              val size = length entries
              fun diverse [] = false
                | diverse ((first, _) :: rest) =
                    let val code = hint next first in
                      List.exists (fn (key, _) => hint next key <> code)
                        (List.take (rest, Int.min (7, length rest)))
                    end
              val detail =
                if size >= floor andalso diverse entries then
                  let
                    val child as Level {storage, ...} = make next
                    val _ = List.app
                      (fn (key, value) => insert storage key value) entries
                    fun chain_length Empty n = n
                      | chain_length (Entry (_,_,_,rest)) n =
                          chain_length rest (n + 1)
                    val longest = Array.foldl (fn (chain, largest) =>
                      Int.max (largest,chain_length chain 0))
                      0 (!(#buckets storage))
                  in if longest + price next < size then SOME child else NONE end
                else NONE
            in
              case detail of
                SOME child => routes := Redblackmap.insert (!routes,code,child)
              | NONE => postponed := Redblackmap.insert
                  (!postponed,code,2 * count)
            end
        end
      fun route routes code =
        if Redblackmap.numItems (!routes) = 0 then NONE
        else Redblackmap.peek (!routes, code)
      fun count_chain Empty count = count
        | count_chain (Entry (_,_,_,rest)) count = count_chain rest (count + 1)
      (* Check only when a missed lookup had an existing chain to scan.
         Recursion can fill a bucket during a first visit down a spine. *)
      fun collisions (Level {storage = {entries, ...}, next, ...}) chain =
        if !entries < !next then 0
        else case chain of
          Empty => 0
        | _ => (next := !entries + 61; count_chain chain 0)
      fun remember (level as Level {storage, routes, ...}) code key value
          current slot count =
        let
          val routing_code =
            if Array.length current = 1 then (#hint storage) key else code
        in
          case route routes routing_code of
            SOME child => store child key value
          | NONE =>
              (bind Place storage current slot code key value;
               if count >= 192 then adapt level routing_code count else ())
        end
      and store (level as Level {storage = {hint, buckets, ...}, ...}) key value =
        let val active = !buckets
            val code = code_of hint active key
        in remember level code key value active (index active code) 0 end
      fun at (level as Level {storage = {hint, buckets, ...}, routes, ...})
            key compute =
        let
          val current = !buckets
          val code = code_of hint current key
          val slot = index current code
        in
          case route routes code of
            SOME child => at child key compute
          | NONE =>
              let val chain = Array.sub (current, slot) in
                case find same chain key of
                  SOME value => value
                | NONE =>
                    let val count = collisions level chain
                        val value = compute ()
                    in remember level code key value current slot count;
                       value end
              end
        end
    in at root end

  (* The value bound to [key] under [same], or else [compute ()], which
     [how] binds: one hint and one reduction for the lookup and the
     store, unless [compute] grew the table. *)
  fun cached same how
        (table as {hint, buckets, ...} : ('key, 'a) keyed_table) key compute =
    let
      val current = !buckets
      val code = code_of hint current key
      val slot = index current code
    in
      case find same (Array.sub (current, slot)) key of
        SOME value => value
      | NONE =>
          let val value = compute ()
          in bind how table current slot code key value; value end
    end

  fun memo_with same table key compute = cached same Place table key compute

  fun memo table key compute =
    memo_with Portable.pointer_eq table key compute

  fun remember table compute key =
    cached Portable.pointer_eq Forget table key (fn () => compute key)

  fun size ({entries, ...} : ('key, 'a) keyed_table) = !entries

  datatype 'node frame =
    Enter of 'node * int ref
  | Leave of 'node * int ref * int ref

  val maximum = Option.getOpt (Int.maxInt, 1073741823)

  fun add_size (a, b) =
    if a > maximum - b then maximum else a + b

  fun square n = if n > maximum div n then maximum else n * n

  fun tree_walk children (stack as node :: rest, steps) =
        if steps = 0 then stack
        else tree_walk children (children node @ rest, steps - 1)
    | tree_walk _ ([], _) = []

  (* In units of an ordinary walk step, including the observed worst
     normal bucket cost on tested inputs. Count extra comparisons
     independently so the payback rule also handles crowded buckets. *)
  val lookup_price = 49

  fun count_shared children {hint, same} roots (initial, stack) =
    let
      val table = new {hint = hint, initial = 1, plateau = Array.maxLen}
      val {buckets, ...} = table
      val total = ref 0
      val known = ref 0
      val comparisons = ref 0
      fun compare pair = (comparisons := !comparisons + 1; same pair)
      fun count bound (frames as Enter (node, sum) :: rest, entered) =
            (case find compare (chain_of hint (!buckets) node) node of
               SOME size =>
                 (sum := add_size (!sum, size);
                  known := add_size (!known, size);
                  count bound (rest, entered))
             | NONE =>
                 if entered >= bound andalso
                    add_size (lookup_price * entered, !comparisons) >= !known
                 then (frames, entered)
                 else
                   let val own = ref 1 in
                     known := add_size (!known, 1);
                     count bound (List.foldr
                       (fn (child, frames) => Enter (child, own) :: frames)
                       (Leave (node, own, sum) :: rest) (children node),
                       entered + 1)
                   end)
        | count bound (Leave (node, own, sum) :: rest, entered) =
            (insert table node (!own); sum := add_size (!sum, !own);
             count bound (rest, entered))
        | count _ ([], entered) = ([], entered)
      fun decide (bound, entered) =
        !total > square bound andalso
        (entered <= bound orelse decide (2 * bound, entered))
      fun round (bound, pending, walked, frames, entered) =
        let
          val most = square bound
          val (frames, entered) = count bound (frames, entered)
        in
          if List.null frames then decide (bound, entered)
          else if !known > most then
            round (2 * bound, pending, walked, frames, entered)
          else
            case tree_walk children (pending, most - walked) of
              [] => false
            | pending => round (2 * bound, pending, most, frames, entered)
        end
    in
      round (initial, stack, square initial,
        List.map (fn root => Enter (root, total)) roots, 0)
    end

  (* For B = start, 2 * start, ..., a finished tree of at most B * B
     nodes says no. Otherwise, a DAG of at most B distinct nodes says
     yes. The tree walk resumes where it stopped. The counted DAG is
     retained across rounds after the small association-list probe. *)
  fun shared_enough start children (keys as {same, ...}) roots =
    let
      fun distinct_within limit =
        let
          fun visit ([], _, _) = true
            | visit (node :: rest, seen, count) =
                if List.exists (fn prior => same (prior, node)) seen then
                  visit (rest, seen, count)
                else count < limit andalso
                  visit (children node @ rest, node :: seen, count + 1)
        in visit (roots, [], 0) end
      fun test (bound, stack, walked) =
        let val most = square bound in
          case tree_walk children (stack, most - walked) of
            [] => false
          | stack =>
              if bound >= 64 then
                count_shared children keys roots (bound, stack)
              else distinct_within bound orelse test (2 * bound, stack, most)
        end
    in test (start, roots, 0) end
end
