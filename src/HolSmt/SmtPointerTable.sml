(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtPointerTable :> SmtPointerTable =
struct
  type ('key, 'a) keyed_table =
    {hint : int -> 'key -> int, ceiling : int,
     buckets : ('key * 'a) list Array.array ref, entries : int ref}
  type 'a table = (Term.term, 'a) keyed_table

  fun new {hint, initial, ceiling} : ('key, 'a) keyed_table =
    {hint = hint, ceiling = ceiling,
     buckets = ref (Array.array (initial, [])), entries = ref 0}

  fun peek_with same entries key =
    case List.find (fn (saved, _) => same (key, saved)) entries of
      NONE => NONE
    | SOME (_, value) => SOME value

  fun peek entries term = peek_with Portable.pointer_eq entries term

  (* A table of one bucket is a list: the hint is first called when the
     table grows. *)
  fun index hint table key =
    case Array.length table of 1 => 0 | size => hint size key

  (* A single bucket grows once it holds more than this many keys. *)
  val list_entries = 64

  fun lookup ({hint, buckets, ...} : ('key, 'a) keyed_table) term =
    let val table = !buckets in
      peek (Array.sub (table, index hint table term)) term
    end

  (* Cons onto bucket [index] of the current array, growing if needed. *)
  fun place ({hint, ceiling, buckets, entries} : ('key, 'a) keyed_table)
        index term value =
    let
      val table = !buckets
      val size = Array.length table
      val _ = Array.update
        (table, index, (term, value) :: Array.sub (table, index))
      val _ = entries := !entries + 1
    in
      if size < ceiling andalso
         !entries > (if size = 1 then list_entries else 2 * size) then
        let
          (* The first size of 3, 7, 15, ... that holds the entries at two
             a bucket: one rehash a growth, and each growth doubles. *)
          fun fit size =
            if size < ceiling andalso !entries > 2 * size then
              fit (Int.min (ceiling, 2 * size + 1))
            else size
          val size = fit (Int.min (ceiling, 2 * size + 1))
          val grown = Array.array (size, [])
          fun move (entry as (term, _)) =
            let val index = hint size term in
              Array.update (grown, index, entry :: Array.sub (grown, index))
            end
          (* Preserve newest-first lookup even for repeated keys. *)
          val _ = Array.app (List.app move o List.rev) table
        in buckets := grown end
      else ()
    end

  fun insert (table as {hint, buckets, ...} : ('key, 'a) keyed_table)
        term value =
    let val current = !buckets in
      place table (index hint current term) term value
    end

  fun clear ({buckets, entries, ...} : ('key, 'a) keyed_table) =
    (Array.modify (fn _ => []) (!buckets); entries := 0)

  fun mark (table as {hint, buckets, ...} : ('key, unit) keyed_table) term =
    let
      val current = !buckets
      val slot = index hint current term
    in
      case peek (Array.sub (current, slot)) term of
        SOME () => false
      | NONE => (place table slot term (); true)
    end

  (* The value bound to [key] under [same], or else [compute ()], which
     [store table slot key value] binds at the slot [key] has in the table
     [compute] leaves: one hint for the lookup and, unless [compute] grew
     the table, for the store. *)
  fun cached same store
        (table as {hint, buckets, ...} : ('key, 'a) keyed_table) key compute =
    let
      val current = !buckets
      val slot = index hint current key
    in
      case peek_with same (Array.sub (current, slot)) key of
        SOME value => value
      | NONE =>
          let
            val value = compute ()
            val latest = !buckets
            val slot = if Portable.pointer_eq (current, latest) then slot
              else index hint latest key
          in store table slot key value; value end
    end

  fun memo_with same table key compute = cached same place table key compute

  fun memo table key compute =
    memo_with Portable.pointer_eq table key compute

  (* A table of one bucket grows as [place] does; a hinted bucket that
     holds eight keys restarts with the newest. *)
  fun forget (table as {buckets, ...} : ('key, 'a) keyed_table)
        slot term value =
    let val current = !buckets in
      if Array.length current = 1 orelse
         List.length (Array.sub (current, slot)) < 8 then
        place table slot term value
      else Array.update (current, slot, [(term, value)])
    end

  fun remember table compute term =
    cached Portable.pointer_eq forget table term (fn () => compute term)

  fun size ({entries, ...} : ('key, 'a) keyed_table) = !entries

  (* For B = start, 2 * start, ...: a tree of at most B * B nodes says no,
     else at most B distinct nodes say yes.  Both counts stop at their
     bound. *)
  fun shared_enough start children same roots =
    let
      fun tree_within limit =
        let
          fun walk ([], _) = true
            | walk (node :: rest, count) =
                count < limit andalso walk (children node @ rest, count + 1)
        in walk (roots, 0) end
      fun distinct_within limit =
        let
          fun walk ([], _, _) = true
            | walk (node :: rest, seen, count) =
                if List.exists (fn prior => same (prior, node)) seen then
                  walk (rest, seen, count)
                else
                  count < limit andalso
                  walk (children node @ rest, node :: seen, count + 1)
        in walk (roots, [], 0) end
      fun test bound =
        not (tree_within (bound * bound)) andalso
        (distinct_within bound orelse test (2 * bound))
    in test start end
end
