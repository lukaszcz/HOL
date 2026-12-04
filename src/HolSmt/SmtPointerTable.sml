(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtPointerTable :> SmtPointerTable =
struct
  type 'a table =
    {hint : int -> Term.term -> int, ceiling : int,
     buckets : (Term.term * 'a) list Array.array ref, entries : int ref}

  fun new {hint, initial, ceiling} : 'a table =
    {hint = hint, ceiling = ceiling,
     buckets = ref (Array.array (initial, [])), entries = ref 0}

  fun peek entries term =
    case List.find (fn (saved, _) => Portable.pointer_eq (term, saved))
        entries of
      NONE => NONE
    | SOME (_, value) => SOME value

  fun lookup ({hint, buckets, ...} : 'a table) term =
    let val table = !buckets in
      peek (Array.sub (table, hint (Array.length table) term)) term
    end

  (* Cons onto bucket [index] of the current array, growing if needed. *)
  fun place ({hint, ceiling, buckets, entries} : 'a table) index term value =
    let
      val table = !buckets
      val size = Array.length table
      val _ = Array.update
        (table, index, (term, value) :: Array.sub (table, index))
      val _ = entries := !entries + 1
    in
      if size < ceiling andalso !entries > 2 * size then
        let
          val size = Int.min (ceiling, 2 * size + 1)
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

  fun insert (table as {hint, buckets, ...} : 'a table) term value =
    let val current = !buckets in
      place table (hint (Array.length current) term) term value
    end

  fun remember (table as {hint, buckets, ...} : 'a table) compute term =
    let
      val current = !buckets
      val index = hint (Array.length current) term
    in
      case peek (Array.sub (current, index)) term of
        SOME value => value
      | NONE =>
          let
            val value = compute term
            val grown = !buckets
            val index =
              if grown = current then index
              else hint (Array.length grown) term
          in
            if List.length (Array.sub (grown, index)) < 8 then
              place table index term value
            else Array.update (grown, index, [(term, value)]);
            value
          end
    end

  fun clear ({buckets, entries, ...} : 'a table) =
    (Array.modify (fn _ => []) (!buckets); entries := 0)

  fun mark (table as {hint, buckets, ...} : unit table) term =
    let
      val current = !buckets
      val index = hint (Array.length current) term
    in
      case peek (Array.sub (current, index)) term of
        SOME () => false
      | NONE => (place table index term (); true)
    end

  fun size ({entries, ...} : 'a table) = !entries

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
