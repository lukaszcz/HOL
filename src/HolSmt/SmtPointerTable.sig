(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtPointerTable =
sig
  type ('key, 'a) keyed_table
  type 'a table = (Term.term, 'a) keyed_table

  (* [hint key] is a code that places [key] in the bucket the code selects
     modulo the bucket count.  It only places keys: lookups compare by
     physical identity (or [memo_with]'s equality), so the hint supplies
     no equality or proof fact.  Entries keep their codes, so the table
     grows without hinting again.  It starts with [initial] buckets and,
     when entries exceed twice the bucket count, grows to the first of
     2n+1, 2(2n+1)+1, ... buckets that holds them two a bucket, up to
     [plateau]. It leaves the plateau when entries exceed 192 per bucket,
     growing two sizes past the first that holds them two a bucket. After
     that it grows two sizes whenever entries exceed twice the bucket
     count. With [plateau = Array.maxLen], it follows the growth before
     the plateau up to the array's capacity. A table of one bucket is a
     list and first hints its keys when the 65th insertion grows it. *)
  val new : {hint : 'key -> word, initial : int, plateau : int}
            -> ('key, 'a) keyed_table
  (* The most recent binding of [term] in an association list, by physical
     identity.  Shared with callers that keep small pointer-keyed lists. *)
  val peek : ('key * 'a) list -> 'key -> 'a option
  (* The most recent binding of a physically identical key. *)
  val lookup : ('key, 'a) keyed_table -> 'key -> 'a option
  (* Compare at most [cap] keys, returning the number compared. A miss
     at the cap need not have exhausted the bucket. *)
  val lookup_counted : ('key, 'a) keyed_table -> int -> 'key ->
    'a option * int
  val insert : ('key, 'a) keyed_table -> 'key -> 'a -> unit
  (* [remember table compute term] is the value bound to [term], or else
     [compute term], bound to it in a memo that may forget: a full bucket
     of eight entries restarts with the newest, so keys the hint cannot
     tell apart cost a bounded scan.  A table of one bucket does not
     forget; it grows as [insert] does. *)
  val remember : ('key, 'a) keyed_table -> ('key -> 'a) -> 'key -> 'a
  (* Drop every entry.  The bucket array keeps its grown size. *)
  val clear : ('key, 'a) keyed_table -> unit
  (* True exactly on the first visit of a pointer. *)
  val mark : ('key, unit) keyed_table -> 'key -> bool
  (* [memo table key compute]: the value of a physically identical key,
     else [compute ()], bound to [key] and returned.  [compute] may use
     the table. *)
  val memo : ('key, 'a) keyed_table -> 'key -> (unit -> 'a) -> 'a
  (* [memo] with keys compared by [same] (an equivalence that agrees with
     the hint) instead of physical identity. *)
  val memo_with : ('key * 'key -> bool) -> ('key, 'a) keyed_table -> 'key ->
                  (unit -> 'a) -> 'a
  (* Number of bindings currently retained, including duplicates. *)
  val size : ('key, 'a) keyed_table -> int
  (* Locate a key, or retain its position until its value is available.
     The position remains valid if other bindings grow this table. *)
  type ('key, 'a) place
  datatype ('key, 'a) probe = Bound of 'a | Unbound of ('key, 'a) place
  val probe : ('key, 'a) keyed_table -> 'key -> ('key, 'a) probe
  (* [same] must agree with the hint, as for [memo_with]. *)
  val probe_with : ('key * 'key -> bool) -> ('key, 'a) keyed_table ->
                   'key -> ('key, 'a) probe
  (* [probe] with the number of pointer comparisons used. *)
  val probe_counted : ('key, 'a) keyed_table -> 'key ->
                      ('key, 'a) probe * int
  val settle : ('key, 'a) keyed_table -> ('key, 'a) place -> 'key -> 'a -> unit

  (* A memo whose crowded code buckets may use deeper advice for the
     same keys. Equality is always checked by [same]. *)
  val memo_deepening : {hint : int -> 'key -> word,
    same : 'key * 'key -> bool, depth : int, initial : int, plateau : int} ->
    'key -> (unit -> 'a) -> 'a

  (* [shared_enough start children same roots]: whether the graph below
     [roots], with nodes identified by [same], is shared enough for an
     exact memo to pay over a walk of its tree: for B = start, 2 * start,
     ..., a tree of at most B * B nodes says no, else at most B distinct
     nodes say yes.  It takes O(min (tree, dag * dag)) steps; on yes the
     DAG has at most the square root of the tree's nodes, on no the tree
     has at most start * start or four times the square of the DAG's. *)
  val shared_enough : int -> ('a -> 'a list) ->
    {hint : 'a -> word, same : 'a * 'a -> bool} -> 'a list -> bool
end
