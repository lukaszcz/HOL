(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtPointerTable =
sig
  type ('key, 'a) keyed_table
  type 'a table = (Term.term, 'a) keyed_table

  (* [hint modulus key] selects a bucket in [0, modulus).  It only places
     keys: lookups compare by physical identity (or [memo_with]'s
     equality), so the hint supplies no equality or proof fact.  The table
     starts with [initial] buckets and doubles (plus one) when entries
     exceed twice the bucket count, never beyond [ceiling] buckets.  A
     table of one bucket is a list, never hinted, until it holds more than
     64 keys; it then grows to the first such size that holds them. *)
  val new : {hint : int -> 'key -> int, initial : int, ceiling : int}
            -> ('key, 'a) keyed_table
  (* The most recent binding of [term] in an association list, by physical
     identity.  Shared with callers that keep small pointer-keyed lists. *)
  val peek : ('key * 'a) list -> 'key -> 'a option
  (* The most recent binding of a physically identical key. *)
  val lookup : ('key, 'a) keyed_table -> 'key -> 'a option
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
  (* Number of insertions since creation or the last [clear]. *)
  val size : ('key, 'a) keyed_table -> int
  (* [shared_enough start children same roots]: whether the graph below
     [roots], with nodes identified by [same], is shared enough for an
     exact memo to pay over a walk of its tree: for B = start, 2 * start,
     ..., a tree of at most B * B nodes says no, else at most B distinct
     nodes say yes.  It takes O(min (tree, dag * dag)) steps; on yes the
     DAG has at most the square root of the tree's nodes, on no the tree
     has at most start * start or four times the square of the DAG's. *)
  val shared_enough : int -> ('a -> 'a list) -> ('a * 'a -> bool) ->
    'a list -> bool
end
