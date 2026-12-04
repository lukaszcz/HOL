(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtPointerTable =
sig
  type 'a table

  (* [hint modulus term] selects a bucket in [0, modulus).  It only places
     keys: lookups compare by physical identity, so the hint supplies no
     equality or proof fact.  The table starts with [initial] buckets and
     doubles (plus one) when entries exceed twice the bucket count, never
     beyond [ceiling] buckets. *)
  val new : {hint : int -> Term.term -> int, initial : int, ceiling : int}
            -> 'a table
  (* The most recent binding of [term] in an association list, by physical
     identity.  Shared with callers that keep small pointer-keyed lists. *)
  val peek : (Term.term * 'a) list -> Term.term -> 'a option
  (* The most recent binding of a physically identical key. *)
  val lookup : 'a table -> Term.term -> 'a option
  val insert : 'a table -> Term.term -> 'a -> unit
  (* [remember table compute term] is the value bound to [term], or else
     [compute term], bound to it in a memo that may forget: a full bucket
     of eight entries restarts with the newest, so keys the hint cannot
     tell apart cost a bounded scan. *)
  val remember : 'a table -> (Term.term -> 'a) -> Term.term -> 'a
  (* Drop every entry.  The bucket array keeps its grown size. *)
  val clear : 'a table -> unit
  (* True exactly on the first visit of a pointer. *)
  val mark : unit table -> Term.term -> bool
  (* Number of insertions since creation or the last [clear]. *)
  val size : 'a table -> int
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
