(* Small memos for derivations keyed on immutable values: a single entry,
   or the few most recent. *)
signature memoUtil =
sig
  (* Like ThreadLocal, for the automation libraries' long-lived slots.
     A fresh thread sees NONE until its first set on that slot.
     As for per_thread, allocate at library load, not per search. *)
  structure Local :
  sig
    type 'a t
    val new : unit -> 'a t
    val get : 'a t -> 'a option
    val set : 'a t * 'a -> unit
  end

  (* per_thread make is each thread's own [make ()], made at the thread's
     first call.  State that a search writes is held this way, so that
     searches on several threads do not overwrite each other's.  Every
     call of per_thread takes a thread-local slot that is never given
     back, so it is for values made as a library loads, not for each
     goal. *)
  val per_thread : (unit -> 'a) -> unit -> 'a
  (* per_thread_function make is a function that applies the calling
     thread's own [make ()], as a memo wants. *)
  val per_thread_function : (unit -> 'a -> 'b) -> 'a -> 'b
  (* per_thread_held make is per_thread for an owner made while tactics
     run, such as a value kept with a simpset: each thread's [make ()]
     lives and dies with the owner and takes no thread-local slot.  A
     running thread's value is kept however many other threads ask;
     those of exited threads are dropped. *)
  val per_thread_held : (unit -> 'a) -> unit -> 'a

  (* keyed_memo same compute caches the value compute returned for the
     key it last saw, and reuses it for as long as same reports the key
     has not moved.  The equality is the caller's because not every
     source of a key is an equality type -- a derivation keyed on a
     table of theorems compares them by pointer.  A comparison that
     answers "moved" when it has not costs a recomputation and nothing
     else. *)
  val keyed_memo : ('a -> 'a -> bool) -> ('a -> 'b) -> 'a -> 'b

  (* bounded_memo n same compute is keyed_memo's several-entry form: it
     keeps the values compute returned for the n keys it saw most
     recently, and a key that same reports equal to one of them is
     answered by the stored value, without a recomputation.  A hit moves
     its entry to the front, so the entry evicted when an n+1st key
     arrives is the one least recently asked for.  It serves a derivation
     that alternates between a few keys, which a single entry
     recomputes at every change.  The equality is the caller's, as for
     keyed_memo, and a comparison that answers "moved" when it has not
     costs a recomputation and nothing else.  n below 1 keeps no
     entry. *)
  val bounded_memo : int -> ('a -> 'a -> bool) -> ('a -> 'b) -> 'a -> 'b

  (* Answers a procedure gave under a context of theorems.
     answer_tables n same is a table of answers, by question, for each
     of the n contexts most recently asked about, kept as bounded_memo
     keeps them; same says when two contexts are one.  Term.compare
     finds a question by its alpha class. *)
  val answer_tables :
    int -> ('c -> 'c -> bool) -> 'c -> 'a Termtab.table ref
  (* Two lists of theorems state the same things in the same order,
     which is all that what can be proved from them depends on. *)
  val same_statements : Thm.thm list -> Thm.thm list -> bool
  (* within_hypotheses context theorem: the theorem's hypotheses are
     among the context's, so it holds there.  A context assumed afresh
     states what an earlier one stated under hypotheses of its own. *)
  val within_hypotheses : Thm.thm list -> Thm.thm -> bool

  (* identity_memo n compare is a memo for what is derived from an
     object a caller hands in again as the very same object, as a
     theorem it keeps: [memo key object derive] is [derive object],
     kept under [key] with the object and reused while [key] is asked
     with that same object (pointer equality).  Another object under
     the key replaces it.  The key must determine what [derive] makes
     of the object.  It keeps at most n keys, and the n+1st starts it
     afresh. *)
  val identity_memo :
      int -> ('k * 'k -> order) -> 'k -> 'a -> ('a -> 'b) -> 'b
end
