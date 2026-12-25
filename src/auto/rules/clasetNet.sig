signature clasetNet =
sig
  type term = Term.term
  type 'a net

  val empty : 'a net
  val insert : {pat : term, patvars : term HOLset.set} * 'a ->
               'a net -> 'a net
  (* Filter only values entered under the given pattern's labels. *)
  val filter_at : {pat : term, patvars : term HOLset.set} ->
                  ('a -> bool) -> 'a net -> 'a net
  val match : term -> 'a net -> 'a list
  val unify : {q : term, qvars : term HOLset.set} -> 'a net -> 'a list
  (* Treat the free variables of the query the predicate picks as
     schematic and the others as opaque.  The callback may raise to
     interrupt a measured traversal; the net is persistent, so every
     checkpoint is safe.  The result has the same order as an ordinary
     query. *)
  val unifyMeasured :
    (unit -> unit) -> (term -> bool) -> term -> 'a net -> 'a list
  (* What a query offers the walk at one of its positions: see
     [unifyViewMeasured]. *)
  datatype 'a view =
      Schematic
    | Opaque
    | BoundVar
    | Constant of KernelSig.kernelname
    | Free of string
    | Abstraction of 'a
    | Application of 'a * 'a
  (* A query in any representation, read through its view, which the walk
     asks at each position it reaches, from the top: a schematic position
     meets any stored subterm, an opaque one a pattern variable or any
     pattern free variable, a bound variable only a pattern variable, and
     the rest the patterns labelled alike.  Stored patterns are labelled
     eta-contracted, so the view should be too. *)
  val unifyViewMeasured :
    (unit -> unit) -> ('b -> 'b view) -> 'b -> 'a net -> 'a list
  (* A HOL term's view, with the binders enclosing the position: the
     predicate says which of its free variables are schematic, and the
     flag whether the others are opaque or labelled. *)
  val termView :
    (unit -> unit) -> (term -> bool) -> bool ->
    term * term list -> (term * term list) view
  (* Whether the term is [FST], [SND] or [UNCURRY]. *)
  val reads_pairs : term -> bool
  (* The pair [FST s], [SND s] or [UNCURRY f s] reads, [s].  Where [s] is
     a schematic variable, or a pair so read from one, the unifier may
     still write it out as a pair, and [termView] offers the position as
     schematic. *)
  val read_pair : term -> term option
  val pair_unknown : term -> term
  (* Whether a term is a formula or a relation that only reads schematic
     variables, [UNCURRY f s] or, of a pair of formulas, [FST s].  Written
     out it is [f a b] or [a], which any formula meets. *)
  val reads_any_formula : (term -> bool) -> term -> bool
  (* The pair such a reader, possibly applied to more, reads, and the
     reader with another pair in its place, read where that is written
     out. *)
  val pair_reader : term -> {pair : term, at : term -> term} option
  val vfilter : ('a -> bool) -> 'a net -> 'a net
  val listItems : 'a net -> 'a list
end
