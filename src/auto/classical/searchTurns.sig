signature searchTurns =
sig
  include Abbrev

  (* The searches of one invocation.  An invocation may read its goal in
     several ways, each tried where the one before it has failed: with the
     simplifier's rules as they stand and as views, with its facts as rules
     and as assumptions.  A search that goes on for ever would hide the
     readings after it. *)
  type turns

  (* [taking_turns body] runs [body turns], whose searches are all made by
     [search turns].  A search that has spent its share of work is stopped
     and fails, so that [body] goes on to its next reading.  When [body]
     has failed, the searches that were stopped go on in turn, each from
     where it stopped and with twice the share, until one finds a proof or
     all have ended.  The first search still open has turns eight times as
     long as the others', up to a bound that the proofs known of first
     searches do not reach, so that these cost little more than if the
     readings followed one another.  Then the others catch up, and from
     there on all turns are as long.  [body] is run again only to use a
     proof: it must make the same searches again up to there, and each is
     answered by what is known of it.  A search that ends within the first
     share runs as it would alone.  While the steps of a reading cost just
     what those of an earlier one did, its share buys a quarter of the
     work.

     [charge] is told of the work of all the searches before they do it,
     and an exception it raises ends the call.  [budget] is the one their
     normalizations are charged to, and these have two accounts, each with
     the limit of [budget].  The first search still open has what it would
     have if the readings followed one another: the limit, less what the
     readings before it took.  All else is charged to the other account: the
     other searches, what the readings do between them, and the fair search
     beside the first one's depth-first search.  Once that account is spent,
     the first search goes on alone; if it fails, the next one goes on in
     its place.  Once the first search has spent the limit, it goes on in
     turn with the others, on what these have left, if it has done as much
     work as a depth-first search does alone; if not, it fails.  The call
     ends when both accounts are spent.  [budget] holds the count of the
     account in use.  For as long as a reading's search repeats an earlier
     one's of the same goal, it has back what it is charged for a step, but
     no more than the earlier search was.  Where the earlier one was stopped
     by the limit within an expansion, this one has a quarter of what is
     left for that expansion, and its account counts as spent if that is
     not enough. *)
  val taking_turns :
    {charge : int -> unit, budget : searchBudget.budget} ->
    (turns -> tactic) -> tactic

  (* A share is of the [size]s of the steps: the searches share the call's
     normalizations, and a state takes them by its size.  [work] stands
     for the time of a step. *)
  type cost = {work : int, size : int}

  (* [search turns engine] is the first result of [engine meter], which is
     to call [#expanding meter] with the cost of each expansion of a state,
     before it, and [#stepping meter] with that of each safe step in it:
     safe steps may go on for ever.  Both may raise an exception to stop
     the search there: forced once more, the engine's sequence must go on
     with that expansion, from its beginning.  [#going meter] is for the
     fair search of a depth-first engine (see
     [clasetSearch.CHECKED_DEPTH_SOLVE]).  Each application to [turns]
     and [engine] is a reading, whose searches the tactic makes for the
     goals it is applied to; [#first meter] says that it is the first. *)
  type meter =
    {expanding : cost -> unit, stepping : cost -> unit,
     going : {fair : bool} -> bool, first : bool}
  val search : turns -> (meter -> NTactical.ntactic) -> tactic
end
