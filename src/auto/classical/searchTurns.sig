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
     all have ended.  [body] is run again only to use a proof: it must make
     the same searches again up to there, and each is answered by what is
     known of it.  A search that ends within the first share runs as it
     would alone. *)
  val taking_turns : (turns -> tactic) -> tactic

  (* [search turns engine] is the first result of [engine spend], which is
     to call [spend] with the size of each state before it expands it.
     [spend] may raise an exception to stop the search there: forced once
     more, the engine's sequence must go on from that expansion.  Each
     application to [turns] and [engine] is a reading, whose searches the
     tactic makes for the goals it is applied to. *)
  val search : turns -> ((int -> unit) -> NTactical.ntactic) -> tactic
end
