(* Immutable output fragments for the shared outbound dispatcher. *)
signature SmtLib_OutputFragments =
sig
  type doc

  val text : string -> doc
  val concat : doc list -> doc
  val join : string -> doc list -> doc

  (* Visit each occurrence in order, without recursive descent or building
     intermediate strings. Sink exceptions propagate unchanged. *)
  val render : (string -> unit) -> doc -> unit
end
