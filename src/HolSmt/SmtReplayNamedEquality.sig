(* The actual policy equality programme, over authenticated named ports. *)
signature SmtReplayNamedEquality =
sig
  type ('node,'edge) operations =
    {tick:unit -> unit,key:'node -> int,
     compare_keys:int * int -> order,
     same:'node * 'node -> bool,
     equality:'node -> ('node * 'node) option,
     application:'node -> ('node * 'node) option,
     constructor:'node -> 'edge,
     definition:'node -> 'edge,reflexive:'node -> 'edge,
     symmetry:'edge list -> 'edge,transitivity:'edge list -> 'edge,
     congruence:'edge list -> 'edge,equality_mp:'edge list -> 'edge,
     conjunction:'edge list -> 'edge,conjunct_left:'edge list -> 'edge,
     error:string -> exn}
  val assemble : ('node,'edge) operations ->
    {rule:string,target:'node,premises:('node * 'edge) list} -> 'edge
end
