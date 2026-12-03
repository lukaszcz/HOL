(* Exact shared compact programme; caller retains ownership/admission. *)
signature SmtReplayNamedClause =
sig
  type profile =
    {raw:IntInf.int,inc:IntInf.int,ann:IntInf.int,ty:IntInf.int}
  datatype ('node,'tree) tree_view = ClauseFalse of 'node
    | ClauseLiteral of {node:'node,atom:'node,negative:bool}
    | ClauseOr of {node:'node,left:'tree,right:'tree}
  datatype 'node node_view = NodeAtom | NodeConstant
    | NodeApplication of 'node * 'node
  type ('node,'tree,'edge,'dependency) operations =
    {tick:unit -> unit,
     pay:IntInf.int -> unit,future:IntInf.int -> unit,
     profile:Term.term -> profile,type_weight:Type.hol_type -> IntInf.int,
     template:IntInf.int,metadata_template:SmtReplayResourcePolicy.limit,
     ceiling:IntInf.int,hypothesis:Term.term -> bool,error:string -> exn,
     tree_view:'tree -> ('node,'tree) tree_view,
     node_view:'node -> 'node node_view,same_node:'node * 'node -> bool,
     named:'node -> Term.term,constant:Term.term -> 'node -> bool,
     operator:Term.term -> int -> 'node -> 'node list,
     theorem:'edge -> Thm.thm,definition:'node -> 'edge,
     dependency:'edge -> 'dependency}
  type 'dependency plan
  val prepare : ('node,'tree,'edge,'dependency) operations ->
    {premises:{tree:'tree,edge:'edge} list,target:'tree,
     target_expanded:'tree option} -> 'dependency plan
  val execute :
    {check_type:Type.hol_type -> unit,error:string -> exn}
    -> 'dependency plan -> {theorem:Thm.thm,dependencies:'dependency list}
  type 'node literal = {atom:'node,negative:bool}
  type ('node,'tree,'occurrence) discovery_operations =
    {node:'node -> unit,is_constant:Term.term -> 'node -> bool,
     operands:Term.term -> int -> 'node -> 'node list option,
     need_constructor:'node -> unit,same_node:'node * 'node -> bool,
     occurrence_node:'occurrence -> 'node,root:'tree -> 'node,
     clause_false:'node -> 'tree,
     clause_literal:{node:'node,atom:'node,negative:bool} -> 'tree,
     clause_or:{node:'node,left:'tree,right:'tree} -> 'tree,
     memo_semantic:'node -> (unit -> 'tree) -> 'tree,error:string -> exn}
  val discover : ('node,'tree,'occurrence) discovery_operations ->
    {recorded:'occurrence list -> 'node -> 'tree * 'node literal list,
     semantic:'node -> 'tree}
end
