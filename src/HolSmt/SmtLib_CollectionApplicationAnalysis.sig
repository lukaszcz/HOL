(* Collection-argument analysis shared by term and graph query carriers. *)
signature SmtLib_CollectionApplicationAnalysis =
sig
  (* The caller preserves its existing equality, syntax and free-variable
     meaning. Graph clients supply typed constructor views and scoped FV
     metadata; they must not classify an unopened binder as a nonbinder.
     No operation returns a raw representative on behalf of this module. *)
  type 'term operations =
    {same : 'term * 'term -> bool,
     type_of : 'term -> Type.hol_type,
     is_variable : 'term -> bool,
     is_constant : 'term -> bool,
     declared_const_arity : 'term -> int,
     strip_comb : 'term -> 'term * 'term list,
     dest_comb : 'term -> 'term * 'term,
     is_abstraction : 'term -> bool,
     dest_abs : 'term -> 'term * 'term,
     dest_cond : 'term -> ('term * 'term * 'term) option}
  val computed_applications_with : 'term operations -> ('term -> bool) ->
    'term list -> ('term * int * 'term) list
  val has_mixed_argument_with : 'term operations -> ('key * 'key -> order) ->
    ('term -> 'key) -> ('term * 'term -> bool) -> ('term -> bool) ->
    'term list -> bool
  val has_bound_application_with : 'term operations ->
    {check_marked_results : bool} -> ('term -> bool) -> 'term list -> bool

  datatype collection_kind = Set | Bag
  type 'term contextual_signatures
  val empty_contextual_signatures :
    ('term * 'term -> order) -> 'term contextual_signatures
  val contextual_argument :
    'term contextual_signatures -> 'term -> int -> 'term option
  val contextual_result :
    'term contextual_signatures -> 'term -> int -> 'term option
  val contextual_limits :
    'term contextual_signatures -> 'term -> (int * int) option
  val contextual_signatures_with :
    'term operations -> ('term * 'term -> order) ->
    {is_head : 'term -> bool, collection : 'term -> collection_kind option,
     abstraction_children : 'term -> 'term list option,
     skip_term : 'term -> bool} ->
    'term list ->
    {signatures : 'term contextual_signatures, rejects : 'term -> bool,
     other_applications : 'term list -> 'term list}
end
