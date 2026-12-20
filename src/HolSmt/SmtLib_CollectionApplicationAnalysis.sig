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
     free_variables : 'term -> 'term list}
  val computed_applications_with : 'term operations -> ('term -> bool) ->
    'term list -> ('term * int * 'term) list
  val has_mixed_argument_with : 'term operations -> ('key * 'key -> order) ->
    ('term -> 'key) -> ('term -> bool) -> 'term list -> bool
  val has_bound_application_with : 'term operations ->
    {check_marked_results : bool} -> ('term -> bool) -> 'term list -> bool
end
