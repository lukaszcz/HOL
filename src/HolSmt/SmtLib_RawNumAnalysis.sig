(* Expected-type analysis for HOL num terms at the outbound query boundary. *)
signature SmtLib_RawNumAnalysis =
sig
  datatype expectation = Unspecified | OpaqueNum | IntBacked

  type z3_context =
    {dest_let : Term.term -> (Term.term * Term.term) list * Term.term,
     datatype_case_head : Term.term -> bool,
     constructed_bag_read : Term.term -> bool,
     mark_int_case : Term.term -> unit}

  val collect_terms :
    {is_bag : Term.term -> bool,
     is_integer_coercion : Term.term -> bool,
     is_num_head : Term.term -> bool,
     is_bag_card_head : Term.term -> bool} ->
    z3_context option -> expectation -> Term.term list -> Term.term Redblackset.set
end
