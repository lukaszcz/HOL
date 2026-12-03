(* Fixed-comparator persistent tables; no generic table conversion. *)
signature ReplayRedblackPrivateWork =
sig
  exception Limit
  (* Only Work couples this adapter to its original private counter.
     No caller-created adapter is accepted by an owned consumer. Creating
     a standalone meter confers no Work ownership or pricing authority. *)
  type scope_meter
  val new_scope_meter : {limit:int,charged:int ref} -> scope_meter
  val scope_meter_charge : scope_meter -> IntInf.int -> unit
  exception StalePlan
  type 'a int_map
  val scope_lookup_int : scope_meter -> 'a int_map * int -> 'a option
  type string_set
  type 'a int_lookup
  type string_lookup
  type 'a int_insertion
  type string_insertion
  type 'a int_batch
  val peek_int : 'a int_map * int -> 'a option
  val member_string : string_set * string -> bool
  val put_int : 'a int_map * int * 'a -> 'a int_map
  val add_string : string_set * string -> string_set
  val list_int : 'a int_map -> (int * 'a) list
  val finish_int_batch : 'a int_map * 'a int_batch * 'a list -> 'a int_map
  val empty_int : unit -> 'a int_map
  val empty_string : unit -> string_set
  val same_int : 'a int_map * 'a int_map -> bool
  val int_lookup_value : 'a int_map * 'a int_lookup -> 'a option
  val string_lookup_value : string_set * string_lookup -> bool
  val finish_int : 'a int_map * 'a int_insertion * 'a -> 'a int_map
  val finish_string : string_set * string_insertion -> string_set
  type 'a int_batch_listing
  (* Traversal of the SAME retained symbolic batch root before payload mint.
     ONLY this finish binds the listing to the exact returned table object.
     An independently finished batch leaves the listing unbound. *)
  val list_int_batch_plan : 'a int_batch * IntInf.int -> 'a int_batch_listing
  val finish_int_batch_with_listing :
    'a int_map * 'a int_batch_listing * 'a list -> 'a int_map
  val finish_batch_list_int :
    'a int_map * 'a int_batch_listing -> (int * 'a) list

  (* Already-paid planners, for either integer or policy scope meters.
     Every ledger debit (including setup) charges the original meter before
     its effects. Limit retains all earlier successful debits, even when no
     plan is returned. Successful meter delta equals the ordinary plan cost.
     Costs INCLUDE reservations for future finish work, not just work already
     performed. Abandonment/stale finish never refunds these reservations.
     Read costs and finish using the ordinary methods above WITHOUT charging
     the plan cost again; the one-shot/base-identity rules are unchanged.
     Batch listing pays only its own cost, NOT its underlying batch cost;
     use scope_plan_insert_int_batch to pay for that batch separately. *)
  val scope_plan_lookup_int :
    scope_meter -> 'a int_map * int -> 'a int_lookup
  val scope_plan_lookup_string :
    scope_meter -> string_set * string -> string_lookup
  val scope_plan_insert_int :
    scope_meter -> 'a int_map * int -> 'a int_insertion
  val scope_plan_insert_string :
    scope_meter -> string_set * string -> string_insertion
  val scope_plan_insert_int_batch :
    scope_meter -> 'a int_map * int list -> 'a int_batch
  val scope_plan_list_int_batch :
    scope_meter -> 'a int_batch -> 'a int_batch_listing

  val new_scope_meter_with_policy :
    {limit:SmtReplayResourcePolicy.limit,charged:IntInf.int ref} -> scope_meter
  val scope_meter_charged_policy : scope_meter -> IntInf.int

  (* Real same-counter snapshot AFTER this query's successful debit.
     Ordinary integer ScopeMeter is unsupported and raises Domain. *)
  val scope_meter_remaining_with_policy :
    scope_meter -> SmtReplayResourcePolicy.limit



  (* Fixed G interning vocabulary; no caller comparator or fee. *)
  datatype graph_key =
      GraphTypeVariable of string
    | GraphTypeOperator of KernelSig.kernelid * int list
    | GraphVariable of int * int * string * int
    | GraphConstant of KernelSig.kernelid * int
    | GraphApplication of int * int * int
  type 'a graph_key_map
  val scope_compare_graph_key : scope_meter -> graph_key * graph_key -> order
  val scope_empty_graph_key : scope_meter -> 'a graph_key_map
  val scope_graph_key_count : scope_meter -> 'a graph_key_map -> int
  val scope_lookup_graph_key :
    scope_meter -> 'a graph_key_map * graph_key -> 'a option
  val scope_put_graph_key :
    scope_meter -> 'a graph_key_map * graph_key * 'a -> 'a graph_key_map


  (* Direct original-meter admission before inspecting either input root.
     Only two empty count0/E roots accepted; other roots raise StalePlan
     after the nonrefundable local64. No planning ledger or callback. *)


  (* Original-meter local64 before tuple/root inspection. Empty count0/E
     only; nonempty raises StalePlan after payment. No string/name effect. *)
  val scope_int_singleton_from_empty : scope_meter ->
    'a int_map * int * 'a -> 'a int_map

  (* Direct same-meter persistent insertion/lookup, including populated
     roots. Each fixed view/comparison/allocation follows its real debit;
     a refused insertion leaves the supplied root unchanged. *)
  val scope_put_int : scope_meter -> 'a int_map * int * 'a -> 'a int_map
  val scope_add_string : scope_meter -> string_set * string -> string_set
  val scope_member_string : scope_meter -> string_set * string -> bool
end
