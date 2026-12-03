(* Compact named syntax, not original Source or realization authority. *)
signature SmtReplayNamedContext =
sig
  datatype boundary = Empty | Leaf of int | Split of boundary * boundary
  val make_tree : int -> int -> boundary
  val tree_term : Term.term vector -> boundary -> Term.term
  val project : boundary -> Thm.thm -> Thm.thm list
  val tree_proof : Thm.thm vector -> boundary -> Thm.thm

  datatype 'node view = Atom | Constant of Term.term
    | Application of 'node * 'node
  val constructor_rhs : ('node -> Term.term) -> 'node view ->
    Term.term option
  datatype 'node primitive = ReflexiveName of 'node
    | Symmetry | Transitivity | Congruence | EqualityMP
    | ApplyNamedArgument of 'node | ImplicationMP
  (* Exact closed recipe inventory. Arity is checked before any rule call.
     The caller admits all compact operands and the prospective result.
     This worker grants no ownership, hypotheses or native admission. *)
  val primitive_using : (unit -> exn) -> ('node -> Term.term) ->
    'node primitive -> Thm.thm list -> Thm.thm
  type profile =
    {raw:IntInf.int,inc:IntInf.int,ann:IntInf.int,ty:IntInf.int}
  datatype shape = HeldSyntax of Term.term
    | EqualitySyntax of shape * shape | ApplicationSyntax of shape * shape
  (* Same native compact policy programme as the graph specialization.
     Supplied membership is syntax ownership only; the upper consumer
     retains the actual Work/native-contract association. *)
  type admission =
    {pay:IntInf.int -> unit,member:Term.term -> bool,
     template_limit:int,type_work_limit:int,error:string -> exn}
  type fixed_admission =
    {pay:IntInf.int -> unit,
     template_limit:int,type_work_limit:int,error:string -> exn}
  val type_weight : admission -> Type.hol_type -> IntInf.int
  val type_weight_using : (IntInf.int -> unit) -> (string -> exn) ->
    IntInf.int -> Type.hol_type -> IntInf.int
  val inspector : admission -> {profile:Term.term -> profile}
  (* Syntax metadata only. Each genuine owner keeps its store private.
     A cache grants no native allowance, theorem, Source or scoped port. *)
  type profile_store
  val empty_profile_store_using : (IntInf.int -> unit) -> profile_store
  (* Owner-prepaid O(1) release only: no debit or callback. *)
  val clear_profile_store : profile_store -> unit
  val inspector_with_store : admission -> profile_store ->
    {profile:Term.term -> profile}
  (* SAME prospective fixed programme over syntax-only proof views.
     Result is DATA; it cannot enter the opaque edge constructor. Actual
     derive still reads genuine checked Thm.concl/Thm.hyp and runs the same
     native worker. Direct readers add no operation/context record. *)
  (* The actual metadata scans still use admission.pay. Only the final
     prospective native portfolio goes to quote. A syntax-only forecast
     is DATA, never an edge, native admission, or caller spending credit.
     The existing observed wrappers pass admission.pay unchanged. *)
  val prepare_fixed_quoted : (IntInf.int -> unit) ->
    ('proof -> Term.term) -> ('proof -> Term.term list) -> fixed_admission ->
    (Term.term -> profile) -> ('node -> Term.term) ->
    'node primitive -> 'proof list ->
    {proofs:'proof list,shape:shape,hypotheses:Term.term list}
  val prepare_fixed_observed : ('proof -> Term.term) ->
    ('proof -> Term.term list) -> fixed_admission ->
    (Term.term -> profile) -> ('node -> Term.term) ->
    'node primitive -> 'proof list ->
    {proofs:'proof list,shape:shape,hypotheses:Term.term list}
  val matches : shape -> Term.term -> bool
  (* Shared binder-free expression walker. Observe actual visits and
     construction setup, use genuine profile/Type callbacks, then
     bound/quote the complete native portfolio BEFORE realize_shape.
     A caller-provided shape/observer grants no native or proof authority. *)
  val describe_shape : (shape -> unit) -> (Term.term -> profile) ->
    (Type.hol_type -> IntInf.int) ->
    (Type.hol_type -> Type.hol_type -> bool) ->
    shape -> profile * Type.hol_type
  val realize_shape : (shape -> unit) -> shape -> Term.term
  datatype boolean_rule = PolicyImplicationMP | PolicyConjunction
    | PolicyConjunctLeft | PolicyConjunctRight
  datatype boolean_shape = PBHeld of Term.term
    | PBConjunction of boolean_shape * boolean_shape
  val boolean_syntax : (boolean_shape -> unit) -> boolean_shape -> shape
  val prepare_boolean_quoted : (IntInf.int -> unit) ->
    ('proof -> Term.term) -> ('proof -> Term.term list) -> fixed_admission ->
    (Term.term -> profile) ->
    boolean_rule -> 'proof list ->
    {shape:boolean_shape,hypotheses:Term.term list}
  val prepare_boolean_observed : ('proof -> Term.term) ->
    ('proof -> Term.term list) -> fixed_admission ->
    (Term.term -> profile) ->
    boolean_rule -> 'proof list ->
    {shape:boolean_shape,hypotheses:Term.term list}
  val boolean_using : (unit -> exn) ->
    boolean_rule -> Thm.thm list -> Thm.thm

  type ('node,'proof) equality_operations =
    {key:'node -> int,same:'node * 'node -> bool,
     application:'node -> ('node * 'node) option,
     reflexive:'node -> 'proof,symmetry:'proof -> 'proof,
     transitivity:'proof -> 'proof -> 'proof,
     congruence:'proof * 'proof -> 'proof,definition:'node -> 'proof,
     error:string -> exn}
  val equality_programme : ('node,'proof) equality_operations ->
    {rule:string,left:'node,right:'node,
     premises:(('node * 'node) * 'proof) list} -> 'proof

  datatype named_inst_shape = NamedInstVariable of string * Type.hol_type
    | NamedInstConstant of Term.term * Type.hol_type
    | NamedInstApplication of named_inst_shape * named_inst_shape
  type named_inst_admission =
    {pay:IntInf.int -> unit,type_weight:Type.hol_type -> IntInf.int,
     member:Term.term -> bool,template_limit:int,type_work_limit:int,
     error:string -> string -> exn}
  val prepare_named_inst : named_inst_admission ->
    {substitution:(Term.term,Term.term) Lib.subst,theorem:Thm.thm} ->
    {shape:named_inst_shape,oracles:string list}
end
