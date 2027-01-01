open HolKernel testutils searchHeap

(* The tests call Tactical.VALID without a context; this shim supplies the
   current one. *)
fun test_valid tactic goal =
  Tactical.VALID tactic goal (Context.snapshot())

(* A node the tests build outside a tactic, where no variable is fixed. *)
fun create_node spec = clasetGoal.create (Context.snapshot ()) spec

fun test (name, check) =
  (tprint name;
   if check () then OK () else die "failed")

(* Rule additions under one spec, as the tests below build clasets. *)
val add_sintros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = true, prio = NONE}
val add_intros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = false, prio = NONE}
val add_elims =
  clasetLib.add_rules {kind = clasetRules.Elim, safe = false, prio = NONE}
val add_sdests =
  clasetLib.add_rules {kind = clasetRules.Dest, safe = true, prio = NONE}

fun the_store (SOME store) = store
  | the_store NONE = raise Fail "unexpected metavariable binding failure"

fun the_singleton [value] = value
  | the_singleton _ = raise Fail "expected one value"

fun int_compare (x : int, y : int) =
  if x < y then LESS else if x > y then GREATER else EQUAL

fun from_list compare values =
  List.foldl (fn (x, heap) => add x heap) (empty compare) values

fun key_compare ((key1, _) : int * string, (key2, _)) =
  int_compare (key1, key2)

val duplicate_heap =
  from_list key_compare [(2, "c"), (1, "a"), (3, "d"), (1, "b")]

val _ =
  test
    ("delete_min_class removes every entry with the minimal key",
     fn () =>
       let
         val ((key, _), rest) = delete_min_class duplicate_heap
         val (second, final) = delete_min_class rest
       in
         key = 1 andalso second = (2, "c") andalso not (is_empty final)
       end)

fun raises_empty f =
  (f (); false) handle Empty => true | _ => false

val _ =
  test
    ("delete_min_class fails on an empty heap",
     fn () =>
       let
         val heap : int heap = empty int_compare
       in
         raises_empty (fn () => ignore (delete_min_class heap))
       end)

val bool_ty = Type.bool
val fixed = Term.mk_var ("fixed", bool_ty)

val _ =
  test
    ("classical conversions reduce mixed redexes beside a rigid projection",
     fn () =>
       let
         val input =
           ``(((\x:'a. x) (FST (a:'a,b:'b))) IN
              (\y. R y (SND (a,b)))) /\ FST (p:bool # 'b)``
         val reduced = ``R (a:'a) (b:'b) /\ FST (p:bool # 'b)``
         val applied =
           ``R (FST (a:'a,b:'b)) (SND (a,b)) /\ FST (p:bool # 'b)``
         val eta = ``\x:'a. P x : bool``
         fun converts conv tm target =
           let
             val result = conv tm
             val (left, right) = boolSyntax.dest_eq (concl result)
           in
             null (hyp result) andalso aconv left tm andalso aconv right target
           end
       in
         converts clasetNorm.reduce_conv input reduced andalso
         converts clasetNorm.goal_reduce_conv input reduced andalso
         converts clasetNorm.applied_conv input applied andalso
         converts clasetNorm.reduce_conv eta ``P:'a -> bool`` andalso
         converts clasetNorm.goal_reduce_conv eta eta
       end)

fun beta_eta_term tm =
  #2
    (boolSyntax.dest_eq
      (concl
        (Conv.QCONV
          (Conv.REDEPTH_CONV
            (Conv.ORELSEC (BETA_CONV, Drule.ETA_CONV))) tm)))

val _ =
  test
    ("metavariable create bind and walk round-trip",
     fn () =>
       let
         val (m, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
       in
         clasetMeta.is_meta m andalso
         length (clasetMeta.metas_of store0 (boolSyntax.mk_eq (m, m))) = 1
         andalso
         case clasetMeta.bind (m, fixed) store0 of
           NONE => false
         | SOME store1 =>
             Term.aconv (clasetMeta.walk store1 m) fixed andalso
             Term.aconv (clasetMeta.norm store1 m) fixed
       end)

(* A metavariable created at a type that is still a type metavariable has
   two spellings once that type metavariable is bound: the one it was
   created with, which [bindings] keeps reporting, and the refined one a
   normalized term carries.  Whoever keys a set or a lookup on metavariable
   identity must see those as one metavariable. *)
val _ =
  test
    ("metavariable identity ignores a type binding respelling",
     fn () =>
       let
         val (tymeta, store0) = clasetMeta.new_tymeta clasetMeta.empty
         val (m, store1) =
           clasetMeta.new_meta {allow = [], ty = tymeta} store0
         val (other, store2) =
           clasetMeta.new_meta {allow = [], ty = tymeta} store1
         val store3 =
           the_store (clasetMeta.bind_ty (tymeta, bool_ty) store2)
         val predicate =
           Term.mk_var ("respelling_predicate", tymeta --> bool_ty)
         val respelt =
           case
             clasetMeta.metas_of store3 (Term.mk_comb (predicate, m))
           of
               [only] => only
             | _ => fixed
       in
         Term.compare (m, respelt) <> EQUAL andalso
         clasetMeta.meta_compare (m, respelt) = EQUAL andalso
         clasetMeta.meta_compare (m, other) <> EQUAL andalso
         clasetMeta.meta_compare (fixed, fixed) = EQUAL andalso
         clasetMeta.meta_compare (m, fixed) = LESS andalso
         clasetMeta.meta_compare (fixed, m) = GREATER
       end)

val _ =
  test
    ("binding existence filters newly bound terms and types",
     fn () =>
       let
         val (old_meta, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val store1 = the_store (clasetMeta.bind (old_meta, fixed) store0)
         val (meta, store2) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store1
         val (tymeta, store3) = clasetMeta.new_tymeta store2
         val store4 = the_store (clasetMeta.bind (meta, fixed) store3)
         val store5 = the_store (clasetMeta.bind_ty (tymeta, bool_ty) store4)
         val test_delta = fn (term, ty) =>
           clasetMeta.exists_new_binding {term = term, ty = ty} store3 store5
       in
         test_delta (clasetMeta.same_meta meta, fn _ => false) andalso
         test_delta (fn _ => false, clasetMeta.same_tymeta tymeta) andalso
         not (test_delta (clasetMeta.same_meta old_meta, fn _ => false))
       end)

val _ =
  test
    ("normalization follows bindings and contracts beta and eta",
     fn () =>
       let
         val fun_ty = bool_ty --> bool_ty
         val x = Term.mk_var ("x", bool_ty)
         val f = Term.mk_var ("f", fun_ty)
         val identity = Term.mk_abs (x, x)
         val (m, store0) =
           clasetMeta.new_meta {allow = [], ty = fun_ty}
             clasetMeta.empty
         val store1 = the_store (clasetMeta.bind (m, identity) store0)
         val beta_term = Term.mk_comb (m, boolSyntax.T)
         val eta_term = Term.mk_abs (x, Term.mk_comb (f, x))
       in
         Term.aconv (clasetMeta.norm store1 beta_term) boolSyntax.T
         andalso Term.aconv (clasetMeta.norm store1 eta_term) f
       end)

val _ =
  test
    ("term walks ignore unrelated historical type bindings",
     fn () =>
       let
         fun add_types 0 store = store
           | add_types remaining store =
               let
                 val (tymeta, store1) = clasetMeta.new_tymeta store
                 val store2 =
                   the_store (clasetMeta.bind_ty (tymeta, bool_ty) store1)
               in
                 add_types (remaining - 1) store2
               end
         val store = add_types 5000 clasetMeta.empty
         fun walk 0 = true
           | walk remaining =
               Term.aconv
                 (clasetMeta.walk store boolSyntax.T) boolSyntax.T andalso
               walk (remaining - 1)
       in
         autoTestTimeout.apply (Time.fromSeconds 3) walk 20000
         handle autoTestTimeout.TIMEOUT _ => false
       end)

val _ =
  test
    ("bind rejects occurs-check and allow-set violations",
     fn () =>
       let
         val eigen = Term.mk_var ("eigen", bool_ty)
         val generated_eigen = Term.genvar bool_ty
         val (blocked, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (permitted, store1) =
           clasetMeta.new_meta {allow = [eigen], ty = bool_ty} store0
         val (indirect, store2) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store1
         val store3 =
           the_store (clasetMeta.bind (indirect, permitted) store2)
         val cyclic =
           the_store (clasetMeta.bind (indirect, blocked) store2)
         val eigen_alias =
           the_store (clasetMeta.bind (permitted, eigen) store2)
         val registered =
           the_store
             (clasetMeta.register_eigen generated_eigen store0)
       in
         not (Option.isSome (clasetMeta.bind (blocked, blocked) store0))
         andalso
         Option.isSome
           (clasetMeta.bind (blocked, generated_eigen) store0)
         andalso
         not (Option.isSome
           (clasetMeta.bind (blocked, generated_eigen) registered))
         andalso
         not (Option.isSome (clasetMeta.bind (blocked, eigen) store1))
         andalso
         not (Option.isSome (clasetMeta.bind (blocked, indirect) cyclic))
         andalso
         not (Option.isSome (clasetMeta.bind (blocked, permitted) eigen_alias))
         andalso
         Option.isSome (clasetMeta.bind (blocked, fixed) store0)
         andalso
         Option.isSome (clasetMeta.bind (permitted, eigen) store1)
         andalso
         not (Option.isSome (clasetMeta.bind (permitted, eigen) store3))
       end)

(* A store keeps the terms it has written out and hands them on.  Each is
   asked for in one store, and then in stores that bind its unknowns in
   other ways, of which none may see what another has made of it. *)
val _ =
  test
    ("a store does not see what one made from it has written out",
     fn () =>
       let
         val num_ty = numSyntax.num
         fun meta store =
           clasetMeta.new_meta {allow = [], ty = num_ty} store
         fun bound (binding, store) =
           the_store (clasetMeta.bind binding store)
         fun pair (left, right) = numSyntax.mk_plus (left, right)
         val num = numSyntax.term_of_int
         val (m1, store) = meta clasetMeta.empty
         val (m2, store) = meta store
         val (m3, store) = meta store
         val (m4, store) = meta store
         fun gives store term expected =
           aconv (clasetMeta.instantiate store term) expected andalso
           clasetMeta.occurs_unbound store term =
             List.exists clasetMeta.is_meta (free_vars expected)
         (* [m2] stands once in the value of [m1], and [m4] twice in that of
            [m3], so the one is written on and the other written anew. *)
         val base =
           bound ((m3, pair (m4, m4)), bound ((m1, pair (m2, num 1)), store))
         fun at_base () =
           gives base m1 (pair (m2, num 1)) andalso
           gives base m3 (pair (m4, m4))
         fun extended value =
           let
             val deeper = bound ((m2, m3), base)
             val held = pair (m4, m4)
             val open_still =
               gives deeper m1 (pair (held, num 1)) andalso
               gives deeper m3 held
             val closed = bound ((m4, value), deeper)
             val written = pair (value, value)
           in
             open_still andalso gives closed m1 (pair (written, num 1))
             andalso gives closed m3 written andalso
             gives deeper m1 (pair (held, num 1))
           end
       in
         at_base () andalso extended (num 5) andalso extended (num 6)
         andalso at_base ()
       end)

(* The type of an unknown written out before is still refined. *)
val _ =
  test
    ("a term written out follows a type bound later, and then its unknown",
     fn () =>
       let
         val (ty, store) = clasetMeta.new_tymeta clasetMeta.empty
         val (m1, store) = clasetMeta.new_meta {allow = [], ty = ty} store
         val (m2, store) = clasetMeta.new_meta {allow = [], ty = ty} store
         val store = the_store (clasetMeta.bind (m1, m2) store)
         fun type_in store = Term.type_of (clasetMeta.instantiate store m1)
         val initial_type = type_in store
         val typed =
           the_store (clasetMeta.bind_ty (ty, numSyntax.num) store)
         (* The unknown read under its first type is the one bound now. *)
         fun gives_five typed =
           let
             val five = numSyntax.term_of_int 5
             val closed =
               the_store
                 (clasetMeta.bind (clasetMeta.norm typed m2, five) typed)
           in
             aconv (clasetMeta.instantiate closed m1) five andalso
             aconv (clasetMeta.norm closed m1) five andalso
             not (clasetMeta.occurs_unbound closed m1)
           end
       in
         initial_type = ty andalso type_in typed = numSyntax.num andalso
         gives_five typed andalso type_in store = ty
       end)

(* [bind] checks only some of the bindings again.  In each case but the
   last two, a value brings in a parameter that an unknown bound earlier
   may not hold, through the bindings between them. *)
val _ =
  test
    ("bind keeps a parameter out of every binding that reaches it",
     fn () =>
       let
         val (e1, e2) =
           (Term.mk_var ("chain_eigen1", bool_ty),
            Term.mk_var ("chain_eigen2", bool_ty))
         fun meta allow store =
           clasetMeta.new_meta {allow = allow, ty = bool_ty} store
         fun bound (binding, store) =
           the_store (clasetMeta.bind binding store)
         fun rejects binding store =
           not (Option.isSome (clasetMeta.bind binding store))
         val negate = boolSyntax.mk_neg
         val (m1, store0) = meta [e1] clasetMeta.empty
         val (m2, store1) = meta [e1, e2] store0
         val (m3, store2) = meta [e1, e2] store1
         val two = bound ((m1, m2), store2)
         val three = bound ((m2, m3), two)
         val inner_first = bound ((m1, m2), bound ((m2, m3), store2))
         val (m4, later) = meta [e1, e2] three
         val newest = bound ((m3, negate m4), later)
         val (f, function_store) =
           clasetMeta.new_meta
             {allow = [], ty = Type.--> (bool_ty, bool_ty)} store2
         val applied = bound ((m1, Term.mk_comb (f, m2)), function_store)
         val variable = Term.mk_var ("chain_variable", bool_ty)
         fun function body = (f, Term.mk_abs (variable, body))
         val used = bound (function (negate variable), applied)
         val dropped = bound (function boolSyntax.T, applied)
       in
         List.all
           (fn (last, store) =>
             rejects (last, e2) store andalso
             rejects (last, boolSyntax.mk_conj (e1, e2)) store andalso
             Option.isSome (clasetMeta.bind (last, e1) store))
           [(m2, two), (m3, three), (m3, inner_first), (m4, newest),
            (m2, used)] andalso
         (* An older store does not hold the chain. *)
         Option.isSome (clasetMeta.bind (m2, e2) store2) andalso
         rejects (m1, m2) (bound ((m2, e2), store2)) andalso
         (* Normalized, the first value does not hold the parameter. *)
         Option.isSome (clasetMeta.bind (m2, e2) dropped)
       end)

val _ =
  test
    ("eigen lookup follows type bindings within a matching name",
     fn () =>
       let
         val (ty, store) = clasetMeta.new_tymeta clasetMeta.empty
         val name = "eigen_type_binding"
         val eigen = Term.mk_var (name, ty)
         val concrete = Term.mk_var (name, bool_ty)
         val registered = the_store (clasetMeta.register_eigen eigen store)
         val bound = the_store (clasetMeta.bind_ty (ty, bool_ty) registered)
       in
         not (clasetMeta.is_eigen registered concrete) andalso
         clasetMeta.is_eigen bound concrete andalso
         not (clasetMeta.is_eigen bound boolSyntax.T)
       end)

val _ =
  test
    ("stores are persistent",
     fn () =>
       let
         val (m, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val store1 = the_store (clasetMeta.bind (m, fixed) store0)
       in
         Term.aconv (clasetMeta.walk store0 m) m andalso
         Term.aconv (clasetMeta.walk store1 m) fixed
       end)

val _ =
  test
    ("absorb merges all store tables and preserves eigen allow-sets",
     fn () =>
       let
         val left_eigen =
           Term.mk_var ("absorb_left_eigen", bool_ty)
         val right_eigen =
           Term.mk_var ("absorb_right_eigen", bool_ty)
         val predicate =
           Term.mk_var ("absorb_left_eigen", bool_ty --> bool_ty)
         val applied = Term.mk_comb (predicate, boolSyntax.T)
         val (base_meta, base0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (base_tymeta, base) = clasetMeta.new_tymeta base0

         val (left_probe, left0) =
           clasetMeta.new_meta {allow = [left_eigen], ty = bool_ty}
             base
         val (left_bound, left1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} left0
         val left2 =
           the_store (clasetMeta.bind (left_bound, boolSyntax.T) left1)
         val (left_tymeta, left3) = clasetMeta.new_tymeta left2
         val left =
           the_store (clasetMeta.bind_ty (left_tymeta, bool_ty) left3)

         val (right_probe, right0) =
           clasetMeta.new_meta
             {allow = [right_eigen, predicate], ty = bool_ty} base
         val (right_bound, right1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} right0
         val right2 =
           the_store
             (clasetMeta.bind (right_bound, boolSyntax.F) right1)
         val (right_tymeta, right3) = clasetMeta.new_tymeta right2
         val right =
           the_store
             (clasetMeta.bind_ty (right_tymeta, Type.ind) right3)

         val merged =
           clasetMeta.absorb {base = base, extensions = [left, right]}
       in
         length (clasetMeta.metas_of merged base_meta) = 1 andalso
         Option.isSome
           (clasetMeta.bind_ty (base_tymeta, bool_ty) merged) andalso
         clasetMeta.is_eigen merged left_eigen andalso
         clasetMeta.is_eigen merged right_eigen andalso
         clasetMeta.is_eigen merged predicate andalso
         Option.isSome (clasetMeta.bind (right_probe, applied) merged) andalso
         not (Option.isSome (clasetMeta.bind (left_probe, applied) merged))
         andalso
         Option.isSome (clasetMeta.bind (left_probe, left_eigen) merged)
         andalso
         not (Option.isSome
           (clasetMeta.bind (left_probe, right_eigen) merged)) andalso
         Option.isSome
           (clasetMeta.bind (right_probe, right_eigen) merged) andalso
         not (Option.isSome
           (clasetMeta.bind (right_probe, left_eigen) merged)) andalso
         Term.aconv (clasetMeta.walk merged left_bound) boolSyntax.T
         andalso
         Term.aconv (clasetMeta.walk merged right_bound) boolSyntax.F
         andalso clasetMeta.norm_type merged left_tymeta = bool_ty
         andalso clasetMeta.norm_type merged right_tymeta = Type.ind
       end)

val _ =
  test
    ("absorb reports conflicting store entries",
     fn () =>
       let
         val (m, base) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val left = the_store (clasetMeta.bind (m, boolSyntax.T) base)
         val right = the_store (clasetMeta.bind (m, boolSyntax.F) base)
       in
         (ignore
            (clasetMeta.absorb
              {base = base, extensions = [left, right]});
          false)
         handle HOL_ERR error =>
           String.isSubstring "conflicting term binding entry"
             (Feedback.message_of error)
       end)

val _ =
  test
    ("stores reject forged and foreign metavariables",
     fn () =>
       let
         val (m, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (foreign, _) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (name, _) = Term.dest_var m
         val forged = Term.mk_var (name, Type.ind)
         val (tymeta, store1) = clasetMeta.new_tymeta store0
         val (foreign_ty, _) = clasetMeta.new_tymeta clasetMeta.empty
       in
         not (Option.isSome
           (clasetMeta.bind (forged, Term.genvar Type.ind) store0))
         andalso
         not (Option.isSome (clasetMeta.bind (m, foreign) store0))
         andalso
         not (Option.isSome
           (clasetMeta.bind_ty (tymeta, tymeta) store1))
         andalso
         not (Option.isSome
           (clasetMeta.bind_ty (tymeta, foreign_ty) store1))
       end)

val _ =
  test
    ("ground is deterministic and grounds types before terms",
     fn () =>
       let
         val (tymeta, store0) = clasetMeta.new_tymeta clasetMeta.empty
         val (m, store1) =
           clasetMeta.new_meta {allow = [], ty = tymeta} store0
         val theorem = ASSUME (boolSyntax.mk_eq (m, m))
         fun grounded () =
           concl (clasetMeta.instantiate_thm (clasetMeta.ground store1)
                    theorem)
         val arb = boolSyntax.mk_arb bool_ty
       in
         Term.aconv (grounded ()) (grounded ()) andalso
         Term.aconv (grounded ()) (boolSyntax.mk_eq (arb, arb))
       end)

val _ =
  test
    ("instantiate_thm follows chained bindings into a kernel theorem",
     fn () =>
       let
         val (tymeta1, store0) = clasetMeta.new_tymeta clasetMeta.empty
         val (tymeta2, store1) = clasetMeta.new_tymeta store0
         val (m1, store2) =
           clasetMeta.new_meta {allow = [], ty = tymeta1} store1
         val (m2, store3) =
           clasetMeta.new_meta {allow = [], ty = tymeta1} store2
         val theorem = ASSUME (boolSyntax.mk_eq (m1, m2))
         val store4 =
           the_store (clasetMeta.bind_ty (tymeta1, tymeta2) store3)
         val store5 =
           the_store (clasetMeta.bind_ty (tymeta2, bool_ty) store4)
         val store6 = the_store (clasetMeta.bind (m1, m2) store5)
         val store7 =
           the_store (clasetMeta.bind (m2, boolSyntax.T) store6)
         val instantiated = clasetMeta.instantiate_thm store7 theorem
       in
         Term.aconv (concl instantiated)
           (boolSyntax.mk_eq (boolSyntax.T, boolSyntax.T))
       end)

val _ =
  test
    ("instantiate_thm normalizes a redex exposed by a late lambda binding",
     fn () =>
       let
         val x = Term.mk_var ("late_lambda_x", bool_ty)
         val identity = Term.mk_abs (x, x)
         val function_ty = bool_ty --> bool_ty
         val (dependency, store0) =
           clasetMeta.new_meta {allow = [], ty = function_ty}
             clasetMeta.empty
         val (outer, store1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store0
         val raw_outer = Term.mk_comb (dependency, boolSyntax.T)
         val store2 =
           the_store (clasetMeta.bind (outer, raw_outer) store1)
         val store3 =
           the_store (clasetMeta.bind (dependency, identity) store2)
         val kernel_result =
           clasetMeta.instantiate_thm store3 (ASSUME outer)
       in
         Term.aconv (concl kernel_result) boolSyntax.T andalso
         Term.aconv (clasetMeta.norm store3 outer) boolSyntax.T andalso
         Term.aconv
           (clasetMeta.instantiate store3 outer)
           (Term.mk_comb (identity, boolSyntax.T))
       end)

val _ =
  test
    ("bindings persist semantically normalized beta-dead residues",
     fn () =>
       let
         fun dead argument =
           let
             val ignored =
               Term.mk_var ("beta_dead_ignored", type_of argument)
           in
             Term.mk_comb
               (Term.mk_abs (ignored, boolSyntax.T), argument)
           end
         fun collapsed store target =
           concl (clasetMeta.instantiate_thm store (ASSUME target))
         fun persistent_residue store target =
           case #terms (clasetMeta.bindings store) of
               [(redex, residue)] =>
                 Term.aconv redex target andalso
                 Term.aconv residue boolSyntax.T
             | _ => false
         fun accepts base target raw =
           case clasetMeta.bind (target, raw) base of
               SOME ordinary =>
                 persistent_residue ordinary target andalso
                 Term.aconv
                   (clasetMeta.norm ordinary target) boolSyntax.T andalso
                 Term.aconv (collapsed ordinary target) boolSyntax.T
             | _ => false

         val (self, self_store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (foreign_target, foreign_store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (foreign, _) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val eigen = Term.mk_var ("beta_dead_eigen", bool_ty)
         val (eigen_target, eigen_store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val eigen_store =
           the_store (clasetMeta.register_eigen eigen eigen_store0)
         val (type_target, type_store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (foreign_tymeta, _) =
           clasetMeta.new_tymeta clasetMeta.empty
         val typed_argument =
           Term.mk_var ("beta_dead_typed", foreign_tymeta)
         val cases =
           [(self_store, self, dead self),
            (foreign_store, foreign_target, dead foreign),
            (eigen_store, eigen_target, dead eigen),
            (type_store, type_target, dead typed_argument)]
       in
         List.all
           (fn (store, target, raw) =>
             not (Term.aconv raw boolSyntax.T) andalso
             accepts store target raw)
           cases
       end)

val _ =
  test
    ("three-meta term bindings expand in both orders without capture",
     fn () =>
       let
         val parameter = Term.mk_var ("capture_x", Type.ind)
         val bound = Term.mk_var ("capture_x", Type.ind)
         val relation =
           Term.mk_var
             ("capture_R", Type.ind --> Type.ind --> bool_ty)
         fun schema dependency =
           boolSyntax.mk_forall
             (bound,
              Term.list_mk_comb (relation, [dependency, bound]))
         val (leaf, store0) =
           clasetMeta.new_meta
             {allow = [parameter], ty = Type.ind}
             clasetMeta.empty
         val (middle, store1) =
           clasetMeta.new_meta
             {allow = [parameter], ty = Type.ind} store0
         val (outer, store2) =
           clasetMeta.new_meta
             {allow = [parameter], ty = bool_ty} store1
         val unresolved = schema middle
         val expected =
           Term.subst
             [{redex = middle, residue = parameter}] unresolved
         val normalized_expected = beta_eta_term expected
         val dependency_first =
           the_store (clasetMeta.bind (leaf, parameter) store2)
         val dependency_first =
           the_store
             (clasetMeta.bind (middle, leaf) dependency_first)
         val dependency_first =
           the_store
             (clasetMeta.bind (outer, unresolved) dependency_first)
         val outer_first =
           the_store (clasetMeta.bind (outer, unresolved) store2)
         val outer_first =
           the_store
             (clasetMeta.bind (middle, leaf) outer_first)
         val outer_first =
           the_store (clasetMeta.bind (leaf, parameter) outer_first)
         val dependency_first_theorem =
           clasetMeta.instantiate_thm dependency_first (ASSUME outer)
         val outer_first_theorem =
           clasetMeta.instantiate_thm outer_first (ASSUME outer)
         val direct =
           clasetMeta.norm outer_first unresolved
         val captured =
           boolSyntax.mk_forall
              (bound,
               Term.list_mk_comb (relation, [bound, bound]))
       in
         Term.aconv (clasetMeta.norm store2 outer) outer andalso
         Term.aconv
           (clasetMeta.norm dependency_first outer)
           normalized_expected andalso
         Term.aconv
           (clasetMeta.norm outer_first outer) normalized_expected andalso
         List.all
           (fn store =>
             Term.aconv (clasetMeta.norm store leaf) parameter andalso
             Term.aconv (clasetMeta.norm store middle) parameter)
           [dependency_first, outer_first] andalso
         Term.aconv
           (concl dependency_first_theorem) normalized_expected andalso
         Term.aconv
           (concl outer_first_theorem) normalized_expected andalso
         Term.aconv direct normalized_expected andalso
         not (Term.aconv captured expected)
       end)

val _ =
  test
    ("term expansion preserves unrelated and unbound dependencies",
     fn () =>
       let
         val parameter = Term.mk_var ("preserve_x", Type.ind)
         val bound = Term.mk_var ("preserve_x", Type.ind)
         val relation =
           Term.mk_var
             ("preserve_R", Type.ind --> Type.ind --> bool_ty)
         val (dependency, store0) =
           clasetMeta.new_meta
             {allow = [parameter], ty = Type.ind}
             clasetMeta.empty
         val (outer, store1) =
           clasetMeta.new_meta
             {allow = [parameter], ty = bool_ty} store0
         val (unrelated, store2) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store1
         val unresolved =
           boolSyntax.mk_forall
             (bound,
              Term.list_mk_comb (relation, [dependency, bound]))
         val store3 =
           the_store (clasetMeta.bind (outer, unresolved) store2)
         val store4 =
           the_store
             (clasetMeta.bind (unrelated, boolSyntax.T) store3)
         val instantiated =
           clasetMeta.instantiate_thm store4 (ASSUME outer)
       in
         Term.aconv
           (clasetMeta.norm store4 outer) (beta_eta_term unresolved)
         andalso
         Term.aconv (concl instantiated) (beta_eta_term unresolved)
         andalso
         Term.aconv
           (clasetMeta.norm store4 boolSyntax.F) boolSyntax.F
       end)

val _ =
  test
    ("shared and duplicated dependencies instantiate exactly",
     fn () =>
       let
         val (leaf, store0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (left, store1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store0
         val (right, store2) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store1
         val (outer, store3) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} store2
         val raw =
           boolSyntax.mk_conj
             (left, boolSyntax.mk_conj (left, right))
         val expected =
           boolSyntax.mk_conj
             (boolSyntax.T,
              boolSyntax.mk_conj (boolSyntax.T, boolSyntax.T))
         val store4 = the_store (clasetMeta.bind (outer, raw) store3)
         val store5 = the_store (clasetMeta.bind (left, leaf) store4)
         val store6 = the_store (clasetMeta.bind (right, leaf) store5)
         val store7 =
           the_store (clasetMeta.bind (leaf, boolSyntax.T) store6)
         val theorem = clasetMeta.instantiate_thm store7 (ASSUME outer)
         fun is_truth meta =
           Term.aconv (clasetMeta.norm store7 meta) boolSyntax.T
       in
         is_truth leaf andalso is_truth left andalso is_truth right andalso
         Term.aconv (clasetMeta.norm store7 outer) expected andalso
         Term.aconv (concl theorem) expected
       end)

val _ =
  test
    ("indirect store cycles are rejected persistently by both bind paths",
     fn () =>
       let
         fun invariant store first second =
           let
             val bindings = clasetMeta.bindings store
             val instantiated =
               concl (clasetMeta.instantiate_thm store (ASSUME first))
           in
             null (#types bindings) andalso
             (case #terms bindings of
                  [(redex, residue)] =>
                    Term.aconv redex first andalso
                    Term.aconv residue second
                | _ => false) andalso
             Term.aconv instantiated second andalso
             Term.aconv (clasetMeta.norm store first) second andalso
             Term.aconv (clasetMeta.norm store second) second
           end
         val (ordinary_a, ordinary0) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             clasetMeta.empty
         val (ordinary_b, ordinary1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} ordinary0
         val ordinary2 =
           the_store
             (clasetMeta.bind (ordinary_a, ordinary_b) ordinary1)
         val ordinary_rejected =
           clasetMeta.bind (ordinary_b, ordinary_a) ordinary2
       in
         not (Option.isSome ordinary_rejected) andalso
         invariant ordinary2 ordinary_a ordinary_b
       end)

val _ =
  test
    ("normalization still reduces and instantiates without term bindings",
     fn () =>
       let
         val (tymeta, store) = clasetMeta.new_tymeta clasetMeta.empty
         val typed = Term.mk_var ("unbound_term", tymeta)
         val store' = the_store (clasetMeta.bind_ty (tymeta, bool_ty) store)
         val x = Term.mk_var ("unbound_term", bool_ty)
         val f = Term.mk_var ("eta_f", bool_ty --> bool_ty)
         val eta = Term.mk_abs (x, Term.mk_comb (f, x))
       in
         Term.aconv (clasetMeta.instantiate store' typed) x andalso
         Term.aconv (clasetMeta.norm store' typed) x andalso
         Term.aconv (clasetMeta.norm clasetMeta.empty eta) f
       end)

val _ =
  test
    ("term expansion instantiates dependency types capture-safely",
     fn () =>
       let
         val (tymeta, store0) =
           clasetMeta.new_tymeta clasetMeta.empty
         val parameter = Term.mk_var ("typed_capture_x", Type.ind)
         val bound = Term.mk_var ("typed_capture_x", tymeta)
         val relation =
           Term.mk_var
             ("typed_capture_R", tymeta --> tymeta --> bool_ty)
         val (dependency, store1) =
           clasetMeta.new_meta
             {allow = [parameter], ty = tymeta} store0
         val (outer, store2) =
           clasetMeta.new_meta
             {allow = [parameter], ty = bool_ty} store1
         val unresolved =
           boolSyntax.mk_forall
             (bound,
              Term.list_mk_comb (relation, [dependency, bound]))
         val store3 =
           the_store (clasetMeta.bind (outer, unresolved) store2)
         val store4 =
           the_store
             (clasetMeta.bind_ty (tymeta, Type.ind) store3)
         val store5 =
           the_store
             (clasetMeta.bind (dependency, parameter) store4)
         val typed_unresolved =
           Term.inst [{redex = tymeta, residue = Type.ind}] unresolved
         val typed_dependency =
           Term.inst [{redex = tymeta, residue = Type.ind}] dependency
         val expected =
           Term.subst
             [{redex = typed_dependency, residue = parameter}]
             typed_unresolved
       in
         Term.aconv
           (clasetMeta.norm store5 outer) (beta_eta_term expected)
       end)

fun unify_with store mode rule_metas pair =
  clasetUnify.unify store
    {mode = mode, rule_metas = rule_metas,
     imitate = clasetUnify.NoImitation} pair

val no_rule_metas = {terms = [], types = []}

fun bool_meta allow store =
  clasetMeta.new_meta {allow = allow, ty = bool_ty} store

fun bool_fun_meta allow store =
  clasetMeta.new_meta {allow = allow, ty = bool_ty --> bool_ty} store

val _ =
  test
    ("unifier handles typed first-order cases and occurs checks",
     fn () =>
       let
         val (m, store0) = bool_meta [] clasetMeta.empty
         val nested_left = boolSyntax.mk_conj (m, boolSyntax.T)
         val nested_right = boolSyntax.mk_conj (boolSyntax.F, boolSyntax.T)
         val bound = Term.mk_var ("bound", bool_ty)
         val lambda_left = Term.mk_abs (bound, m)
         val lambda_right = Term.mk_abs (bound, bound)
       in
         case unify_with store0 clasetUnify.Unify no_rule_metas
           (nested_left, nested_right)
         of
           NONE => false
         | SOME store1 =>
             Term.aconv (clasetMeta.norm store1 m) boolSyntax.F
             andalso
             not (Option.isSome
               (unify_with store0 clasetUnify.Unify no_rule_metas
                 (m, boolSyntax.mk_neg m)))
             andalso
             not (Option.isSome
               (unify_with store0 clasetUnify.Unify no_rule_metas
                 (fixed, boolSyntax.T)))
             andalso
             not (Option.isSome
               (unify_with store0 clasetUnify.Unify no_rule_metas
                 (lambda_left, lambda_right)))
       end)

val _ =
  test
    ("types-only unification is integrated and checks occurs",
     fn () =>
       let
         val (a, store0) = clasetMeta.new_tymeta clasetMeta.empty
         val (m, store1) =
           clasetMeta.new_meta {allow = [], ty = a} store0
       in
         case unify_with store1 clasetUnify.Unify no_rule_metas
           (m, boolSyntax.T)
         of
           NONE => false
         | SOME store2 =>
             Term.aconv (clasetMeta.norm store2 m) boolSyntax.T
             andalso
             Option.isSome
               (clasetUnify.unify_types store0
                 {mode = clasetUnify.Unify,
                  rule_metas = no_rule_metas,
                  imitate = clasetUnify.NoImitation}
                 (a, bool_ty))
             andalso
             not (Option.isSome
               (clasetUnify.unify_types store0
                 {mode = clasetUnify.Unify,
                  rule_metas = no_rule_metas,
                  imitate = clasetUnify.NoImitation}
                 (a, a --> bool_ty)))
       end)

val _ =
  test
    ("pattern unification abstracts distinct eigenvariables",
     fn () =>
       let
         val x = Term.genvar bool_ty
         val y = Term.genvar bool_ty
         val (m, store0) = bool_fun_meta [x, y] clasetMeta.empty
         val lhs = Term.mk_comb (m, x)
         val rhs = boolSyntax.mk_conj (x, y)
         val (n, store1) = bool_fun_meta [x] store0
         val symmetric = Term.mk_comb (n, x)
       in
         case unify_with store1 clasetUnify.Unify no_rule_metas
           (lhs, rhs)
         of
           NONE => false
         | SOME store2 =>
             Term.aconv (clasetMeta.norm store2 lhs) rhs
             andalso
             case unify_with store1 clasetUnify.Unify no_rule_metas
               (boolSyntax.mk_neg x, symmetric)
             of
               NONE => false
             | SOME store3 =>
                 Term.aconv
                   (clasetMeta.norm store3 symmetric)
                   (boolSyntax.mk_neg x)
       end)

val _ =
  test
    ("pattern bindings enforce allow sets and distinct spines",
     fn () =>
       let
         val x = Term.genvar bool_ty
         val y = Term.genvar bool_ty
         val (_, store0) = bool_meta [y] clasetMeta.empty
         val (blocked, store1) = bool_fun_meta [x] store0
         val repeated_ty = bool_ty --> bool_ty --> bool_ty
         val (repeated, store2) =
           clasetMeta.new_meta {allow = [x], ty = repeated_ty} store1
         val repeated_app =
           Term.list_mk_comb (repeated, [x, x])
       in
         not (Option.isSome
           (unify_with store1 clasetUnify.Unify no_rule_metas
             (Term.mk_comb (blocked, x), y)))
         andalso
         not (Option.isSome
           (unify_with store2 clasetUnify.Unify no_rule_metas
             (repeated_app, x)))
       end)

val _ =
  test
    ("patterns handle explicit scope, multiple arguments and fallback",
     fn () =>
       let
         val x = Term.mk_var ("scope_x", bool_ty)
         val y = Term.mk_var ("scope_y", bool_ty)
         val (constant, store0) = bool_fun_meta [] clasetMeta.empty
         val store1 =
           the_store (clasetMeta.register_eigen x store0)
         val constant_app = Term.mk_comb (constant, x)
         val binary_ty = bool_ty --> bool_ty --> bool_ty
         val (binary, store2) =
           clasetMeta.new_meta
             {allow = [x, y], ty = binary_ty} store1
         val binary_app = Term.list_mk_comb (binary, [x, y])
         val binary_rhs = boolSyntax.mk_conj (y, x)
         val (argument, store3) = bool_meta [x] store2
         val fallback_rhs = Term.mk_comb (constant, argument)
       in
         case unify_with store3 clasetUnify.Unify no_rule_metas
           (constant_app, boolSyntax.mk_neg x)
         of
           NONE => false
         | SOME constant_store =>
             Term.aconv
               (clasetMeta.norm constant_store constant_app)
               (boolSyntax.mk_neg x)
             andalso
             case unify_with store3 clasetUnify.Unify no_rule_metas
               (binary_app, binary_rhs)
             of
               NONE => false
             | SOME binary_store =>
                 Term.aconv
                   (clasetMeta.norm binary_store binary_app)
                   binary_rhs
                 andalso
                 case unify_with store3 clasetUnify.Unify no_rule_metas
                   (constant_app, fallback_rhs)
                 of
                   NONE => false
                 | SOME fallback_store =>
                     Term.aconv
                       (clasetMeta.norm fallback_store argument) x
       end)

val _ =
  test
    ("first-order approximation decomposes only equal arities",
     fn () =>
       let
         val x = Term.mk_var ("approx_x", bool_ty)
         val y = Term.mk_var ("approx_y", bool_ty)
         val not_head = #1 (strip_comb (boolSyntax.mk_neg x))
         val and_head =
           #1 (strip_comb (boolSyntax.mk_conj (x, y)))
         val (m, store0) = bool_fun_meta [] clasetMeta.empty
         val equal_left = Term.mk_comb (m, x)
         val equal_right = Term.mk_comb (not_head, x)
         val unequal_right =
           Term.list_mk_comb (and_head, [x, y])
       in
         case unify_with store0 clasetUnify.Unify no_rule_metas
           (equal_left, equal_right)
         of
           NONE => false
         | SOME store1 =>
             Term.aconv (clasetMeta.norm store1 m) not_head
             andalso
             not (Option.isSome
               (unify_with store0 clasetUnify.Unify no_rule_metas
                 (equal_left, unequal_right)))
             andalso
             not (Option.isSome
               (unify_with store0 clasetUnify.Unify no_rule_metas
                 (equal_left, Term.mk_comb (not_head, y))))
       end)

val _ =
  test
    ("unification compares modulo beta eta normalization",
     fn () =>
       let
         val x = Term.mk_var ("eta_x", bool_ty)
         val f = Term.mk_var ("eta_f", bool_ty --> bool_ty)
         val eta = Term.mk_abs (x, Term.mk_comb (f, x))
         val identity = Term.mk_abs (x, x)
         val beta = Term.mk_comb (identity, boolSyntax.T)
         val (m, store0) = bool_fun_meta [] clasetMeta.empty
         val non_eta = Term.mk_abs (x, Term.mk_comb (f, boolSyntax.T))
       in
         Option.isSome
           (unify_with clasetMeta.empty clasetUnify.Unify
             no_rule_metas (eta, f))
         andalso
         Option.isSome
           (unify_with clasetMeta.empty clasetUnify.Unify
             no_rule_metas (beta, boolSyntax.T))
         andalso
         not (Option.isSome
           (unify_with clasetMeta.empty clasetUnify.Unify
             no_rule_metas (non_eta, f)))
         andalso
         case unify_with store0 clasetUnify.Unify no_rule_metas
           (m, eta)
         of
           NONE => false
         | SOME store1 => Term.aconv (clasetMeta.norm store1 m) f
       end)

val _ =
  test
    ("unification renormalizes a sibling after a function binding",
     fn () =>
       let
         val (m, store) = bool_fun_meta [] clasetMeta.empty
         val x = Term.mk_var ("sibling_x", bool_ty)
         val identity = Term.mk_abs (x, x)
         val left =
           boolSyntax.mk_conj
             (boolSyntax.mk_eq (m, m), Term.mk_comb (m, boolSyntax.T))
         val right =
           boolSyntax.mk_conj
             (boolSyntax.mk_eq (identity, identity), boolSyntax.T)
       in
         case unify_with store clasetUnify.Unify no_rule_metas (left, right) of
             SOME final => Term.aconv (clasetMeta.norm final m) identity
           | NONE => false
       end)

val _ =
  test
    ("match mode protects old term and type metavariables",
     fn () =>
       let
         val (old, store0) = bool_meta [] clasetMeta.empty
         val (rule, store1) = bool_meta [] store0
         val (old_head, store2) = bool_fun_meta [] store1
         val (rule_arg, store3) = bool_meta [] store2
         val (old_ty, store4) = clasetMeta.new_tymeta store3
         val (rule_ty, store5) = clasetMeta.new_tymeta store4
         val match_metas =
           {terms = [rule, rule_arg], types = [rule_ty]}
       in
         not (Option.isSome
           (unify_with store5 clasetUnify.Match match_metas
             (old, boolSyntax.T)))
         andalso
         Option.isSome
           (unify_with store5 clasetUnify.Match match_metas
             (rule, old))
         andalso
         Option.isSome
           (unify_with store5 clasetUnify.Match match_metas
             (Term.mk_comb (old_head, rule_arg),
              Term.mk_comb (old_head, boolSyntax.T)))
         andalso
         not (Option.isSome
           (unify_with store5 clasetUnify.Match match_metas
             (Term.mk_comb (old_head, boolSyntax.T),
              boolSyntax.mk_neg boolSyntax.T)))
         andalso
         not (Option.isSome
           (clasetUnify.unify_types store5
             {mode = clasetUnify.Match, rule_metas = match_metas,
              imitate = clasetUnify.NoImitation}
             (old_ty, bool_ty)))
         andalso
         Option.isSome
           (clasetUnify.unify_types store5
             {mode = clasetUnify.Match, rule_metas = match_metas,
              imitate = clasetUnify.NoImitation}
             (rule_ty, bool_ty))
       end)

(* Keep every production branch represented by a table-driven fixture. *)
val _ =
  test
    ("ordinary and timed unifiers have table-driven branch parity",
     fn () =>
       let
         val unify_config =
           {mode = clasetUnify.Unify, rule_metas = no_rule_metas,
            imitate = clasetUnify.NoImitation}

         fun type_meta_terms () =
           let
             val (a, store0) = clasetMeta.new_tymeta clasetMeta.empty
             val (m, store1) =
               clasetMeta.new_meta {allow = [], ty = a --> bool_ty}
                 store0
             val (n, store2) =
               clasetMeta.new_meta
                 {allow = [], ty = Type.ind --> bool_ty} store1
           in
             (store2, unify_config, (m, n))
           end

         fun type_meta_right () =
           let
             val (a, store0) = clasetMeta.new_tymeta clasetMeta.empty
             val (m, store1) =
               clasetMeta.new_meta {allow = [], ty = a} store0
             val rigid = Term.mk_var ("parity_type_right", bool_ty)
           in
             (store1, unify_config, (rigid, m))
           end

         fun type_occurs () =
           let
             val (a, store0) = clasetMeta.new_tymeta clasetMeta.empty
             val left = Term.mk_var ("parity_type_occurs_left", a)
             val right =
               Term.mk_var ("parity_type_occurs_right", a --> bool_ty)
           in
             (store0, unify_config, (left, right))
           end

         fun rigid_type_constructor_mismatch () =
           (clasetMeta.empty, unify_config,
            (boolSyntax.T,
             Term.mk_var ("parity_rigid_type_ind", Type.ind)))

         fun match_term rule_on_left () =
           let
             val (old, store0) = bool_meta [] clasetMeta.empty
             val (rule, store1) = bool_meta [] store0
             val metas = {terms = [rule], types = []}
             val pair =
               if rule_on_left then (rule, old) else (old, boolSyntax.T)
           in
             (store1,
              {mode = clasetUnify.Match, rule_metas = metas,
               imitate = clasetUnify.NoImitation}, pair)
           end

         fun match_type include_type () =
           let
             val (a, store0) = clasetMeta.new_tymeta clasetMeta.empty
             val (m, store1) =
               clasetMeta.new_meta {allow = [], ty = a} store0
             val metas =
               {terms = [m], types = if include_type then [a] else []}
           in
             (store1,
              {mode = clasetUnify.Match, rule_metas = metas,
               imitate = clasetUnify.NoImitation},
              (m, boolSyntax.T))
           end

         fun pattern reverse () =
           let
             val x = Term.genvar bool_ty
             val (m, store0) = bool_fun_meta [x] clasetMeta.empty
             val application = Term.mk_comb (m, x)
             val target = boolSyntax.mk_neg x
           in
             (store0, unify_config,
              if reverse then (target, application)
              else (application, target))
           end

         fun pattern_fallback reverse () =
           let
             val x = Term.mk_var ("parity_fallback_x", bool_ty)
             val (head, store0) = bool_fun_meta [] clasetMeta.empty
             val store1 = the_store (clasetMeta.register_eigen x store0)
             val (argument, store2) = bool_meta [x] store1
             val pattern = Term.mk_comb (head, x)
             val blocked = Term.mk_comb (head, argument)
           in
             (store2, unify_config,
              if reverse then (blocked, pattern) else (pattern, blocked))
           end

         fun lambda equal () =
           let
             val x = Term.mk_var ("parity_lambda_x", bool_ty)
             val y = Term.mk_var ("parity_lambda_y", bool_ty)
             val (m, store) = bool_meta [] clasetMeta.empty
             val left = Term.mk_abs (x, if equal then m else boolSyntax.T)
             val right = Term.mk_abs (y, if equal then boolSyntax.T
                                                   else boolSyntax.F)
           in
             (store, unify_config, (left, right))
           end

         fun approximation same_arity () =
           let
             val x = Term.mk_var ("parity_approx_x", bool_ty)
             val y = Term.mk_var ("parity_approx_y", bool_ty)
             val (m, store0) = bool_fun_meta [] clasetMeta.empty
             val left = Term.mk_comb (m, x)
             val right =
               if same_arity then boolSyntax.mk_neg x
               else boolSyntax.mk_conj (x, y)
           in
             (store0, unify_config, (left, right))
           end

         fun match_approximation () =
           let
             val x = Term.mk_var ("parity_match_approx_x", bool_ty)
             val (head, store0) = bool_fun_meta [] clasetMeta.empty
             val (argument, store1) = bool_meta [] store0
             val metas = {terms = [argument], types = []}
           in
             (store1,
              {mode = clasetUnify.Match, rule_metas = metas,
               imitate = clasetUnify.NoImitation},
              (Term.mk_comb (head, argument),
               Term.mk_comb (head, boolSyntax.T)))
           end

         fun match_unequal_head_approximation () =
           let
             val x = Term.mk_var ("parity_match_unequal_x", bool_ty)
             val (head, store0) = bool_fun_meta [] clasetMeta.empty
             val (argument, store1) = bool_meta [] store0
             val metas = {terms = [argument], types = []}
           in
             (store1,
              {mode = clasetUnify.Match, rule_metas = metas,
               imitate = clasetUnify.NoImitation},
              (Term.mk_comb (head, argument), boolSyntax.mk_neg x))
           end

         fun occurs () =
           let
             val (m, store0) = bool_meta [] clasetMeta.empty
           in
             (store0, unify_config, (m, boolSyntax.mk_neg m))
           end

         fun allow_failure () =
           let
             val x = Term.mk_var ("parity_allow_x", bool_ty)
             val (m, store0) = bool_meta [] clasetMeta.empty
             val store1 = the_store (clasetMeta.register_eigen x store0)
           in
             (store1, unify_config, (m, x))
           end

         fun normalized_store () =
           let
             val x = Term.mk_var ("parity_normalized_x", bool_ty)
             val identity = Term.mk_abs (x, x)
             val (m, store0) = bool_fun_meta [] clasetMeta.empty
             val store1 = the_store (clasetMeta.bind (m, identity) store0)
           in
             (store1, unify_config,
              (Term.mk_comb (m, boolSyntax.T), boolSyntax.T))
           end

         fun beta_eta () =
           let
             val x = Term.mk_var ("parity_eta_x", bool_ty)
             val f = Term.mk_var ("parity_eta_f", bool_ty --> bool_ty)
           in
             (clasetMeta.empty, unify_config,
              (Term.mk_abs (x, Term.mk_comb (f, x)), f))
           end

         fun rigid_constants () =
           (clasetMeta.empty, unify_config,
            (boolSyntax.T, boolSyntax.F))

         fun rigid_variables () =
           (clasetMeta.empty, unify_config,
            (Term.mk_var ("parity_rigid_left", bool_ty),
             Term.mk_var ("parity_rigid_right", bool_ty)))

         fun rigid_right_variable () =
           (clasetMeta.empty, unify_config,
            (boolSyntax.T,
             Term.mk_var ("parity_structural_right", bool_ty)))

         fun structural_wildcard_mismatch () =
           let
             val x = Term.mk_var ("parity_wildcard_x", bool_ty)
             val not_head = #1 (strip_comb (boolSyntax.mk_neg x))
           in
             (clasetMeta.empty, unify_config,
              (Term.mk_abs (x, boolSyntax.T), not_head))
           end

         fun combination_decomposition () =
           let
             val (m, store0) = bool_meta [] clasetMeta.empty
           in
             (store0, unify_config,
              (boolSyntax.mk_conj (m, boolSyntax.T),
               boolSyntax.mk_conj (boolSyntax.F, boolSyntax.T)))
           end

         fun succeeds (_, _, (left, right), SOME result) =
               Term.aconv (clasetMeta.norm result left)
                 (clasetMeta.norm result right)
           | succeeds _ = false

         fun fails (_, _, _, NONE) = true
           | fails _ = false

         (* A failed pattern binding falls through to equal-head
            approximation.  Its distinguishing store leaves [head]
            unbound and binds [argument] to the eigenvariable [x]. *)
         fun fallback_succeeds reverse
               (_, _, (left, right), SOME result) =
               let
                 val (head, left_args) = strip_comb left
                 val (_, right_args) = strip_comb right
                 val x = hd (if reverse then right_args else left_args)
                 val argument =
                   hd (if reverse then left_args else right_args)
               in
                 Term.aconv (clasetMeta.norm result head) head andalso
                 Term.aconv (clasetMeta.norm result argument) x andalso
                 Term.aconv (clasetMeta.norm result left)
                   (clasetMeta.norm result right)
               end
           | fallback_succeeds _ _ = false

         datatype parity_branch =
             NoNamedBranch
           | RigidTypeMismatch
           | ProtectedUnequalHead
           | RightPatternFallback
           | LambdaDescent
           | StructuralWildcard

         (* The explicit term shapes in the failure rows select the named
            branch before returning NONE; successful rows additionally pin
            the complete unifying substitution through [succeeds]. *)
         val fixtures =
           [("type-constructor recursion and left type binding",
             type_meta_terms, succeeds, [84, 24, 5, 109, 2, 35],
             NoNamedBranch),
            ("right type-meta binding", type_meta_right, succeeds,
             [29, 13, 2, 39, 2, 34], NoNamedBranch),
            ("type occurs-check failure", type_occurs, fails,
             [4, 6, 1, 13, 0, 2], NoNamedBranch),
            ("rigid type-constructor mismatch",
             rigid_type_constructor_mismatch, fails, [2, 0, 2, 3, 0, 0],
             RigidTypeMismatch),
            ("Match rule-term binding", match_term true, succeeds,
             [40, 17, 2, 55, 1, 33], NoNamedBranch),
            ("Match protected left variable", match_term false, fails,
             [12, 2, 2, 14, 0, 10], NoNamedBranch),
            ("Match rule-type and term binding", match_type true, succeeds,
             [29, 12, 2, 33, 2, 34], NoNamedBranch),
            ("Match protected type-variable failure",
             match_type false, fails, [1, 1, 1, 3, 0, 0], NoNamedBranch),
            ("left-pattern binding", pattern false, succeeds,
             [48, 7, 1, 38, 1, 46], NoNamedBranch),
            ("right-pattern binding", pattern true, succeeds,
             [48, 7, 1, 39, 1, 46], NoNamedBranch),
            ("left-pattern binding-failure fallback",
             pattern_fallback false, fallback_succeeds false,
             [139, 31, 6, 156, 1, 98], NoNamedBranch),
            ("right-pattern binding-failure fallback",
             pattern_fallback true, fallback_succeeds true,
             [139, 31, 6, 156, 1, 98], RightPatternFallback),
            ("structural lambda descent and binding", lambda true, succeeds,
             [48, 10, 4, 44, 2, 44], LambdaDescent),
            ("structural lambda descent failure", lambda false, fails,
             [28, 2, 4, 22, 1, 22], LambdaDescent),
            ("flexible-head approximation", approximation true, succeeds,
             [72, 9, 6, 69, 1, 58], NoNamedBranch),
            ("approximation arity mismatch", approximation false, fails,
             [19, 3, 2, 21, 0, 19], NoNamedBranch),
            ("protected applied-meta equal-head fallback",
             match_approximation, succeeds, [54, 12, 5, 57, 1, 48],
             NoNamedBranch),
            ("protected applied-meta unequal-head fallback",
             match_unequal_head_approximation, fails,
             [20, 4, 2, 24, 0, 16], ProtectedUnequalHead),
            ("term occurs-check failure", occurs, fails,
             [35, 11, 2, 43, 0, 34], NoNamedBranch),
            ("term allow-set failure", allow_failure, fails,
             [31, 7, 2, 32, 1, 38], NoNamedBranch),
            ("stored normalization and beta equality",
             normalized_store, succeeds, [25, 4, 1, 15, 0, 21],
             NoNamedBranch),
            ("eta-normalized equality", beta_eta, succeeds,
             [17, 0, 1, 11, 0, 14], NoNamedBranch),
            ("structural rigid-constant mismatch", rigid_constants, fails,
             [10, 0, 2, 8, 0, 10], NoNamedBranch),
            ("structural left rigid-variable failure",
             rigid_variables, fails, [10, 0, 2, 11, 0, 10],
             NoNamedBranch),
            ("structural right rigid-variable failure",
             rigid_right_variable, fails, [10, 0, 2, 10, 0, 10],
             NoNamedBranch),
            ("structural combination decomposition",
             combination_decomposition, succeeds, [90, 10, 8, 73, 1, 90],
             NoNamedBranch),
            ("structural wildcard mismatch",
             structural_wildcard_mismatch, fails, [16, 0, 2, 12, 0, 11],
             StructuralWildcard)]

         fun agrees (_, make, expected, _, _) =
           let
             val (store, config, pair) = make ()
             val result = clasetUnify.unify store config pair
           in
             expected (store, config, pair, result)
           end
       in
         List.foldl
           (fn (fixture, all) => agrees fixture andalso all) true fixtures
       end)

fun apply_substitution (tys, tms) tm =
  Term.subst tms (Term.inst tys tm)

fun oracle_agrees store rigid_types rigid_terms pair =
  let
    open optmonad
    infix >>
    val ours =
      unify_with store clasetUnify.Unify no_rule_metas pair
    val oracle =
      FullUnify.Env.fromEmpty
        (FullUnify.unify rigid_types rigid_terms pair >>
         FullUnify.collapse)
  in
    case (ours, oracle) of
      (NONE, NONE) => true
    | (SOME ours_store, SOME full_subst) =>
        Term.aconv
          (clasetMeta.norm ours_store (#1 pair))
          (apply_substitution full_subst (#1 pair))
        andalso
        Term.aconv
          (clasetMeta.norm ours_store (#2 pair))
          (apply_substitution full_subst (#2 pair))
    | _ => false
  end

val _ =
  test
    ("first-order results agree with FullUnify oracle",
     fn () =>
       let
         val x = Term.mk_var ("oracle_x", bool_ty)
         val y = Term.mk_var ("oracle_y", bool_ty)
         val (m, store0) = bool_meta [] clasetMeta.empty
         val (f, store1) = bool_fun_meta [] store0
         val (a, store2) = clasetMeta.new_tymeta store1
         val (typed, store3) =
           clasetMeta.new_meta {allow = [], ty = a} store2
         val (typed_fun, store4) =
           clasetMeta.new_meta {allow = [], ty = a --> a} store3
         val (n, store5) = bool_meta [] store4
         val bound = Term.mk_var ("oracle_bound", bool_ty)
         val identity = Term.mk_abs (bound, bound)
         val rigid_ty = Type.mk_vartype "'oracle_rigid"
         val rigid_typed = Term.mk_var ("rigid_typed", rigid_ty)
         val ind_typed = Term.mk_var ("ind_typed", Type.ind)
         val cases =
           [(store5, [], [], (m, boolSyntax.T)),
            (store5, [], [x], (m, x)),
            (store5, [], [x],
             (Term.mk_comb (f, x), boolSyntax.mk_neg x)),
            (store5, [], [], (m, boolSyntax.mk_neg m)),
            (store5, [], [x, y], (x, y)),
            (store5, [], [], (typed, boolSyntax.T)),
            (store5, [], [], (typed_fun, identity)),
            (store5, [], [], (m, n)),
            (store5, [rigid_ty], [rigid_typed],
             (rigid_typed, boolSyntax.T)),
            (store5, [], [ind_typed, fixed], (ind_typed, fixed)),
            (store5, [], [], (identity, identity))]
       in
         List.all
           (fn (store, rigid_types, rigid_terms, pair) =>
             oracle_agrees store rigid_types rigid_terms pair)
           cases
       end)

val _ =
  test
    ("unifier returns one reproducible deterministic solution",
     fn () =>
       let
         val x = Term.mk_var ("det_x", bool_ty)
         val (m, store0) = bool_fun_meta [] clasetMeta.empty
         val pair = (Term.mk_comb (m, x), boolSyntax.mk_neg x)
       in
         case
           (unify_with store0 clasetUnify.Unify no_rule_metas pair,
            unify_with store0 clasetUnify.Unify no_rule_metas pair)
         of
           (SOME left, SOME right) =>
             let
               val {terms = left_tms, types = left_tys} =
                 clasetMeta.bindings left
               val {terms = right_tms, types = right_tys} =
                 clasetMeta.bindings right
               fun same_term ((m1, r1), (m2, r2)) =
                 Term.aconv m1 m2 andalso Term.aconv r1 r2
             in
               left_tys = right_tys andalso
               ListPair.allEq same_term (left_tms, right_tms)
             end
         | _ => false
       end)

val goal_p = Term.mk_var ("goal_p", bool_ty)
val goal_q = Term.mk_var ("goal_q", bool_ty)
val goal_r = Term.mk_var ("goal_r", bool_ty)

fun aconv_list left right =
  ListPair.allEq (fn (tm1, tm2) => Term.aconv tm1 tm2) (left, right)

val _ =
  test
    ("engine intake preserves ordered assumptions",
     fn () =>
       let
         val node = clasetGoal.from_goal ([goal_p, goal_q], goal_r)
         val {params, asl, w} =
           the_singleton (clasetGoal.goals node)
       in
         List.null params andalso aconv_list asl [goal_p, goal_q]
         andalso Term.aconv w goal_r
         andalso clasetGoal.replay_length node = 0
         andalso clasetGoal.level node = 0
       end)

val _ =
  test
    ("new assumptions are consed at the front",
     fn () =>
       let
         val parent = {params = [], asl = [goal_r], w = goal_r}
         val {asl, ...} =
           clasetGoal.cons_assumptions [goal_p, goal_q] parent
       in
         aconv_list asl [goal_q, goal_p, goal_r]
       end)

val _ =
  test
    ("premise children strip only the outer prefix",
     fn () =>
       let
         val x = Term.mk_var ("x", bool_ty)
         val pred_p = Term.mk_var ("pred_p", bool_ty --> bool_ty)
         val pred_q = Term.mk_var ("pred_q", bool_ty --> bool_ty)
         val pred_r = Term.mk_var ("pred_r", bool_ty --> bool_ty)
         fun app f arg = Term.mk_comb (f, arg)
         val quantified =
           boolSyntax.mk_forall
             (x, boolSyntax.mk_imp
               (app pred_p x,
                boolSyntax.mk_imp (app pred_q x, app pred_r x)))
         val nested =
           boolSyntax.mk_imp
             (goal_p,
              boolSyntax.mk_forall
                (x, boolSyntax.mk_imp (goal_q, goal_r)))
         val parent = {params = [x], asl = [goal_r], w = goal_r}
         val sibling_fixed = Term.variant [x] x
         val sibling =
           {params = [], asl = [], w = sibling_fixed}
         val store0 = the_store
           (clasetMeta.register_eigen x clasetMeta.empty)
         val node0 = create_node
           {goals = [parent, sibling], store = store0, level = 0}
         val (children, store1) =
           clasetGoal.children node0
             {pos = 1, premises = [quantified, nested],
              consumed = NONE}
         val first = List.nth (children, 0)
         val second = List.nth (children, 1)
         val fresh = List.nth (#params first, 1)
         val (fresh_name, _) = Term.dest_var fresh
         val node1 = clasetGoal.set_store store1 node0
         val (again_children, store2) =
           clasetGoal.children node1
             {pos = 1, premises = [quantified], consumed = NONE}
         val again = the_singleton again_children
         val fresh_again = List.nth (#params again, 1)
         val (m, store3) =
           clasetMeta.new_meta {allow = #params first, ty = bool_ty} store2
       in
         length (#params first) = 2
         andalso String.isPrefix "x" fresh_name
         andalso not (Term.aconv fresh x)
         andalso not (Term.aconv fresh sibling_fixed)
         andalso not (clasetMeta.is_eigen store1 sibling_fixed)
         andalso
         aconv_list (#asl first)
           [app pred_q fresh, app pred_p fresh, goal_r]
         andalso Term.aconv (#w first) (app pred_r fresh)
         andalso aconv_list (#params second) [x]
         andalso aconv_list (#asl second) [goal_p, goal_r]
         andalso boolSyntax.is_forall (#w second)
         andalso not (Term.aconv fresh fresh_again)
         andalso
         Option.isSome (clasetMeta.bind (m, fresh) store3)
       end)

val _ =
  test
    ("eigenvariable names avoid removed goals even at a different type",
     fn () =>
       let
         val historical = Term.mk_var ("old_goal_variable", bool_ty)
         val candidate =
           Term.mk_var ("old_goal_variable", bool_ty --> bool_ty)
         val node0 = clasetGoal.from_goal ([], goal_p)
         val store = clasetGoal.store node0
         val node1 = clasetGoal.replace_goal node0
           {pos = 1, children = [{params = [], asl = [], w = historical}],
            store = store}
         val node2 = clasetGoal.replace_goal node1
           {pos = 1, children = [{params = [], asl = [], w = goal_p}],
            store = store}
         val node3 = clasetGoal.set_store store node2
         val (fresh, _) = clasetGoal.fresh_eigen node3 candidate
       in
         Term.aconv fresh (Term.variant [historical] candidate)
         andalso not (Term.aconv fresh candidate)
       end)

val _ =
  test
    ("replacement assumptions preserve fresh names across shared lists",
     fn () =>
       let
         val removed = Term.mk_var ("removed_assumption", bool_ty)
         val inserted = Term.mk_var ("inserted_assumption", bool_ty)
         val suffix = [goal_q]
         val parent = {params = [], asl = goal_p :: removed :: suffix,
                       w = goal_r}
         val child = {params = [], asl = goal_p :: inserted :: suffix,
                      w = goal_r}
         val node = create_node
           {goals = [parent], store = clasetMeta.empty, level = 0}
         val replaced = clasetGoal.replace_goal node
           {pos = 1, children = [child], store = clasetGoal.store node}
         fun avoided candidate =
           let val (fresh, _) = clasetGoal.fresh_eigen replaced candidate
           in not (Term.aconv fresh candidate) end
       in
         avoided removed andalso avoided inserted
       end)

val _ =
  test
    ("a consumed assumption is deleted from every child",
     fn () =>
       let
         val parent =
           {params = [], asl = [goal_p, goal_q, goal_p], w = goal_r}
         val node = create_node
           {goals = [parent], store = clasetMeta.empty, level = 0}
         fun child_asls assumption =
           map #asl
             (#1 (clasetGoal.children node
                    {pos = 1, premises = [goal_q, goal_r],
                     consumed = SOME assumption}))
         fun each assumption expected =
           List.all (fn asl => aconv_list asl expected)
             (child_asls assumption)
       in
         each 1 [goal_q, goal_p] andalso each 2 [goal_p, goal_p] andalso
         each 3 [goal_p, goal_q]
       end)

val _ =
  test
    ("node constructors register every declared parameter",
     fn () =>
       let
         val eigen = Term.mk_var ("declared_param", bool_ty)
         val node = create_node
           {goals =
              [{params = [eigen], asl = [], w = boolSyntax.T}],
            store = clasetMeta.empty, level = 0}
         val (m, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty}
             (clasetGoal.store node)
       in
         clasetMeta.is_eigen store eigen
         andalso not (Option.isSome (clasetMeta.bind (m, eigen) store))
       end)

val _ =
  test
    ("engine size counts atoms and abstractions after substitution",
     fn () =>
       let
         val x = Term.mk_var ("size_x", bool_ty)
         val f = Term.mk_var ("size_f", bool_ty --> bool_ty)
         val lambda = Term.mk_abs (x, Term.mk_comb (f, x))
         val (m, store0) =
           clasetMeta.new_meta
             {allow = [], ty = bool_ty --> bool_ty} clasetMeta.empty
         val identity = Term.mk_abs (x, x)
         val store1 = the_store (clasetMeta.bind (m, identity) store0)
         val applied = Term.mk_comb (m, boolSyntax.T)
         val node = create_node
           {goals = [{params = [], asl = [], w = applied}],
            store = store1, level = 0}
         val expected = clasetGoal.from_goal ([], boolSyntax.T)
       in
         clasetGoal.term_size goal_p = 1
         andalso clasetGoal.term_size (Term.mk_comb (f, x)) = 2
         andalso clasetGoal.term_size lambda = 3
         andalso clasetGoal.size node = 1
         andalso
           Term.aconv (snd (clasetGoal.render node 1)) boolSyntax.T
         andalso clasetGoal.equal (node, expected)
       end)

val _ =
  test
    ("sized renderings preserve goal and assumption positions",
     fn () =>
       let
         val (m, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val bound = the_store (clasetMeta.bind (m, boolSyntax.T) store)
         fun make_node () = create_node
           {goals =
              [{params = [], asl = [goal_q], w = goal_p},
               {params = [], asl = [goal_p, m, goal_q], w = m}],
            store = bound, level = 0}
         val expected = create_node
           {goals =
              [{params = [], asl = [goal_q], w = goal_p},
               {params = [], asl = [goal_p, boolSyntax.T, goal_q],
                w = boolSyntax.T}],
            store = clasetMeta.empty, level = 0}
         fun same_goal ((asl, w), (asl', w')) =
           Lib.list_eq Term.aconv asl asl' andalso Term.aconv w w'
         fun agrees node =
           clasetGoal.size node = 6 andalso
           Term.aconv (clasetGoal.canonical_rendering node)
             (clasetGoal.canonical_rendering expected) andalso
           ListPair.allEq same_goal
             (clasetGoal.render_goals node, clasetGoal.render_goals expected)
           andalso
           same_goal (clasetGoal.render node 1, clasetGoal.render expected 1)
           andalso
           same_goal (clasetGoal.render node 2, clasetGoal.render expected 2)
         val warmed = make_node ()
         val _ = clasetGoal.render warmed 2
       in
         agrees (make_node ()) andalso agrees warmed
       end)

val _ =
  test
    ("node equality and ordering use canonical alpha rendering",
     fn () =>
       let
         val x = Term.mk_var ("alpha_x", bool_ty)
         val y = Term.mk_var ("alpha_y", bool_ty)
         val pfun = Term.mk_var ("alpha_p", bool_ty --> bool_ty)
         val qfun = Term.mk_var ("alpha_q", bool_ty --> bool_ty)
         fun singleton param body =
           create_node
             {goals =
                [{params = [param], asl = [],
                  w = Term.mk_comb (body, param)}],
              store = clasetMeta.empty, level = 0}
         val left = singleton x pfun
         val alpha = singleton y pfun
         val other = singleton x qfun
         val assumed = clasetGoal.from_goal ([goal_p], goal_q)
         val implication = clasetGoal.from_goal
           ([], boolSyntax.mk_imp (goal_p, goal_q))
         val small = clasetGoal.from_goal ([], boolSyntax.T)
         val large = clasetGoal.from_goal
           ([], boolSyntax.mk_conj (boolSyntax.T, boolSyntax.T))
         val forward = clasetGoal.compare (left, other)
         val backward = clasetGoal.compare (other, left)
       in
         clasetGoal.equal (left, alpha)
         andalso clasetGoal.compare (left, alpha) = EQUAL
         andalso not (clasetGoal.equal (left, other))
         andalso forward <> EQUAL andalso backward <> EQUAL
         andalso forward <> backward
         andalso not (clasetGoal.equal (assumed, implication))
         andalso not (clasetGoal.equal (small, large))
         andalso clasetGoal.compare (small, large) = LESS
       end)

val _ =
  test
    ("unrender records eigenvariables introduced by a tactic",
     fn () =>
       let
         val x = Term.mk_var ("render_x", bool_ty)
         val predicate =
           Term.mk_var ("render_predicate", bool_ty --> bool_ty)
         val quantified = boolSyntax.mk_forall
           (x, Term.mk_comb (predicate, x))
         val node = clasetGoal.from_goal ([], quantified)
         val result = Tactic.GEN_TAC (clasetGoal.render node 1)
           (Context.snapshot())
       in
         case clasetGoal.unrender (Context.snapshot ()) node 1 result of
           NONE => false
         | SOME (node', _) =>
             let
               val child = the_singleton (clasetGoal.goals node')
               val param = the_singleton (#params child)
             in
               clasetMeta.is_eigen (clasetGoal.store node') param
               andalso Term.aconv (#w child)
                 (Term.mk_comb (predicate, param))
             end
       end)

fun first_step step cs goal =
  case seq.cases (step cs (clasetGoal.from_goal goal, 1)) of
      NONE => NONE
    | SOME (result, _) => SOME result

fun safe_step cs = clasetStep.safe_step_in (Context.snapshot ()) cs

val rendered_goals = clasetGoal.render_goals

fun valid_step goal (record, node) =
  let
    val materialized =
      clasetGoal.render (clasetGoal.from_goal goal) 1
    val tactic =
      fn _ => fn _ =>
        (rendered_goals node, clasetStep.validation_of record)
    val _ = test_valid tactic materialized
  in
    true
  end
  handle HOL_ERR _ => false

val _ =
  test
    ("metavariable-free nodes render and lift tactic children",
     fn () =>
       let
         val node = clasetGoal.from_goal
           ([], boolSyntax.mk_imp (goal_p, goal_q))
         val rendered = clasetGoal.render node 1
         val result = Tactic.DISCH_TAC rendered (Context.snapshot())
       in
         List.null (#1 rendered)
         andalso Term.aconv (#2 rendered)
           (boolSyntax.mk_imp (goal_p, goal_q))
         andalso
         case clasetGoal.unrender (Context.snapshot ()) node 1 result of
           NONE => false
         | SOME (node', _) =>
             let
               val {params, asl, w} =
                 the_singleton (clasetGoal.goals node')
             in
               List.null params andalso aconv_list asl [goal_p]
               andalso Term.aconv w goal_q
               andalso clasetGoal.replay_length node' = 0
             end
       end)

val _ =
  test
    ("unrender checks markings for the current goal position and store",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         fun premise w = {params = [], asl = [], w = boolSyntax.mk_imp (w, w)}
         val node =
           create_node
             {goals = [premise meta, premise fixed], store = store, level = 0}
         fun check node pos expected replay_length =
           let
             val result =
               test_valid Tactic.DISCH_TAC (clasetGoal.render node pos)
           in
             case clasetGoal.unrender (Context.snapshot ()) node pos result of
                 NONE => false
               | SOME (next, _) =>
                   let val {asl, w, ...} = clasetGoal.goal_at next pos
                   in
                     aconv_list asl [expected] andalso aconv w expected
                     andalso clasetGoal.replay_length next = replay_length
                   end
           end
       in
         check node 1 meta 1 andalso check node 2 fixed 0 andalso
         check (clasetGoal.set_store (the_store (clasetMeta.bind
           (meta, fixed) store)) node) 1 fixed 0
       end)

val _ =
  test
    ("a goal kept beside others reads what its own branch binds",
     fn () =>
       let
         val (meta, store1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val (tymeta, store) = clasetMeta.new_tymeta store1
         fun typed ty = Term.mk_var ("open_x", ty)
         fun about ty =
           mk_comb (Term.mk_var ("open_typed", ty --> bool_ty), typed ty)
         val unread =
           {goals =
              [{params = [], asl = [], w = goal_p},
               {params = [], asl = [], w = fixed},
               {params = [], asl = [meta], w = fixed},
               {params = [typed tymeta], asl = [], w = fixed},
               {params = [], asl = [], w = about tymeta}],
            store = store, level = 0}
         val node = create_node unread
         val _ = (clasetGoal.size node, clasetGoal.canonical_rendering node,
                  clasetGoal.has_unknowns node 3)
         fun without_first (value, ty) node =
           clasetGoal.replace_goal node
             {pos = 1, children = [],
              store =
                the_store (clasetMeta.bind_ty (tymeta, ty)
                  (the_store (clasetMeta.bind (meta, value) store)))}
         fun reads (branch as (value, ty)) =
           let
             val next = without_first branch node
             val expected = without_first branch (create_node unread)
             val rendered = rendered_goals next
           in
             ListPair.allEq (fn ((asl, w), (asl', w')) =>
                 aconv_list asl asl' andalso aconv w w')
               (rendered,
                [([], fixed), ([value], fixed), ([], fixed),
                 ([], about ty)]) andalso
             clasetGoal.size next = clasetGoal.size expected andalso
             clasetGoal.equal (next, expected) andalso
             clasetGoal.compare_form
               (clasetGoal.form next, clasetGoal.form expected) = EQUAL
           end
         val branches =
           [(boolSyntax.T, bool_ty), (boolSyntax.F, Type.ind),
            (boolSyntax.T, Type.ind)]
       in
         List.all reads (branches @ branches)
       end)

val _ =
  test
    ("a kept goal reads what an unknown is bound to after its type",
     fn () =>
       let
         val (tymeta, store1) = clasetMeta.new_tymeta clasetMeta.empty
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = tymeta} store1
         fun about value =
           mk_comb
             (Term.mk_var ("open_typed", type_of value --> bool_ty), value)
         fun closed w : clasetGoal.cgoal = {params = [], asl = [], w = w}
         val node =
           create_node
             {goals = [closed goal_p, closed fixed, closed (about meta)],
              store = store, level = 0}
         fun without_first bound node =
           clasetGoal.replace_goal node
             {pos = 1, children = [],
              store = the_store (bound (clasetGoal.store node))}
         val typed = without_first (clasetMeta.bind_ty (tymeta, bool_ty)) node
         val _ = clasetGoal.size typed
         val valued =
           without_first (clasetMeta.bind (meta, boolSyntax.T)) typed
       in
         case rendered_goals valued of
             [([], w)] => aconv w (about boolSyntax.T)
           | _ => false
       end)

val _ =
  test
    ("unrender rejects a marker received only by a sibling goal",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val node =
           create_node
             {goals = [{params = [], asl = [], w = fixed},
                       {params = [], asl = [], w = meta}],
              store = store, level = 0}
         val result =
           ([([], fixed), ([meta], fixed)],
            fn _ => raise Fail "unexpected wrapper validation")
       in
         not (Option.isSome
                (clasetGoal.unrender (Context.snapshot ()) node 1 result))
       end)

val _ =
  test
    ("a goal with no safe step is remembered while it reads the same",
     fn () =>
       let
         val (meta, store1) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val (tymeta, store) = clasetMeta.new_tymeta store1
         val predicate = Term.mk_var ("open_typed", tymeta --> bool_ty)
         val open_typed =
           mk_comb (predicate, Term.mk_var ("open_x", tymeta))
         fun atom name =
           mk_comb
             (Term.mk_var (name, Type.ind --> bool_ty),
              Term.mk_var ("atom_x", Type.ind))
         val (p, q, r) = (atom "atom_p", atom "atom_q", atom "atom_r")
         fun stated w = {params = [], asl = [p], w = w}
         val node =
           create_node
             {goals = map stated [q, meta, open_typed, r],
              store = store, level = 0}
         val cs = clasetLib.empty_cs
         fun steps cs node pos = not (seq.null (safe_step cs (node, pos)))
         fun remembered node =
           List.tabulate
             (clasetGoal.goal_count node,
              fn index => clasetGoal.is_safe_done cs node (index + 1))
         val tried = map (steps cs node) [1, 2, 3, 4]
         val replaced =
           clasetGoal.replace_goal node
             {pos = 1, children = map stated [q, r],
              store = store}
         val bound =
           clasetGoal.set_store
             (the_store (clasetMeta.bind (meta, p) store)) node
         val other_cs =
           add_sintros [("truth", boolTheory.TRUTH)] clasetLib.empty_cs
       in
         tried = [false, false, false, false] andalso
         remembered node = [true, true, true, true] andalso
         remembered replaced = [false, false, true, true, true] andalso
         remembered bound = [true, false, true, true] andalso
         steps cs bound 2 andalso
         not (clasetGoal.is_safe_done other_cs node 1)
       end)

val _ =
  test
    ("a safe step can close a goal after changing branches",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         fun branch tm = the_store (clasetMeta.bind (meta, tm) store)
         fun atom name =
           mk_comb (Term.mk_var (name, Type.ind --> bool_ty),
                    Term.mk_var ("x", Type.ind))
         val p = atom "branch_p"
         fun stated w = {params = [], asl = [p], w = w}
         val left = create_node
           {goals = map stated [meta, goal_r],
            store = branch (atom "branch_q"), level = 0}
         val right = branch p
         fun steps node =
           not (seq.null (safe_step clasetLib.empty_cs (node, 1)))
       in
         not (steps left) andalso
         steps (clasetGoal.set_store right left) andalso
         steps (clasetGoal.replace_goal left
           {pos = 2, children = [], store = right}) andalso
         clasetGoal.has_unknowns (clasetGoal.set_store store left) 1 andalso
         not (steps left)
       end)

val (kept_apart_steps, kept_open_steps, kept_forms) =
  let
    val [left, right, first, second] =
      map (fn name => Term.mk_var (name, bool_ty))
        ["kept_a", "kept_b", "kept_x", "kept_y"]
    val relation = Term.mk_var ("kept_r", bool_ty --> bool_ty --> bool_ty)
    val predicate = Term.mk_var ("kept_p", bool_ty --> bool_ty)
    val uncurried =
      Term.inst [alpha |-> bool_ty, beta |-> bool_ty, gamma |-> bool_ty]
        pairSyntax.uncurry_tm
    fun uncurry f pair = list_mk_comb (uncurried, [f, pair])
    fun middle atom = boolSyntax.mk_disj (atom, boolSyntax.mk_neg atom)
    fun claset pair =
      add_sintros
        [("middle",
          Drule.GEN_ALL
            (Thm.SPEC (uncurry relation pair) boolTheory.EXCLUDED_MIDDLE))]
        clasetLib.empty_cs
    fun stated store atom =
      create_node
        {goals = [{params = [], asl = [], w = middle atom}], store = store,
         level = 0}
    fun keeping atom =
      clasetGoal.update_written (fn _ => [atom]) {pos = 1, count = 1}
    fun steps cs node = not (seq.null (safe_step cs (node, 1)))
    fun apart () =
      let
        val cs =
          claset
            (Term.mk_var ("kept_z", pairSyntax.mk_prod (bool_ty, bool_ty)))
        val node =
          stated clasetMeta.empty (list_mk_comb (relation, [left, right]))
        val without = steps cs node
      in
        (without,
         steps cs
           (keeping (uncurry relation (pairSyntax.mk_pair (left, right)))
              node))
      end
    fun open_node () =
      let
        val (meta, store) =
          clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
        val plain = stated store (mk_comb (predicate, left))
        val kept =
          uncurry (list_mk_abs ([first, second], mk_comb (predicate, first)))
            (pairSyntax.mk_pair (left, meta))
      in
        {meta = meta, plain = plain, node = keeping kept plain}
      end
    fun valued {meta, plain, node} value =
      clasetGoal.set_store
        (the_store (clasetMeta.bind (meta, value) (clasetGoal.store node)))
        node
    fun unknown () =
      let
        val cs = claset (pairSyntax.mk_pair (second, boolSyntax.T))
        val opened as {node, ...} = open_node ()
        val before_value = steps cs node
      in
        (before_value,
         map
           (fn value => steps cs (valued opened value))
           [boolSyntax.F, boolSyntax.T])
      end
    fun forms () =
      let
        val opened as {plain, node, ...} = open_node ()
        val form = clasetGoal.form
        fun same other =
          clasetGoal.compare_form (form node, form other) = EQUAL
      in
        map same
          [#node (open_node ()), plain, valued opened boolSyntax.F]
      end
  in
    (apart, unknown, forms)
  end

val _ =
  test
    ("a goal with no safe step is tried again with an atom as it stood",
     fn () => kept_apart_steps () = (false, true))

val _ =
  test
    ("an unknown only the atom as it stood holds gives a goal a safe step",
     fn () => kept_open_steps () = (false, [false, true]))

val _ =
  test
    ("nodes that differ in the atoms as they stood have different forms",
     fn () => kept_forms () = [true, false, false])

val _ =
  test
    ("a goal one binding makes ground is tried again under another",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val node =
           create_node
             {goals = [{params = [], asl = [], w = meta}], store = store,
              level = 0}
         fun bound value =
           clasetGoal.set_store
             (the_store (clasetMeta.bind (meta, value) store)) node
         val cs =
           add_sintros [("truth", boolTheory.TRUTH)] clasetLib.empty_cs
         fun steps node = not (seq.null (safe_step cs (node, 1)))
       in
         not (steps (bound boolSyntax.F)) andalso steps (bound boolSyntax.T)
       end)

val _ =
  test
    ("a claset with another rule tries a remembered goal again",
     fn () =>
       let
         val node = clasetGoal.from_goal ([], boolSyntax.T)
         val before_rule =
           seq.null (safe_step clasetLib.empty_cs (node, 1))
         val cs =
           add_sintros [("truth", boolTheory.TRUTH)] clasetLib.empty_cs
       in
         before_rule andalso not (seq.null (safe_step cs (node, 1)))
       end)

val _ =
  test
    ("a safe wrapper that failed at a goal is asked again",
     fn () =>
       let
         val x = Term.mk_var ("second_time_x", bool_ty)
         val theorem =
           EXISTS (boolSyntax.mk_exists (x, x), boolSyntax.T) boolTheory.TRUTH
         val asked = ref 0
         fun second_time goal ctxt =
           (asked := !asked + 1;
            if !asked = 1 then Tactical.NO_TAC goal ctxt
            else Tactic.ACCEPT_TAC theorem goal ctxt)
         fun wrapper base =
           NTactical.NORELSE (base, NTactical.LIFT second_time)
         val cs =
           clasetLib.add_safe_wrapper ("second-time", wrapper)
             clasetLib.empty_cs
         val node = clasetGoal.from_goal ([], Thm.concl theorem)
         fun step () = seq.null (safe_step cs (node, 1))
       in
         step () andalso not (step ())
       end)

val _ =
  test
    ("safe-step cascade reaches each ordered slot with valid evidence",
     fn () =>
       let
         open clasetStep
         val implication = boolSyntax.mk_imp (goal_p, goal_q)
         val mp_goal = ([goal_p, implication], goal_r)
         val safe0_cs =
           add_sintros [("truth", boolTheory.TRUTH)]
             clasetLib.empty_cs
         val safep_cs =
           add_sintros
             [("and", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         val subst_x = Term.mk_var ("subst_x", bool_ty)
         val subst_goal =
           ([boolSyntax.mk_eq (subst_x, goal_p)], subst_x)
         val cases =
           [(first_step safe_step clasetLib.empty_cs
               ([goal_p], goal_p),
             fn Assumption _ => true | _ => false),
            (first_step safe_step clasetLib.empty_cs mp_goal,
             fn ModusPonens _ => true | _ => false),
            (first_step safe_step safe0_cs ([], boolSyntax.T),
             fn RuleApplication _ => true | _ => false),
            (first_step safe_step clasetLib.empty_cs ([], implication),
             fn Disch => true | _ => false),
            (first_step safe_step clasetLib.empty_cs subst_goal,
             fn HypSubst => true | _ => false),
            (first_step safe_step safep_cs
               ([], boolSyntax.mk_conj (goal_p, goal_q)),
             fn RuleApplication _ => true | _ => false)]
         fun good (NONE, _) = false
           | good (SOME (record, node), expected) =
               expected (kind_of record) andalso
               valid_step
                 (case kind_of record of
                      Assumption _ => ([goal_p], goal_p)
                    | ModusPonens _ => mp_goal
                    | Disch => ([], implication)
                    | HypSubst => subst_goal
                    | RuleApplication _ =>
                        if List.null (clasetGoal.goals node) then
                          ([], boolSyntax.T)
                        else
                          ([], boolSyntax.mk_conj (goal_p, goal_q))
                    | _ => ([], goal_r))
                 (record, node)
       in
         List.all good cases
       end)

val double_neg_dest =
  Drule.GEN_ALL
    (fst (Thm.EQ_IMP_RULE
      (Drule.SPEC_ALL (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES))))

(* [rule_origin] recovers the declaration an applied theorem came from by
   comparing the theorem against the canonicalisation the claset stored for
   that declaration.  Probing with forms rebuilt by clasetRules.ext_info
   pins both halves at once: the stored forms have to be exactly what
   ext_info derives, or no probe would match and every case would take the
   fallback; and the reported variant has to follow the scan's priority --
   plain and swapped only for a non-duplicating application, then the two
   duplicated forms whatever the application was, then plain regardless --
   with an undeclared theorem its own origin. *)
val _ =
  test
    ("rule_origin classifies every stored rule form and falls back",
     fn () =>
       let
         open clasetStep
         val origin_p = Term.mk_var ("origin_p", bool_ty)
         val origin_q = Term.mk_var ("origin_q", bool_ty)
         val intro_thm =
           DISCH origin_p (DISJ1 (ASSUME origin_p) origin_q)
         val dest_thm = double_neg_dest
         val unsafe_intro =
           {kind = clasetRules.Intro, safe = false, prio = NONE}
         val safe_intro =
           {kind = clasetRules.Intro, safe = true, prio = NONE}
         val safe_dest =
           {kind = clasetRules.Dest, safe = true, prio = NONE}
         fun declared spec named_th =
           let
             val cs = clasetLib.add_rule spec named_th clasetLib.empty_cs
             val (_, (_, original)) = the_singleton (clasetLib.rules_of cs)
           in
             (cs, original, clasetRules.ext_info spec original)
           end
         fun reports cs duplicated theorem (origin, expected) =
           let
             val (reported, variant, _) = rule_origin cs duplicated theorem
           in
             Term.aconv (concl reported) (concl origin) andalso
             variant = expected
           end
         val (unsafe_cs, unsafe_orig,
              {rl = (plain, swapped), dup_rl = (dup, dup_swapped), ...}) =
           declared unsafe_intro ("origin_unsafe", intro_thm)
         val (safe_cs, safe_orig, {rl = (safe_plain, _), ...}) =
           declared safe_intro ("origin_safe", boolTheory.AND_INTRO_THM)
         val (dest_cs, dest_orig, {rl = (dest_plain, _), ...}) =
           declared safe_dest ("origin_dest", dest_thm)
         (* A claset the scan has to look past its first declaration in. *)
         val both_cs =
           clasetLib.add_rule safe_dest ("origin_dest", dest_thm)
             (clasetLib.add_rule unsafe_intro
                ("origin_unsafe", intro_thm) clasetLib.empty_cs)
       in
         reports unsafe_cs false plain (unsafe_orig, Plain) andalso
         reports unsafe_cs false (valOf swapped)
           (unsafe_orig, Swapped) andalso
         reports unsafe_cs false dup (unsafe_orig, Duplicate) andalso
         reports unsafe_cs true dup (unsafe_orig, Duplicate) andalso
         reports unsafe_cs true (valOf dup_swapped)
           (unsafe_orig, Duplicate) andalso
         (* The last resort: a duplicating application of the plain form of
            a rule whose duplicated form differs from it. *)
         reports unsafe_cs true plain (unsafe_orig, Plain) andalso
         (* A safe rule duplicates to itself, so a duplicating application
            of it reaches the duplicate test rather than the plain one. *)
         reports safe_cs false safe_plain (safe_orig, Plain) andalso
         reports safe_cs true safe_plain (safe_orig, Duplicate) andalso
         (* A destruction rule is applied in its made-elimination form,
            which is not the declared theorem. *)
         reports dest_cs false dest_plain (dest_orig, MakeElim) andalso
         reports both_cs false plain (unsafe_orig, Plain) andalso
         reports both_cs false dest_plain (dest_orig, MakeElim) andalso
         (* No declaration derived this theorem, so it is its own origin. *)
         reports unsafe_cs false boolTheory.TRUTH
           (boolTheory.TRUTH, Plain) andalso
         reports unsafe_cs true boolTheory.TRUTH
           (boolTheory.TRUTH, Duplicate)
       end)

val _ =
  test
    ("assumption closing uses shared beta-eta equality",
     fn () =>
       let
         val x = Term.mk_var ("close_x", bool_ty)
         val f = Term.mk_var ("close_f", bool_ty --> bool_ty)
         val h = Term.mk_var ("close_h", bool_ty --> bool_ty)
         val eta = Term.mk_abs (x, Term.mk_comb (f, x))
         val abstraction =
           Term.mk_abs (h, boolSyntax.mk_eq (h, f))
         val assumption = Term.mk_comb (abstraction, eta)
         val input = ([assumption], boolSyntax.mk_eq (f, f))
       in
         case first_step safe_step clasetLib.empty_cs input of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.Assumption 1 =>
                      valid_step input (record, node)
                  | _ => false)
       end)

val _ =
  test
    ("clarify bimatch2 accepts one closing child and rejects branching",
     fn () =>
       let
         val cs =
           add_sintros
             [("and", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         val closing_child = boolSyntax.mk_conj (goal_p, goal_q)
         val target = boolSyntax.mk_conj (closing_child, goal_r)
         val accepted = ([closing_child], target)
         val rejected = ([], target)
       in
         case first_step (clasetStep.clarify_step_in (Context.snapshot ()))
                cs accepted of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.RuleApplication _ =>
                      length (clasetGoal.goals node) = 1 andalso
                      valid_step accepted (record, node) andalso
                      not (Option.isSome
                        (first_step
                          (clasetStep.clarify_step_in (Context.snapshot ()))
                          cs rejected))
                  | _ => false)
       end)

val _ =
  test
    ("match mode skips unfixed safe-rule premise variables",
     fn () =>
       let
         val x = Term.mk_var ("unfixed_x", bool_ty)
         val predicate =
           Term.mk_var ("unfixed_predicate", bool_ty --> bool_ty)
         (* Even a reflexivity premise must not introduce an unknown. *)
         val premise = concl (REFL (Term.mk_comb (predicate, x)))
         val rule = GEN x (DISCH premise boolTheory.TRUTH)
         val cs =
           add_sintros [("unfixed", rule)] clasetLib.empty_cs
         val old_trace = HOLFlags.current_trace "classical.trace"
         val notices = ref ([] : string list)
         fun record_notice message =
           notices := message :: !notices
         val _ = HOLFlags.set_trace "classical.trace" 1
         val result =
           Lib.with_flag
             (Feedback.MESG_outstream, record_notice)
             (fn () =>
               first_step safe_step cs ([], boolSyntax.T)) ()
         val _ = HOLFlags.set_trace "classical.trace" old_trace
       in
         not (Option.isSome result) andalso
         List.exists
           (String.isSubstring "unfixed premise variables") (!notices)
       end)

val _ =
  test
    ("safe wrappers surround the complete cascade",
     fn () =>
       let
         fun truth_before tac =
           NTactical.NORELSE
             (NTactical.LIFT (Tactic.ACCEPT_TAC boolTheory.TRUTH), tac)
         val cs =
           clasetLib.add_safe_wrapper ("truth", truth_before)
             clasetLib.empty_cs
         val goal = ([], boolSyntax.T)
       in
         case first_step safe_step cs goal of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.Wrapper => valid_step goal (record, node)
                  | _ => false)
       end)

val _ =
  test
    ("safe eq-mp slot closes a matching contradiction",
     fn () =>
       let
         val proposition = boolSyntax.mk_conj (goal_p, goal_q)
         val goal =
           ([boolSyntax.mk_neg proposition, proposition], goal_r)
       in
         case first_step safe_step clasetLib.empty_cs goal of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.Contradiction (1, 2) =>
                      valid_step goal (record, node)
                  | _ => false)
       end)

val _ =
  test
    ("rule premise stripping keeps explicit negation opaque",
     fn () =>
       let
         val negative = boolSyntax.mk_neg goal_p
         val target = boolSyntax.mk_disj (negative, boolSyntax.F)
         val rule = DISCH negative (DISJ1 (ASSUME negative) boolSyntax.F)
         val cs =
           add_sintros [("negative", rule)]
             clasetLib.empty_cs
         val goal = ([], target)
       in
         case first_step safe_step cs goal of
             NONE => false
           | SOME (record, node) =>
               let
                 val child = the_singleton (clasetGoal.goals node)
               in
                 List.null (#asl child) andalso
                 Term.aconv (#w child) negative andalso
                 valid_step goal (record, node)
               end
       end)

val _ =
  test
    ("elim lookup dedups tags but keeps positional alternatives",
     fn () =>
       let
         val disjunction = boolSyntax.mk_disj (goal_p, goal_q)
         val goal = ([disjunction, disjunction], goal_r)
         val cs =
           clasetLib.add_selims [("or", boolTheory.OR_ELIM_THM)]
             clasetLib.empty_cs
         val sequence =
           safe_step cs (clasetGoal.from_goal goal, 1)
         fun drain results remaining =
           case seq.cases remaining of
               NONE => List.rev results
             | SOME (result, rest) => drain (result :: results) rest
         val results = drain [] sequence
       in
         length results = 2 andalso
         List.all (valid_step goal) results
       end)

val _ =
  test
    ("rule validations normalize local theorem hypotheses",
     fn () =>
       let
         val x = Term.mk_var ("hyp_close_x", bool_ty)
         val f = Term.mk_var ("hyp_close_f", bool_ty --> bool_ty)
         val h = Term.mk_var ("hyp_close_h", bool_ty --> bool_ty)
         val eta = Term.mk_abs (x, Term.mk_comb (f, x))
         val abstraction =
           Term.mk_abs (h, boolSyntax.mk_eq (h, f))
         val assumption = Term.mk_comb (abstraction, eta)
         val rule = Drule.ADD_ASSUM assumption boolTheory.TRUTH
         val cs =
           add_sintros [("local", rule)] clasetLib.empty_cs
         val goal = ([assumption], boolSyntax.T)
       in
         case first_step safe_step cs goal of
             NONE => false
           | SOME result => valid_step goal result
       end)

val _ =
  test
    ("GEN step records its eigenvariable and valid evidence",
     fn () =>
       let
         val x = Term.mk_var ("step_gen_x", bool_ty)
         val predicate =
           Term.mk_var ("step_gen_predicate", bool_ty --> bool_ty)
         val goal =
           ([], boolSyntax.mk_forall
             (x, Term.mk_comb (predicate, x)))
       in
         case first_step safe_step clasetLib.empty_cs goal of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.Gen => valid_step goal (record, node)
                  | _ => false)
       end)

fun same_goal ((asl1, w1), (asl2, w2)) =
  boolSyntax.goal_eq (asl1, w1) (asl2, w2)

fun same_goals left right = ListPair.allEq same_goal (left, right)

fun tactic_fails tactic goal =
  (ignore (tactic goal (Context.snapshot())); false)
  handle HOL_ERR _ => true

fun tactic_error_message tactic goal =
  (ignore (tactic goal (Context.snapshot())); NONE)
  handle HOL_ERR error => SOME (Feedback.message_of error)

val classical_marker_entry_points =
  [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC,
   classicalLib.SAFE_STEP_TAC, classicalLib.CLARIFY_STEP_TAC,
   classicalLib.STEP_TAC, classicalLib.SLOW_STEP_TAC,
   classicalLib.INST_STEP_TAC, classicalLib.FAST_TAC,
   classicalLib.SLOW_TAC, classicalLib.BEST_TAC,
   classicalLib.SLOW_BEST_TAC, classicalLib.FIRST_BEST_TAC,
   classicalLib.ASTAR_TAC, classicalLib.SLOW_ASTAR_TAC,
   classicalLib.DEEPEN_TAC]

val _ =
  test
    ("classical tactics clearly reject Simp and Iff markers",
     fn () =>
       let
         val goal = ([], boolSyntax.T)
         fun rejected (marker, expected) =
           List.all
             (fn entry_point =>
                tactic_error_message (entry_point [marker]) goal =
                  SOME expected)
             classical_marker_entry_points
       in
         rejected
           (clasetLib.Simp boolTheory.TRUTH,
            "Simp marker requires a tactic with a simpset") andalso
         rejected
           (clasetLib.Iff boolTheory.TRUTH,
            "Iff marker requires a tactic with a simpset")
       end)

val _ =
  test
    ("SAFE_TAC saturates implication and conjunction in premise order",
     fn () =>
       let
         val goal =
           ([], boolSyntax.mk_imp
             (goal_p, boolSyntax.mk_conj (goal_q, goal_r)))
         val (residues, _) =
           test_valid
             (classicalLib.SAFE_TAC
               [clasetLib.SIntro boolTheory.AND_INTRO_THM]) goal
         val expected = [([], goal_q), ([], goal_r)]
       in
         same_goals residues expected
       end)

val _ =
  test
    ("SAFE_TAC validates an eta-reduced EXISTS major in match mode",
     fn () =>
       let
         val bound = Term.mk_var ("safe_eta_bound", Type.ind)
         val predicate =
           Term.mk_var ("safe_eta_predicate", Type.ind --> bool_ty)
         val target = Term.mk_var ("safe_eta_target", bool_ty)
         val major =
           boolSyntax.mk_exists
             (bound, Term.mk_comb (predicate, bound))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) ([major], target)
       in
         case residues of
             [([assumption], conclusion)] =>
               let val (head, arguments) = strip_comb assumption
               in
                 Term.aconv head predicate andalso
                 length arguments = 1 andalso
                 (* The existential elimination's minor premise already
                    concludes the rule's conclusion, so the classical form
                    adds no negated goal and the target survives the step. *)
                 Term.aconv conclusion target
               end
           | _ => false
       end)

(* src/HOL/Product_Type.thy:659 @ Isabelle2025-2 installs [split_conv_tac]
   as a safe claset wrapper: a tupled abstraction applied to a pair, in an
   assumption or the conclusion, is reduced before any safe rule is tried.
   Isabelle's safe_tac closes this goal; without the reduction the
   equality substitutes the redex and the residue is left. *)
val _ =
  test
    ("SAFE_TAC reduces a tupled abstraction applied to a pair",
     fn () =>
       let
         val goal =
           ([] : term list,
            ``(\(a:num, b:num). a) (x, y) = z ==> x = z``)
       in
         null (#1 (test_valid (classicalLib.SAFE_TAC []) goal))
       end)

val _ =
  test
    ("SAFE_TAC discharges an assumption the caller posed contracted",
     fn () =>
       let
         val predicate =
           Term.mk_var ("safe_contracted_predicate", Type.ind --> bool_ty)
         val target =
           Term.mk_var ("safe_contracted_target", Type.ind --> bool_ty)
         fun contract predicate =
           Term.mk_comb
             (Term.inst [Type.alpha |-> Type.ind] boolSyntax.universal,
              predicate)
         val assumption = contract predicate
         val conclusion = contract target
         (* The entry spells a contracted binder out, so the proof states
            the assumption spelled out while the caller's goal assumes it
            contracted; a validation that discharges only the spelling it
            entered with leaves the other one a hypothesis. *)
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) ([assumption], conclusion)
       in
         length residues = 1
       end)

val _ =
  test
    ("CLARIFY_TAC leaves a genuinely branching conjunction intact",
     fn () =>
       let
         val conjunction = boolSyntax.mk_conj (goal_q, goal_r)
         val goal = ([], boolSyntax.mk_imp (goal_p, conjunction))
         val (residues, _) =
           test_valid
             (classicalLib.CLARIFY_TAC
               [clasetLib.SIntro boolTheory.AND_INTRO_THM]) goal
       in
         same_goals residues [([], conjunction)]
       end)

val _ =
  test
    ("public step tactics perform one valid step",
     fn () =>
       let
         val implication = boolSyntax.mk_imp (goal_p, goal_q)
         val goal = ([], implication)
         val expected = [([goal_p], goal_q)]
         val (safe_goals, _) =
           test_valid (classicalLib.SAFE_STEP_TAC []) goal
         val (clarify_goals, _) =
           test_valid (classicalLib.CLARIFY_STEP_TAC []) goal
       in
         same_goals safe_goals expected andalso
         same_goals clarify_goals expected
       end)

val _ =
  test
    ("safe and clarify tactics fail exactly when nothing changes",
     fn () =>
       let val goal = ([], goal_p)
       in
         tactic_fails (classicalLib.SAFE_TAC []) goal andalso
         tactic_fails (classicalLib.CLARIFY_TAC []) goal andalso
         tactic_fails (classicalLib.SAFE_STEP_TAC []) goal andalso
         tactic_fails (classicalLib.CLARIFY_STEP_TAC []) goal
       end)

(* Inserting a fact changes the goal, so the invocation has made progress
   even when the engine then finds no step; discarding the fact would fail
   an invocation that did change something. *)
val _ =
  test
    ("safe and clarify tactics keep an inserted fact when nothing steps",
     fn () =>
       let
         val theorem = boolTheory.TRUTH
         val goal = ([], goal_p)
         val expected = [([concl theorem], goal_p)]
         fun residues tactic =
           #1 (test_valid (tactic [theorem]) goal)
       in
         same_goals (residues classicalLib.SAFE_TAC) expected andalso
         same_goals (residues classicalLib.CLARIFY_TAC) expected
       end)

val _ =
  test
    ("an unmarked theorem is visible in non-closing tactic residues",
     fn () =>
       let
         val residue_fact = concl boolTheory.TRUTH
         val theorem = boolTheory.TRUTH
         val goal = ([], boolSyntax.mk_conj (goal_p, goal_q))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC [theorem]) goal
       in
         same_goals residues
           [([residue_fact], goal_p), ([residue_fact], goal_q)]
       end)

val _ =
  test
    ("per-invocation claset changes never leak",
     fn () =>
       let
         fun global_rule_names () =
           map (fn (_, (name, _)) => name)
             (clasetLib.rules_of (clasetLib.the_claset ()))
         val initial_names = global_rule_names ()
         val a = Term.mk_var ("leak_a", Type.ind)
         val p = Term.mk_var ("leak_p", Type.ind --> Type.bool)
         val pa = mk_comb (p, a)
         val disjunction = boolSyntax.mk_disj (pa, boolSyntax.F)
         val local_rule = DISCH pa (DISJ1 (ASSUME pa) boolSyntax.F)
         val marker = clasetLib.SIntro local_rule
         val success_goal = ([pa], disjunction)
         val tactic = classicalLib.SAFE_TAC [marker]
       in
         null (#1 (test_valid tactic success_goal)) andalso
         initial_names = global_rule_names () andalso
         tactic_fails tactic ([], goal_p) andalso
         initial_names = global_rule_names ()
       end)

(* Golden safe-cascade ordering. *)

fun step_gives cs goal expected_kind expected_goals =
  case first_step safe_step cs goal of
      NONE => false
    | SOME (record, node) =>
        expected_kind (clasetStep.kind_of record) andalso
        same_goals (rendered_goals node) expected_goals andalso
        valid_step goal (record, node)

val phase1_a = Term.mk_var ("phase1_a", Type.ind)
val phase1_p = Term.mk_var ("phase1_p", Type.ind --> Type.bool)
val phase1_q = Term.mk_var ("phase1_q", Type.ind --> Type.bool)
val phase1_r = Term.mk_var ("phase1_r", Type.ind --> Type.bool)
val phase1_pa = mk_comb (phase1_p, phase1_a)
val phase1_qa = mk_comb (phase1_q, phase1_a)
val phase1_ra = mk_comb (phase1_r, phase1_a)
val phase1_x = Term.mk_var ("phase1_x", Type.ind)
val phase1_c = boolSyntax.mk_arb Type.ind
val phase1_eq = boolSyntax.mk_eq (phase1_x, phase1_c)

val cascade_cs =
  add_sintros
    [("cascade-truth", boolTheory.TRUTH),
     ("cascade-and", boolTheory.AND_INTRO_THM)]
    clasetLib.empty_cs

val _ =
  test
    ("safe cascade slot 1 closes by assumption with exact residue",
     fn () =>
       step_gives cascade_cs ([phase1_pa], phase1_pa)
         (fn clasetStep.Assumption 1 => true | _ => false) [])

val _ =
  test
    ("safe cascade slot 2 performs modus ponens before later slots",
     fn () =>
       let
         val implication = boolSyntax.mk_imp (phase1_pa, phase1_qa)
         val goal = ([phase1_pa, implication], phase1_ra)
         val expected = [([phase1_qa, phase1_pa], phase1_ra)]
       in
         step_gives cascade_cs goal
           (fn clasetStep.ModusPonens
                 {implication = 2, antecedent = 1} => true
             | _ => false)
           expected
       end)

val _ =
  test
    ("indexed safe closure preserves alpha-equivalent assumption order",
     fn () =>
       let
         val x = mk_var ("closure_x", Type.ind)
         val y = mk_var ("closure_y", Type.ind)
         fun all v =
           boolSyntax.mk_forall
             (v, boolSyntax.mk_conj (mk_comb (phase1_p, v), phase1_pa))
         val ax = all x
         val ay = all y
         val negatives =
           [ax, boolSyntax.mk_neg ay, ay, boolSyntax.mk_neg ax]
         val implications =
           [ax, boolSyntax.mk_imp (ay, phase1_qa), ay,
            boolSyntax.mk_imp (ax, phase1_qa),
            boolSyntax.mk_neg phase1_pa, boolSyntax.mk_neg phase1_qa]
         fun positions select assumptions =
           let
             val goal = (assumptions, phase1_ra)
             val steps = seq.take 5 (safe_step cascade_cs
               (clasetGoal.from_goal goal, 1))
           in
             if length steps = 4 andalso List.all (valid_step goal) steps then
               List.mapPartial (select o clasetStep.kind_of o #1) steps
             else []
           end
         fun contradiction (clasetStep.Contradiction positions) =
               SOME positions
           | contradiction _ = NONE
         fun mp (clasetStep.ModusPonens {implication, antecedent}) =
               SOME (implication, antecedent)
           | mp _ = NONE
         val expected = [(2, 1), (2, 3), (4, 1), (4, 3)]
       in
         positions contradiction negatives = expected andalso
         positions mp implications = expected
       end)

val _ =
  test
    ("safe assumption alternatives keep their order and precedence",
     fn () =>
       let
         val x = mk_var ("safe_closure_x", bool_ty)
         val f = mk_var ("safe_closure_f", bool_ty --> bool_ty)
         val g = mk_var ("safe_closure_g", bool_ty --> bool_ty)
         val target = boolSyntax.mk_eq (f, g)
         val eta = boolSyntax.mk_eq (mk_abs (x, mk_comb (f, x)), g)
         val goal = ([phase1_pa, eta, boolSyntax.mk_neg phase1_pa, target],
                     target)
         val steps = seq.take 3
           (safe_step cascade_cs (clasetGoal.from_goal goal, 1))
       in
         (case map (clasetStep.kind_of o #1) steps of
              [clasetStep.Assumption 2, clasetStep.Assumption 4] => true
            | _ => false) andalso
         List.all (valid_step goal) steps
       end)

val _ =
  test
    ("lookup spellings follow beta reductions after instantiation",
     fn () =>
       let
         val residue = ``\x:ind. x IN (lookup_f x : ind -> bool)``
         val (meta, pending) =
           clasetMeta.new_meta {allow = [], ty = type_of residue}
             clasetMeta.empty
         val store = the_store (clasetMeta.bind (meta, residue) pending)
         val exposed = mk_comb (meta, phase1_a)
         val unused = mk_var ("unused", Type.bool)
         val erased = mk_comb (mk_abs (unused, phase1_pa), exposed)
         val goal = {params = [], asl = [erased, exposed], w = exposed}
         fun expected tm =
           let fun spell conv = boolSyntax.rhs (concl (conv tm))
           in
             Lib.op_mk_set aconv
               [tm, spell clasetNorm.membership_conv,
                spell clasetNorm.crossed_conv,
                spell clasetNorm.lookup_applied_conv]
           end
         fun check use_size =
           let
             val node = create_node
               {goals = [goal], store = store, level = 0}
             val _ = if use_size then ignore (clasetGoal.size node) else ()
             val {conclusion, assumptions} = clasetGoal.lookup_spellings node 1
             val (asl, w) = clasetGoal.render node 1
             val (head, _) = strip_comb w
             fun same left right =
               ListPair.allEq (uncurry aconv) (left, right)
           in
             same_const head boolSyntax.IN_tm andalso
             aconv (hd asl) phase1_pa andalso
             same conclusion (expected w) andalso
             ListPair.allEq (uncurry same) (assumptions, map expected asl)
           end
       in
         check false andalso check true
       end)

val _ =
  test
    ("alpha-variant formulas are spelt with their own bound variables",
     fn () =>
       let
         val set = mk_var ("s", Type.ind --> Type.bool)
         fun everything name =
           let val bound = mk_var (name, Type.ind)
           in
             boolSyntax.mk_forall (bound,
               Term.list_mk_comb
                 (Term.inst [Type.alpha |-> Type.ind] boolSyntax.IN_tm,
                  [bound, set]))
           end
         fun goal name =
           {params = [], asl = [everything name], w = boolSyntax.T}
         val node =
           create_node
             {goals = [goal "x", goal "y"], store = clasetMeta.empty,
              level = 0}
         fun spelt pos =
           case #assumptions (clasetGoal.lookup_spellings node pos) of
               [forms] => forms
             | _ => []
         fun applied tm =
           boolSyntax.rhs (concl (clasetNorm.lookup_applied_conv tm))
         fun spells name forms =
           List.exists (Term.identical (applied (everything name))) forms
       in
         spells "x" (spelt 1) andalso spells "y" (spelt 2)
       end)

(* A set the search has yet to choose is looked up first as a membership:
   applied, the unknown would meet every rule about anything of one
   argument. *)
val _ =
  test
    ("a membership in an unknown set is looked up as a membership",
     fn () =>
       let
         val (meta, pending) =
           clasetMeta.new_meta {allow = [], ty = Type.ind --> Type.bool}
             clasetMeta.empty
         val store = pending
         val membership =
           Term.list_mk_comb
             (Term.inst [Type.alpha |-> Type.ind] boolSyntax.IN_tm,
              [phase1_a, meta])
         val goal = {params = [], asl = [membership], w = membership}
         val node =
           create_node {goals = [goal], store = store, level = 0}
         val {conclusion, assumptions} = clasetGoal.lookup_spellings node 1
       in
         case (conclusion, assumptions) of
             ([only], [[assumed]]) =>
               aconv only membership andalso aconv assumed membership
           | _ => false
       end)

val _ =
  test
    ("safe cascade slot 3 applies a safe zero-premise rule",
     fn () =>
       step_gives cascade_cs ([], boolSyntax.T)
         (fn clasetStep.RuleApplication {elim = false, ...} => true
           | _ => false)
         [])

val _ =
  test
    ("DISCH occupies the built-in position before hyp substitution",
     fn () =>
       let
         val goal =
           ([phase1_eq], boolSyntax.mk_imp (phase1_pa, phase1_qa))
         val expected = [([phase1_pa, phase1_eq], phase1_qa)]
       in
         step_gives cascade_cs goal
           (fn clasetStep.Disch => true | _ => false) expected
       end)

val _ =
  test
    ("GEN occupies the built-in position before hyp substitution",
     fn () =>
       let
         val quantified =
           boolSyntax.mk_forall
             (phase1_x, Term.mk_comb (phase1_p, phase1_x))
         val goal = ([phase1_eq], quantified)
       in
         case first_step safe_step cascade_cs goal of
             NONE => false
           | SOME (record, node) =>
               (case (clasetStep.kind_of record, rendered_goals node) of
                    (clasetStep.Gen, [(asms, body)]) =>
                      let val fresh = rand body
                      in
                        same_goals [(asms, body)]
                          [([phase1_eq], mk_comb (phase1_p, fresh))]
                        andalso
                        not (Term.aconv fresh phase1_x)
                        andalso valid_step goal (record, node)
                      end
                  | _ => false)
       end)

(* src/HOL/Product_Type.thy:518 @ Isabelle2025-2 installs [split_all_tac]
   as a safe claset wrapper, so a product parameter is replaced by one
   parameter per component before any safe rule is tried.  The universal
   here is the parameter, and its own introduction must not get there
   first. *)
val _ =
  test
    ("a paired universal splits before the built-in introduction",
     fn () =>
       let
         val paired =
           Term.mk_var ("phase1_pair",
             pairSyntax.mk_prod (Type.ind, Type.ind) --> Type.bool)
         val bound =
           Term.mk_var ("phase1_v",
             pairSyntax.mk_prod (Type.ind, Type.ind))
         val goal =
           ([], boolSyntax.mk_forall (bound, mk_comb (paired, bound)))
       in
         case first_step safe_step cascade_cs goal of
             NONE => false
           | SOME (record, node) =>
               (case (clasetStep.kind_of record, rendered_goals node) of
                    (clasetStep.SplitPaired, [(_, split)]) =>
                      let
                        val (left, body) = boolSyntax.dest_forall split
                        val (right, _) = boolSyntax.dest_forall body
                      in
                        Type.compare (type_of left, Type.ind) = EQUAL
                        andalso
                        Type.compare (type_of right, Type.ind) = EQUAL
                        andalso valid_step goal (record, node)
                      end
                  | _ => false)
       end)

(* Isabelle's split_all_tac (src/HOL/Product_Type.thy:493 @ Isabelle2025-2)
   splits the subgoal's parameters, and a HOL4 subgoal states its
   conclusion for every free variable it carries, so a product-typed free
   variable is one too even where no universal is left to strip. *)
val _ =
  test
    ("a product free variable splits like a parameter",
     fn () =>
       let
         val pair_type = pairSyntax.mk_prod (Type.ind, Type.ind)
         val paired =
           Term.mk_var ("phase1_free_pair", pair_type --> Type.bool)
         val free = Term.mk_var ("phase1_free_v", pair_type)
         val goal = ([], mk_comb (paired, free))
       in
         case first_step safe_step cascade_cs goal of
             NONE => false
           | SOME (record, node) =>
               (case (clasetStep.kind_of record, rendered_goals node) of
                    (clasetStep.SplitPaired, [(_, split)]) =>
                      not (List.exists (aconv free) (free_vars split))
                      andalso valid_step goal (record, node)
                  | _ => false)
       end)

(* A metavariable is not a parameter: it stands for the schematic variable
   Isabelle's split never reaches, and taking it apart would commit the
   search to a pair before it has chosen the witness. *)
val _ =
  test
    ("a product metavariable is not split",
     fn () =>
       let
         val pair_type = pairSyntax.mk_prod (Type.ind, Type.ind)
         val paired =
           Term.mk_var ("phase1_meta_pair", pair_type --> Type.bool)
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = pair_type} clasetMeta.empty
         val node =
           create_node
             {goals = [{params = [], asl = [], w = mk_comb (paired, meta)}],
              store = store, level = 0}
       in
         not (Option.isSome
           (seq.cases (safe_step cascade_cs (node, 1))))
       end)

val _ =
  test
    ("safe cascade slot 4 saturates hypothesis substitution",
     fn () =>
       let val goal = ([phase1_eq], mk_comb (phase1_p, phase1_x))
       in
         step_gives cascade_cs goal
           (fn clasetStep.HypSubst => true | _ => false)
           [([], mk_comb (phase1_p, phase1_c))]
       end)

val _ =
  test
    ("safe cascade slot 5 applies a positive-premise safe rule",
     fn () =>
       let
         val goal = ([], boolSyntax.mk_conj (phase1_pa, phase1_qa))
         val expected = [([], phase1_pa), ([], phase1_qa)]
       in
         step_gives cascade_cs goal
           (fn clasetStep.RuleApplication {elim = false, ...} => true
             | _ => false)
           expected
       end)

(* CLARIFY_TAC restrictions and bimatch2. *)

fun three_premise_intro () =
  let
    val p = Term.mk_var ("three_p", Type.bool)
    val q = Term.mk_var ("three_q", Type.bool)
    val r = Term.mk_var ("three_r", Type.bool)
    val body = CONJ (ASSUME p) (CONJ (ASSUME q) (ASSUME r))
  in
    GENL [p, q, r] (DISCH p (DISCH q (DISCH r body)))
  end

val _ =
  test
    ("CLARIFY accepts weight 1 and asserts its exact residue",
     fn () =>
       let
         val iff = boolSyntax.mk_eq (phase1_qa, phase1_pa)
         val intro = fst (EQ_IMP_RULE (ASSUME iff))
         val cs =
           add_sintros [("clarify-one", intro)] clasetLib.empty_cs
         val goal = ([iff], phase1_pa)
       in
         case first_step (clasetStep.clarify_step_in (Context.snapshot ()))
                cs goal of
             NONE => false
           | SOME (record, node) =>
               same_goals (rendered_goals node)
                 [([iff], phase1_qa)] andalso
               valid_step goal (record, node)
       end)

val _ =
  test
    ("CLARIFY rejects rules of weight 3",
     fn () =>
       let
         val cs =
           add_sintros
             [("clarify-three", three_premise_intro ())]
             clasetLib.empty_cs
         val target =
           boolSyntax.mk_conj
             (phase1_pa, boolSyntax.mk_conj (phase1_qa, phase1_ra))
       in
         not (Option.isSome
           (first_step (clasetStep.clarify_step_in (Context.snapshot ()))
              cs ([], target)))
       end)

val _ =
  test
    ("CLARIFY bimatch2 closes the left branch exactly",
     fn () =>
       let
         val cs =
           add_sintros
             [("clarify-and", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val goal =
           ([phase1_pa], boolSyntax.mk_conj (phase1_pa, phase1_qa))
       in
         case first_step (clasetStep.clarify_step_in (Context.snapshot ()))
                cs goal of
             NONE => false
           | SOME (record, node) =>
               same_goals (rendered_goals node)
                 [([phase1_pa], phase1_qa)] andalso
               valid_step goal (record, node)
       end)

val _ =
  test
    ("CLARIFY bimatch2 closes the right branch exactly",
     fn () =>
       let
         val cs =
           add_sintros
             [("clarify-and", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val goal =
           ([phase1_qa], boolSyntax.mk_conj (phase1_pa, phase1_qa))
       in
         case first_step (clasetStep.clarify_step_in (Context.snapshot ()))
                cs goal of
             NONE => false
           | SOME (record, node) =>
               same_goals (rendered_goals node)
                 [([phase1_qa], phase1_pa)] andalso
               valid_step goal (record, node)
       end)

val _ =
  test
    ("CLARIFY bimatch2 accepts a matching-contradiction branch",
     fn () =>
       let
         val negated = boolSyntax.mk_neg phase1_pa
         val disjunction = boolSyntax.mk_disj (phase1_pa, phase1_qa)
         val cs =
           clasetLib.add_selims
             [("clarify-or", boolTheory.OR_ELIM_THM)]
             clasetLib.empty_cs
         val goal = ([negated, disjunction], phase1_ra)
         val expected = [([phase1_qa, negated], phase1_ra)]
       in
         case first_step (clasetStep.clarify_step_in (Context.snapshot ()))
                cs goal of
             NONE => false
           | SOME (record, node) =>
               same_goals (rendered_goals node) expected andalso
               valid_step goal (record, node)
       end)

val _ =
  test
    ("CLARIFY leaves an unclosable conjunction conclusion untouched",
     fn () =>
       let
         val target = boolSyntax.mk_conj (phase1_pa, phase1_qa)
         val goal = ([], target)
         val (residues, _) =
           test_valid
             (Tactical.TRY
               (classicalLib.CLARIFY_TAC
                 [clasetLib.SIntro boolTheory.AND_INTRO_THM]))
             goal
       in
         same_goals residues [goal]
       end)

(* SAFE_TAC against the seed claset. *)

val _ =
  test
    ("seed SAFE_TAC splits conjunctions with exact residues",
     fn () =>
       let
         val goal = ([], boolSyntax.mk_conj (phase1_pa, phase1_qa))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         same_goals residues [([], phase1_pa), ([], phase1_qa)]
       end)

val _ =
  test
    ("SAFE_TAC keeps a known universal intact under conjunction",
     fn () =>
       let
         val given = ``!x y:num. (R:num->num->bool) x y``
         val goal = ([``C:bool``, given],
                     ``C /\ !u w:num. (R:num->num->bool) u w``)
         val (gs, validate) = test_valid (classicalLib.SAFE_TAC []) goal
       in
         null gs andalso aconv (concl (validate [])) (#2 goal)
       end)

val _ =
  test
    ("seed SAFE_TAC eliminates a conjunctive assumption exactly",
     fn () =>
       let
         val conjunction = boolSyntax.mk_conj (phase1_pa, phase1_qa)
         val goal = ([], boolSyntax.mk_imp (conjunction, phase1_ra))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         same_goals residues [([phase1_qa, phase1_pa], phase1_ra)]
       end)

val _ =
  test
    ("seed SAFE_TAC handles universal introduction and implication",
     fn () =>
       let
         val body =
           boolSyntax.mk_imp
             (mk_comb (phase1_p, phase1_x),
              mk_comb (phase1_p, phase1_x))
         val goal = ([], boolSyntax.mk_forall (phase1_x, body))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         List.null residues
       end)

(* [iffI] instantiated at [(!x. A x) <=> !x. B x] states its premises
   with the predicates contracted, [$! A ==> $! B]; the safe step takes
   that universal apart as it does [!x. B x]. *)
val _ =
  test
    ("seed SAFE_TAC takes apart a universal spelt [$! P]",
     fn () =>
       let
         val predicate_type = Type.alpha --> Type.bool
         val A = mk_var ("A", predicate_type)
         val B = mk_var ("B", predicate_type)
         val x = mk_var ("x", Type.alpha)
         fun every P = boolSyntax.mk_forall (x, mk_comb (P, x))
         val goal = ([], boolSyntax.mk_eq (every A, every B))
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         length residues = 2 andalso
         List.all (fn (_, conclusion) => is_var (rator conclusion))
           residues
       end)

val _ =
  test
    ("seed SAFE_TAC applies safe disjunction introduction exactly",
     fn () =>
       let
         val target = boolSyntax.mk_disj (phase1_pa, phase1_qa)
         val goal = ([], target)
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         same_goals residues
           [([boolSyntax.mk_neg phase1_qa], phase1_pa)]
       end)

val _ =
  test
    ("seed SAFE_TAC never applies unsafe universal elimination",
     fn () =>
       let
         val universal =
           boolSyntax.mk_forall
             (phase1_x, mk_comb (phase1_p, phase1_x))
         val goal = ([universal], phase1_pa)
         val (residues, _) =
           test_valid
             (Tactical.TRY (classicalLib.SAFE_TAC [])) goal
       in
         same_goals residues [goal]
       end)

val _ =
  test
    ("seed SAFE_TAC never instantiates EXISTS_INTRO_THM",
     fn () =>
       let
         val existential =
           boolSyntax.mk_exists
             (phase1_x, mk_comb (phase1_p, phase1_x))
         val goal = ([phase1_pa], existential)
         val (residues, _) =
           test_valid
             (Tactical.TRY (classicalLib.SAFE_TAC [])) goal
       in
         same_goals residues [goal]
       end)

(* Failure, markers, wrappers, and state isolation. *)

val _ =
  test
    ("SAFE_TAC and CLARIFY_TAC fail on no change and TRY keeps the goal",
     fn () =>
       let
         val goal = ([], phase1_pa)
         val (safe_goals, _) =
           test_valid
             (Tactical.TRY (classicalLib.SAFE_TAC [])) goal
         val (clarify_goals, _) =
           test_valid
             (Tactical.TRY (classicalLib.CLARIFY_TAC [])) goal
       in
         tactic_fails (classicalLib.SAFE_TAC []) goal andalso
         tactic_fails (classicalLib.CLARIFY_TAC []) goal andalso
         same_goals safe_goals [goal] andalso
         same_goals clarify_goals [goal]
       end)

fun marker_consumed marker =
  let val (_, leftovers) =
    clasetLib.process_claset_tags [marker] clasetLib.empty_cs
  in List.null leftovers end

val _ =
  test
    ("classical marker vocabulary is consumed and generic tags pass",
     fn () =>
       let
         val consumed =
           [clasetLib.SIntro boolTheory.AND_INTRO_THM,
            clasetLib.Intro boolTheory.EQ_EXT,
            clasetLib.SElim boolTheory.OR_ELIM_THM,
            clasetLib.Elim clasetSeedTheory.FORALL_ELIM_THM,
            clasetLib.SDest double_neg_dest,
            clasetLib.Dest clasetSeedTheory.FORALL_ELIM_THM,
            clasetLib.Del "not-present"]
         val passthrough =
           [markerLib.Cong boolTheory.TRUTH,
            markerLib.Split boolTheory.OR_CLAUSES,
            markerLib.Excl "simp-rule",
            markerLib.ExclX "rule:simp-rule"]
         val (_, leftovers) =
           clasetLib.process_claset_tags passthrough clasetLib.empty_cs
       in
         List.all marker_consumed consumed andalso
         ListPair.allEq
           (fn (left, right) => Term.aconv (concl left) (concl right))
           (leftovers, passthrough)
       end)

val _ =
  test
    ("generic Excl passes through without deleting a seed rule",
     fn () =>
       let
         val goal = ([], boolSyntax.mk_conj (phase1_pa, phase1_qa))
         val (residues, _) =
           test_valid
             (classicalLib.SAFE_TAC
               [markerLib.Excl "bool$AND_INTRO_THM"])
             goal
       in
         same_goals residues [([], phase1_pa), ([], phase1_qa)]
       end)

val _ =
  test
    ("classical tactics discard Split and ExclX without a simpset",
     fn () =>
       let
         val goal = ([], boolSyntax.mk_conj (phase1_pa, phase1_qa))
         val controls =
           [markerLib.Split boolTheory.OR_CLAUSES,
            markerLib.ExclX "rule:bool.AND_INTRO_THM"]
         val (residues, _) =
           test_valid (classicalLib.SAFE_TAC controls) goal
       in
         same_goals residues [([], phase1_pa), ([], phase1_qa)]
       end)

val _ =
  test
    ("FAST_TAC unwraps and inserts a Once-wrapped theorem",
     fn () =>
       let
         val theorem = combinTheory.I_THM
         val goal = ([], concl theorem)
       in
         tactic_fails (classicalLib.FAST_TAC []) goal andalso
         not
           (tactic_fails
             (classicalLib.FAST_TAC [BoundedRewrites.Once theorem])
             goal)
       end)

val _ =
  test
    ("FAST_TAC honors Abbr controls before classical search",
     fn () =>
       let
         val abbreviation = "classical_abbreviated_p"
         val abbreviated =
           Term.mk_var (abbreviation, Type.bool)
         val goal =
           ([markerSyntax.mk_abbrev (abbreviation, phase1_pa), phase1_pa],
            abbreviated)
       in
         tactic_fails (classicalLib.FAST_TAC []) goal andalso
         not
           (tactic_fails
             (classicalLib.FAST_TAC
               [markerLib.Abbr [QUOTE abbreviation]]) goal)
       end)

val _ =
  test
    ("Del is consumed and removes a seed rule for one invocation",
     fn () =>
       let
         val goal = ([], boolSyntax.mk_conj (phase1_pa, phase1_qa))
         val (residues, _) =
           test_valid
             (Tactical.TRY
               (classicalLib.SAFE_TAC
                 [clasetLib.Del "bool$AND_INTRO_THM"]))
             goal
         val (after, _) =
           test_valid (classicalLib.SAFE_TAC []) goal
       in
         same_goals residues [goal] andalso
         same_goals after [([], phase1_pa), ([], phase1_qa)]
       end)

fun safe_before tactic base =
  NTactical.NORELSE (NTactical.LIFT tactic, base)

val _ =
  test
    ("safe wrappers compose newest innermost with ORELSE commitment",
     fn () =>
       let
         val left = boolSyntax.mk_imp (phase1_pa, phase1_pa)
         val right = boolSyntax.mk_imp (phase1_qa, phase1_qa)
         val target = boolSyntax.mk_conj (left, right)
         val left_thm = DISCH phase1_pa (ASSUME phase1_pa)
         val right_thm = DISCH phase1_qa (ASSUME phase1_qa)
         val target_thm = CONJ left_thm right_thm
         val cs =
           clasetLib.add_safe_wrapper
             ("new", safe_before (Tactic.ACCEPT_TAC target_thm))
             (clasetLib.add_safe_wrapper
               ("old", safe_before Tactic.CONJ_TAC)
               clasetLib.empty_cs)
         val goal = ([], target)
       in
         case first_step safe_step cs goal of
             NONE => false
           | SOME (record, node) =>
               (case clasetStep.kind_of record of
                    clasetStep.Wrapper =>
                      same_goals (rendered_goals node)
                        [([], left), ([], right)] andalso
                      valid_step goal (record, node)
                  | _ => false)
       end)

(* The materialized hypothesis-substitution slot. *)

val phase1_y = Term.mk_var ("phase1_y", Type.ind)
val phase1_f = Term.mk_var ("phase1_f", Type.ind --> Type.ind)

val _ =
  test
    ("hyp-subst saturates a chain in one safe step",
     fn () =>
       let
         val first = boolSyntax.mk_eq (phase1_x, phase1_c)
         val second = boolSyntax.mk_eq (phase1_y, phase1_x)
         val goal =
           ([first, second], mk_comb (phase1_p, phase1_y))
       in
         step_gives clasetLib.empty_cs goal
           (fn clasetStep.HypSubst => true | _ => false)
           [([], mk_comb (phase1_p, phase1_c))]
       end)

val _ =
  test
    ("hyp-subst refuses both orientations of an occurs-check cycle",
     fn () =>
       let
         val fx = mk_comb (phase1_f, phase1_x)
         val left = boolSyntax.mk_eq (phase1_x, fx)
         val right = boolSyntax.mk_eq (fx, phase1_x)
         fun refuses equality =
           not (Option.isSome
             (first_step safe_step clasetLib.empty_cs
               ([equality], phase1_pa)))
       in
         refuses left andalso refuses right
       end)

val _ =
  test
    ("hyp-subst deletes reflexive equalities",
     fn () =>
       let
         val reflexive = boolSyntax.mk_eq (phase1_x, phase1_x)
         val goal = ([reflexive], mk_comb (phase1_p, phase1_x))
       in
         step_gives clasetLib.empty_cs goal
           (fn clasetStep.HypSubst => true | _ => false)
           [([], mk_comb (phase1_p, phase1_x))]
       end)

val _ =
  test
    ("hyp-subst keeps HOL4 positive and negative bool-atom extras",
     fn () =>
       let
         val atom_p = Term.mk_var ("hyp_atom_p", Type.bool)
         val atom_q = Term.mk_var ("hyp_atom_q", Type.bool)
         val goal =
           ([atom_p, boolSyntax.mk_neg atom_q], phase1_ra)
       in
         step_gives clasetLib.empty_cs goal
           (fn clasetStep.HypSubst => true | _ => false)
           [([], phase1_ra)]
       end)

(* Unify-mode cascades and bounded depth selection. *)

fun drain_steps sequence =
  case seq.cases sequence of
      NONE => []
    | SOME (result, rest) => result :: drain_steps rest

val _ =
  test
    ("unify rule application leaves and records a witness metavariable",
     fn () =>
       let
         val witness = Term.mk_var ("unify_witness", Type.ind)
         val predicate =
           Term.mk_var ("unify_predicate", Type.ind --> Type.bool)
         val target =
           boolSyntax.mk_exists (witness, mk_comb (predicate, witness))
         val cs =
           add_intros
             [("unify-exists", clasetSeedTheory.EXISTS_INTRO_THM)]
             clasetLib.empty_cs
         val input = ([], target)
       in
         case first_step (clasetStep.step_in (Context.snapshot ())) cs input of
             NONE => false
           | SOME (record, node) =>
               let
                 val {terms, types} = clasetStep.created_of record
                 val (_, child_w) = the_singleton (rendered_goals node)
                 val unresolved =
                   clasetMeta.metas_of (clasetGoal.store node) child_w
               in
                 (case clasetStep.kind_of record of
                      clasetStep.RuleApplication {elim = false, ...} => true
                    | _ => false) andalso
                 not (List.null terms) andalso
                 not (List.null types) andalso
                 not (List.null unresolved)
               end
       end)

val _ =
  test
    ("inst0 assumption unifies the goal with an assumption",
     fn () =>
       let
         val proposition = Term.mk_var ("unify_assumption", Type.bool)
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val node =
           create_node
             {goals = [{params = [], asl = [proposition], w = meta}],
              store = store, level = 0}
       in
         case seq.cases
           (clasetStep.inst_step_in (Context.snapshot ()) clasetLib.empty_cs
              (node, 1))
         of
             NONE => false
           | SOME ((record, next), _) =>
               (case clasetStep.kind_of record of
                    clasetStep.Assumption 1 => true
                  | _ => false) andalso
               List.null (clasetGoal.goals next) andalso
               Term.aconv
                 (clasetMeta.norm (clasetGoal.store next) meta)
                 proposition
       end)

val _ =
  test
    ("inst0 APPEND keeps assumptions oldest first, then contradictions",
     fn () =>
       let
         val proposition = Term.mk_var ("append_proposition", Type.bool)
         val negative = boolSyntax.mk_neg proposition
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val node =
           create_node
             {goals =
                [{params = [], asl = [proposition, negative], w = meta}],
              store = store, level = 0}
         val results =
           drain_steps
             (clasetStep.inst_step_in (Context.snapshot ()) clasetLib.empty_cs
              (node, 1))
         val kinds = map (clasetStep.kind_of o #1) results
       in
         case kinds of
             [clasetStep.Assumption 2,
              clasetStep.Assumption 1,
              clasetStep.Contradiction (2, 1)] => true
           | _ => false
       end)

val _ =
  test
    ("slow_step_in APPEND keeps unsafe alternatives after inst_step",
     fn () =>
       let
         val witness = Term.mk_var ("slow_append_x", Type.ind)
         val predicate =
           Term.mk_var ("slow_append_p", Type.ind --> Type.bool)
         val proposition = Term.mk_var ("slow_append_q", Type.bool)
         val premise = concl (REFL (mk_comb (predicate, witness)))
         val safe_rule =
           GENL [predicate, witness]
             (DISCH premise boolTheory.TRUTH)
         val unsafe_rule =
           GEN proposition (DISCH proposition boolTheory.TRUTH)
         val cs =
           add_intros [("slow-unsafe", unsafe_rule)]
             (add_sintros [("slow-inst", safe_rule)]
               clasetLib.empty_cs)
         val node = clasetGoal.from_goal ([], boolSyntax.T)
         val fast =
           drain_steps
             (clasetStep.step_in (Context.snapshot ()) cs (node, 1))
         val slow =
           drain_steps
             (clasetStep.slow_step_in (Context.snapshot ()) cs (node, 1))
         fun child_target (_, result_node) =
           #2 (the_singleton (rendered_goals result_node))
         fun reflexive step =
           let val (l, r) = boolSyntax.dest_eq (child_target step)
           in is_comb l andalso aconv l r end
       in
         length fast = 1 andalso length slow = 2 andalso
         reflexive (hd fast) andalso reflexive (hd slow) andalso
         clasetMeta.is_meta (child_target (List.nth (slow, 1)))
       end)

(* The rung reads its alternatives guess-free first.  Read with
   unification, [¬¬t ⇒ t] takes the assumption metavariable for the
   negation its premise wants and leaves it standing for the negation of a
   new metavariable -- a guess the next expansion can guess again.
   [OR_INTRO_THM1] determines nothing the goal has not already fixed, and
   goes first, although a unifying step normally cuts the unsafe ones out
   altogether.  Its swapped form, which reads the same assumption
   metavariable as a disjunction, is a guess and waits with the other one:
   the order changes, the alternatives do not. *)
val guess_order_p = Term.mk_var ("guess_order_p", Type.bool)

val guess_order_cs =
  add_intros [("guess-order-free", boolTheory.OR_INTRO_THM1)]
    (add_sdests [("guess-order-guess", double_neg_dest)]
      clasetLib.empty_cs)

fun guess_order_node assumption store =
  create_node
    {goals =
       [{params = [], asl = [assumption],
         w = boolSyntax.mk_disj (guess_order_p, guess_order_p)}],
     store = store, level = 0}

fun guess_order_rules results =
  List.mapPartial
    (fn (record, _) =>
      case clasetStep.kind_of record of
          clasetStep.RuleApplication {original, ...} => SOME (concl original)
        | _ => NONE)
    results

fun guess_order_offered rung =
  let
    val (meta, store) =
      clasetMeta.new_meta {allow = [], ty = Type.bool} clasetMeta.empty
  in
    guess_order_rules
      (drain_steps
        (rung guess_order_cs
          (guess_order_node (boolSyntax.mk_neg meta) store, 1)))
  end

fun guess_order_expected rules =
  case rules of
      [free, guess, swapped] =>
        aconv free (concl boolTheory.OR_INTRO_THM1) andalso
        aconv guess (concl double_neg_dest) andalso
        aconv swapped (concl boolTheory.OR_INTRO_THM1)
    | _ => false

val _ =
  test
    ("an unsafe step that guesses nothing precedes a unifying guess",
     fn () =>
       guess_order_expected
         (guess_order_offered (clasetStep.step_in (Context.snapshot ()))))

val _ =
  test
    ("the slow rung keeps every alternative and defers the guesses",
     fn () =>
       guess_order_expected
         (guess_order_offered
           (clasetStep.slow_step_in (Context.snapshot ()))))

(* The other way a step leaves an unknown undetermined: [FORALL_ELIM_THM]
   settles the assumption it reads and the goal it leaves, but the instance
   it picks is a metavariable of its own that the goal says nothing about,
   and the next expansion can pick again inside it.  It is declared after
   the introduction rule, so recency offers it first; the guess-free order
   puts it back behind.  The spare unknown in the assumptions is what puts
   the node in the regime where the rung reads both classes. *)
val guess_created_g =
  Term.mk_var ("guess_created_g", Type.ind --> Type.bool)

val guess_created_cs =
  add_elims
    [("guess-created-forall", clasetSeedTheory.FORALL_ELIM_THM)]
    (add_intros
      [("guess-created-free", boolTheory.OR_INTRO_THM1)]
      clasetLib.empty_cs)

val _ =
  test
    ("an instance the goal does not fix is a guess and waits",
     fn () =>
       let
         val y = Term.mk_var ("guess_created_y", Type.ind)
         val universal =
           boolSyntax.mk_forall (y, Term.mk_comb (guess_created_g, y))
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.ind} clasetMeta.empty
         val node =
           create_node
             {goals =
                [{params = [],
                  asl = [universal, Term.mk_comb (guess_created_g, meta)],
                  w = boolSyntax.mk_disj (guess_order_p, guess_order_p)}],
              store = store, level = 0}
         val rules =
           guess_order_rules
             (drain_steps
               (clasetStep.step_in (Context.snapshot ()) guess_created_cs
                 (node, 1)))
         fun stated theorem = List.exists (aconv (concl theorem))
       in
         case rules of
             first :: rest =>
               aconv first (concl boolTheory.OR_INTRO_THM1) andalso
               stated clasetSeedTheory.FORALL_ELIM_THM rest
           | [] => false
       end)

local
  val subst_variable = Term.mk_var ("internal_subst_x", Type.ind)
  val subst_constant = Term.mk_var ("internal_subst_c", Type.ind)
  val subst_predicate =
    Term.mk_var ("internal_subst_p", Type.ind --> Type.bool)

  fun subst_node assumptions store =
    create_node
      {goals =
         [{params = [], asl = assumptions,
           w = mk_comb (subst_predicate, subst_variable)}],
       store = store, level = 0}
in

(* An unknown that may come to hold the variable is an occurrence of it:
   src/Provers/hypsubst.ML:200 @ Isabelle2025-2 sees the variable in the
   schematic variable lifted over it, and refuses the equality. *)
val _ =
  test
    ("metavariable hyp-subst refuses an unknown admitting the variable",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [subst_variable], ty = Type.ind}
             clasetMeta.empty
         val node =
           subst_node [boolSyntax.mk_eq (subst_variable, meta)] store
       in
         not (Option.isSome
           (seq.cases
             (safe_step clasetLib.empty_cs (node, 1))))
       end)

(* What is remembered of a goal does not cover the substitution: the unknown
   may come to hold the variable only while another goal has it too. *)
val _ =
  test
    ("a substitution another goal prevented is made once that is closed",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [subst_variable], ty = Type.ind}
             clasetMeta.empty
         val related =
           Term.mk_var ("internal_subst_r",
             Type.ind --> Type.ind --> Type.bool)
         val node =
           create_node
             {goals =
                [{params = [subst_variable],
                  asl =
                    [boolSyntax.mk_eq
                      (subst_variable, boolSyntax.mk_arb Type.ind)],
                  w = list_mk_comb (related, [subst_variable, meta])},
                 {params = [subst_variable], asl = [],
                  w = mk_comb (subst_predicate, meta)}],
              store = store, level = 0}
         val cs = clasetLib.empty_cs
         fun steps node = not (seq.null (safe_step cs (node, 1)))
         val prevented = not (steps node)
         val alone =
           clasetGoal.replace_goal node {pos = 2, children = [], store = store}
       in
         prevented andalso clasetGoal.is_safe_done cs alone 1 andalso
         steps alone
       end)

(* The other goal counts as it reads now: a step at a third goal can give
   an unknown it holds a value with the first goal's unknown in it. *)
val _ =
  test
    ("a substitution is prevented by a goal that comes to share the unknown",
     fn () =>
       let
         fun unknown store =
           clasetMeta.new_meta {allow = [subst_variable], ty = Type.ind} store
         val (meta, store1) = unknown clasetMeta.empty
         val (other, store) = unknown store1
         val related =
           Term.mk_var ("internal_subst_r",
             Type.ind --> Type.ind --> Type.bool)
         val closed = Term.mk_var ("internal_subst_q", Type.ind --> Type.bool)
         fun goal asl w = {params = [subst_variable], asl = asl, w = w}
         val node =
           create_node
             {goals =
                [goal
                   [boolSyntax.mk_eq
                     (subst_variable, boolSyntax.mk_arb Type.ind)]
                   (list_mk_comb (related, [subst_variable, meta])),
                 goal [] (mk_comb (subst_predicate, other)),
                 goal [mk_comb (closed, meta)] (mk_comb (closed, other))],
              store = store, level = 0}
         val cs = clasetLib.empty_cs
         fun steps node = not (seq.null (safe_step cs (node, 1)))
         fun without pos node =
           clasetGoal.replace_goal node
             {pos = pos, children = [], store = clasetGoal.store node}
         val prevented = not (steps node)
         val apart = steps (without 3 node)
       in
         case drain_steps
                (clasetStep.step_in (Context.snapshot ()) cs (node, 3)) of
             [(_, next)] =>
               prevented andalso apart andalso
               clasetGoal.goal_count next = 2 andalso
               not (steps next) andalso steps (without 2 next)
           | _ => false
       end)

(* The refusal is the equality's, not the goal's: a rigid equality still
   substitutes where the goal carries metavariables elsewhere. *)
val _ =
  test
    ("metavariable hyp-subst still eliminates a rigid equality",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.ind}
             clasetMeta.empty
         val node =
           subst_node
             [boolSyntax.mk_eq (subst_variable, subst_constant),
              mk_comb (subst_predicate, meta)] store
       in
         case seq.cases
           (safe_step clasetLib.empty_cs (node, 1))
         of
             NONE => false
           | SOME ((record, next), _) =>
               let
                 val expected =
                   ([mk_comb (subst_predicate, meta)],
                    mk_comb (subst_predicate, subst_constant))
                 val child = the_singleton (rendered_goals next)
                   val tactic =
                   fn _ => fn _ =>
                     ([child], clasetStep.validation_of record)
                 val _ =
                   test_valid tactic (clasetGoal.render node 1)
               in
                 (case clasetStep.kind_of record of
                      clasetStep.HypSubst => true
                    | _ => false) andalso
                 same_goal (child, expected) andalso
                 Term.aconv
                   (clasetMeta.walk (clasetGoal.store next) meta) meta
               end
       end)

(* A step's recorded result proves its goal in the spelling the engine
   rendered it in, and replay runs that result against the goal the
   caller posed: a caller who writes a quantifier contracted poses
   [$! P] where the engine's entry spells it out.  The replayed proof is
   restated in the caller's spelling, or the step proves the goal from a
   formula the goal does not assume. *)
val _ =
  test
    ("replay restates a recorded step in the caller's spelling",
     fn () =>
       let
         val predicate =
           Term.mk_var ("replay_spelling_predicate", Type.ind --> bool_ty)
         val witness = Term.mk_var ("replay_spelling_witness", Type.ind)
         val bound = Term.mk_var ("replay_spelling_bound", Type.ind)
         val contracted =
           Term.mk_comb
             (Term.inst [Type.alpha |-> Type.ind] boolSyntax.universal,
              predicate)
         val expanded =
           boolSyntax.mk_forall (bound, Term.mk_comb (predicate, bound))
         val target = Term.mk_comb (predicate, witness)
         val proof = Thm.SPEC witness (ASSUME expanded)
         val record =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => proof),
              action =
                clasetReplay.fixed_action_on ([expanded], target)
                  ([], fn _ => proof),
              children = []}
         val script = clasetReplay.append (clasetReplay.empty 1) record
         val grounded = clasetReplay.ground clasetMeta.empty script
       in
         case clasetReplay.replay_in (Context.snapshot ())
                grounded ([contracted], target) of
             clasetReplay.Replayed ([], validation) =>
               let
                 val theorem = validation []
               in
                 Term.aconv (concl theorem) target andalso
                 List.all (Term.aconv contracted) (hyp theorem)
               end
           | _ => false
       end)

(* The step saturates, and stops at an equality whose metavariable admits
   its variable.  Replay runs against a grounded goal, and the binding the
   search chose later can make that equality substitutable after all: a
   replay that saturates afresh then eliminates what the recorded step
   left standing, and the step recorded against it finds nothing to do.
   So the step replays the eliminations it made, not the ones its goal
   now admits. *)
val _ =
  test
    ("hyp-subst replays its own eliminations, not a fresh saturation",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [subst_constant], ty = Type.ind}
             clasetMeta.empty
         val reflexive = boolSyntax.mk_eq (subst_constant, subst_constant)
         val deferred = boolSyntax.mk_eq (meta, subst_constant)
         val node = subst_node [reflexive, deferred] store
         val instantiated =
           valOf (clasetMeta.bind (meta, subst_variable) store)
         val grounded_equality =
           boolSyntax.mk_eq (subst_variable, subst_constant)
         val original =
           ([reflexive, grounded_equality],
            mk_comb (subst_predicate, subst_variable))
       in
         case seq.cases
           (safe_step clasetLib.empty_cs (node, 1))
         of
             NONE => false
           | SOME ((record, _), _) =>
               let
                 val script =
                   clasetReplay.append (clasetReplay.empty 1) record
                 val grounded = clasetReplay.ground instantiated script
               in
                 case clasetReplay.replay_in (Context.snapshot ())
                        grounded original of
                     clasetReplay.Replayed ([child], _) =>
                       same_goal
                         (child,
                          ([grounded_equality],
                           mk_comb (subst_predicate, subst_variable)))
                   | _ => false
               end
       end)

end

val _ =
  test
    ("step saturates every safe goal before its selected unsafe rung",
     fn () =>
       let
         val implication = boolSyntax.mk_imp (phase1_pa, phase1_pa)
         val node =
           create_node
             {goals =
                [{params = [], asl = [], w = implication},
                 {params = [], asl = [phase1_qa], w = phase1_qa}],
              store = clasetMeta.empty, level = 0}
       in
         case seq.cases
                (clasetStep.step_in (Context.snapshot ()) clasetLib.empty_cs
                  (node, 2)) of
             NONE => false
           | SOME ((_, next), _) => List.null (clasetGoal.goals next)
       end)

val _ =
  test
    ("depth_step_in selects duplicate versus consuming unsafe rules",
     fn () =>
       let
         val bound = Term.mk_var ("depth_bound", Type.ind)
         val predicate =
           Term.mk_var ("depth_predicate", Type.ind --> Type.bool)
         val target = Term.mk_var ("depth_target", Type.bool)
         val universal =
           boolSyntax.mk_forall (bound, mk_comb (predicate, bound))
         val observations =
           ref ([] : (term list * term) list list)

         fun observe tactic goal ctxt =
           seq.map
             (fn result as (goals, _) =>
               (observations := goals :: !observations; result))
             (tactic goal ctxt)

         val cs =
           clasetLib.add_unsafe_wrapper ("observe-depth", observe)
             (add_elims
               [("depth-forall", clasetSeedTheory.FORALL_ELIM_THM)]
               clasetLib.empty_cs)
         val node = clasetGoal.from_goal ([universal], target)

         val forall_head = #1 (strip_comb universal)
         fun is_forall_head tm =
           same_const forall_head (#1 (strip_comb tm))
           handle HOL_ERR _ => false
         fun retained runs =
           List.exists
             (List.exists
               (fn (asl, _) => List.exists is_forall_head asl))
             runs

         val _ =
           seq.length
             (clasetStep.depth_step_in_with NONE ignore
                (Context.snapshot ()) cs (clasetLib.unsafe_part cs) 1
                (node, 1))
         val unsafe_runs = !observations
         val _ = observations := []
         val _ =
           seq.length
             (clasetStep.depth_step_in_with NONE ignore
                (Context.snapshot ()) cs (clasetLib.dup_part cs) 1
                (node, 1))
         val dup_runs = !observations
       in
         not (List.null unsafe_runs) andalso
         not (retained unsafe_runs) andalso retained dup_runs
       end)

(* Grounded, zero-search replay and shared vocabulary. *)

fun first_node_step step cs node pos =
  case seq.cases (step cs (node, pos)) of
      NONE => raise Fail "expected a classical engine step"
    | SOME ((record, next), _) => (record, next)

fun valid_grounded_replay original final_node =
  let
    val grounded =
      clasetReplay.ground (clasetGoal.store final_node)
        (clasetGoal.replay final_node)
    val (residues, _) =
      test_valid (clasetReplay.REPLAY_TAC grounded) original
  in
    List.null residues
  end

fun drain_exact sequence =
  case seq.cases sequence of
      NONE => []
    | SOME (value, rest) => value :: drain_exact rest



fun valid_open_replay goal (record, node) =
  let
    val store = clasetGoal.store node
    (* Replay grounds the store, so a rule parameter still unresolved at
       this node reaches the replayed goal grounded.  Compare the
       rendering after the same grounding; where every metavariable is
       already bound this changes nothing. *)
    val grounded_store = clasetMeta.ground store
    fun ground_goal (asl, w) =
      (map (clasetMeta.instantiate grounded_store) asl,
       clasetMeta.instantiate grounded_store w)
    val expected = map ground_goal (rendered_goals node)
    val grounded = clasetReplay.ground store (clasetGoal.replay node)
    val (actual, _) =
      test_valid (clasetReplay.REPLAY_TAC grounded) goal
  in
    valid_step goal (record, node) andalso
    same_goals actual expected
  end


val _ =
  test
    ("rigid replay parameters compare both variable name and type",
     fn () =>
       let
         val rule_variable =
           Term.mk_var ("typed_rigid_parameter", bool_ty)
         val unrelated =
           Term.mk_var ("typed_rigid_parameter", Type.ind)
         val target = Term.mk_var ("typed_rigid_target", bool_ty)
         val theorem = SPEC rule_variable boolTheory.FALSITY
         fun apply parameters =
           clasetReplay.RULE_TAC
             {theorem = theorem, elim = false, consumed = NONE,
              parameters = parameters, eigenvariables = [[]],
              prefixes = [{foralls = 0, implications = 0}]}
             ([], target) (Context.snapshot())
         val accepted =
           case total apply [rule_variable] of
               SOME ([([], child)], _) => Term.aconv child boolSyntax.F
             | _ => false
         val rejected =
           (ignore (apply [unrelated]); false)
           handle HOL_ERR _ => true
                | _ => false
       in
         accepted andalso rejected
       end)

val forward_object = Type.ind
val forward_a = Term.mk_var ("forward_a", forward_object)
val forward_b = Term.mk_var ("forward_b", forward_object)
val forward_c = Term.mk_var ("forward_c", forward_object)
val forward_d = Term.mk_var ("forward_d", forward_object)
val forward_x = Term.mk_var ("forward_x", forward_object)
val forward_y = Term.mk_var ("forward_y", forward_object)
val forward_z = Term.mk_var ("forward_z", forward_object)
val forward_edge =
  Term.mk_var
    ("forward_edge", forward_object --> forward_object --> bool_ty)
val forward_node =
  Term.mk_var ("forward_node", forward_object --> bool_ty)
val forward_goal_target = Term.mk_var ("forward_goal_target", bool_ty)

fun forward_edge_of source destination =
  Term.list_mk_comb (forward_edge, [source, destination])

fun forward_node_of value = Term.mk_comb (forward_node, value)

fun forward_reach_of value =
  boolSyntax.mk_exists
    (forward_z,
     boolSyntax.mk_conj
       (forward_edge_of value forward_z, forward_node_of forward_z))

(* |- !x y. Edge x y ==> Node y ==> ?z. Edge x z /\ Node z *)
val forward_reach_rule =
  GENL [forward_x, forward_y]
    (DISCH (forward_edge_of forward_x forward_y)
      (DISCH (forward_node_of forward_y)
        (EXISTS (forward_reach_of forward_x, forward_y)
          (CONJ
            (ASSUME (forward_edge_of forward_x forward_y))
            (ASSUME (forward_node_of forward_y))))))

(* The conclusion each alternative adds, once it has been checked to keep
   the assumptions it matched and to replay against the original goal. *)
fun forward_alternatives assumptions =
  let
    val goal = (assumptions, forward_goal_target)
    val results =
      drain_exact
        (clasetStep.forward_rule_step
          {theorem = forward_reach_rule, immediate = NONE,
           mode = clasetUnify.Match} searchBudget.free_charger
          (clasetGoal.from_goal goal, 1))
    fun added (record, node) =
      case rendered_goals node of
          [(conclusion :: retained, target)] =>
            if same_goals [(retained, target)] [goal] andalso
               valid_open_replay goal (record, node)
            then SOME conclusion
            else NONE
        | _ => NONE
  in
    map added results
  end

val _ =
  test
    ("forward_rule_step derives every conclusion of a two-premise rule",
     fn () =>
       let
         val alternatives =
           forward_alternatives
             [forward_edge_of forward_a forward_c,
              forward_edge_of forward_b forward_c,
              forward_node_of forward_c]
       in
         length alternatives = 2 andalso
         ListPair.allEq
           (fn (actual, expected) =>
             case actual of
                 SOME conclusion => Term.aconv conclusion expected
               | NONE => false)
           (alternatives,
            [forward_reach_of forward_a, forward_reach_of forward_b])
       end)

val _ =
  test
    ("forward_rule_step drops conclusions the goal already states",
     fn () =>
       let
         val shared =
           forward_alternatives
             [forward_edge_of forward_a forward_c,
              forward_edge_of forward_a forward_d,
              forward_node_of forward_c,
              forward_node_of forward_d]
         val stated =
           forward_alternatives
             [forward_reach_of forward_a,
              forward_edge_of forward_a forward_c,
              forward_node_of forward_c]
       in
         (case shared of
              [SOME conclusion] =>
                Term.aconv conclusion (forward_reach_of forward_a)
            | _ => false) andalso
         List.null stated
       end)

(* A forward cursor's next result, or the budget cutoff that stopped it
   with the same cursor kept for a resumption. *)
datatype forward_scan =
    ForwardYield of
      {result : clasetStep.step_record * clasetGoal.node,
       rest : (clasetStep.step_record * clasetGoal.node) seq.seq}
  | ForwardExhausted
  | ForwardScanLimit of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       cursor : (clasetStep.step_record * clasetGoal.node) seq.seq}
fun next_forward cursor =
  (case seq.cases cursor of
       NONE => ForwardExhausted
     | SOME (result, rest) => ForwardYield {result = result, rest = rest})
  handle searchBudget.LimitReached (kind, usage) =>
    ForwardScanLimit {kind = kind, usage = usage, cursor = cursor}

val _ =
  test
    ("budgeted forward scanning reports a candidate cutoff",
     fn () =>
       let
         val assumptions =
           [forward_edge_of forward_a forward_c,
            forward_edge_of forward_b forward_c,
            forward_node_of forward_c]
         val node = clasetGoal.from_goal
           (assumptions, forward_goal_target)
         fun step budget =
           clasetStep.forward_rule_step
             {theorem = forward_reach_rule, immediate = NONE,
              mode = clasetUnify.Match} (searchBudget.charger budget)
             (node, 1)
         val limited =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         val cutoff =
           (ignore (seq.cases (step limited)); false)
           handle searchBudget.LimitReached
             (searchBudget.Candidate, used) =>
               #candidates used = 0
         val funded =
           searchBudget.create
             {candidates = SOME 100, applications = NONE,
              normalization = NONE}
         val alternatives = drain_exact (step funded)
       in
         cutoff andalso length alternatives = 2 andalso
         #candidates (searchBudget.usage funded) > 2 andalso
         #applications (searchBudget.usage funded) = 0
       end)

val _ =
  test
    ("a forward scan resumes after small candidate allocations",
     fn () =>
       let
         val assumptions =
           [forward_edge_of forward_a forward_c,
            forward_edge_of forward_b forward_c,
            forward_node_of forward_c]
         val node =
           clasetGoal.from_goal (assumptions, forward_goal_target)
         val budget =
           searchBudget.create
             {candidates = SOME 1, applications = NONE,
              normalization = NONE}
         val cursor =
           clasetStep.forward_rule_step
             {theorem = forward_reach_rule, immediate = NONE,
              mode = clasetUnify.Match} (searchBudget.charger budget)
             (node, 1)
         val reference_budget = searchBudget.unbounded ()
         val reference =
           drain_exact
             (clasetStep.forward_rule_step
               {theorem = forward_reach_rule, immediate = NONE,
                mode = clasetUnify.Match}
               (searchBudget.charger reference_budget) (node, 1))
         val initial_cutoff =
           case next_forward cursor of
               ForwardScanLimit
                 {kind = searchBudget.Candidate, cursor = _, usage} =>
                   #candidates usage = 1
             | _ => false
         fun resume 0 _ _ = NONE
           | resume turns current reversed =
               (case next_forward current of
                    ForwardYield {result, rest} =>
                      resume turns rest (result :: reversed)
                  | ForwardExhausted =>
                      SOME (List.rev reversed)
                  | ForwardScanLimit {cursor, ...} =>
                      (searchBudget.extend budget
                         searchBudget.Candidate 1;
                       resume (turns - 1) cursor reversed))
         fun added (_, result) =
           case rendered_goals result of
               [(conclusion :: _, _)] => SOME conclusion
             | _ => NONE
       in
         case resume 100 cursor [] of
             SOME results =>
               initial_cutoff andalso ListPair.allEq
                 (fn (left, right) =>
                   case (left, right) of
                       (SOME actual, SOME expected) =>
                         Term.aconv actual expected
                     | _ => false)
                 (map added results, map added reference) andalso
               length results = 2 andalso
               #candidates (searchBudget.usage budget) =
               #candidates (searchBudget.usage reference_budget)
           | NONE => false
       end)

val forward_guard =
  Term.mk_var ("forward_guard", forward_object --> bool_ty)
fun forward_guard_of value = Term.mk_comb (forward_guard, value)
val forward_w = Term.mk_var ("forward_w", forward_object)
fun forward_product_of source guarded =
  boolSyntax.mk_exists
    (forward_w,
     boolSyntax.mk_conj
       (boolSyntax.mk_conj
          (forward_edge_of source forward_w,
           forward_node_of forward_w),
        forward_guard_of guarded))
val forward_product_rule =
  GENL [forward_x, forward_y, forward_z]
    (DISCH (forward_edge_of forward_x forward_y)
      (DISCH (forward_node_of forward_y)
        (DISCH (forward_guard_of forward_z)
          (EXISTS
            (forward_product_of forward_x forward_z, forward_y)
            (CONJ
              (CONJ
                (ASSUME (forward_edge_of forward_x forward_y))
                (ASSUME (forward_node_of forward_y)))
              (ASSUME (forward_guard_of forward_z)))))))

val _ =
  test
    ("a forward cursor resumes a three-premise Cartesian scan",
     fn () =>
       let
         val assumptions =
           [forward_edge_of forward_a forward_c,
            forward_edge_of forward_b forward_c,
            forward_node_of forward_c,
            forward_guard_of forward_c,
            forward_guard_of forward_d]
         val goal = (assumptions, forward_goal_target)
         val node = clasetGoal.from_goal goal
         fun scan budget =
           clasetStep.forward_rule_step
             {theorem = forward_product_rule, immediate = NONE,
              mode = clasetUnify.Match} (searchBudget.charger budget)
             (node, 1)
         val small =
           searchBudget.create
             {candidates = SOME 3, applications = NONE,
              normalization = NONE}
         val large = searchBudget.unbounded ()
         val reference = drain_exact (scan large)
         fun resume 0 _ _ = NONE
           | resume turns cursor reversed =
               (case next_forward cursor of
                    ForwardYield {result, rest} =>
                      resume turns rest (result :: reversed)
                  | ForwardExhausted =>
                      SOME (List.rev reversed)
                  | ForwardScanLimit {cursor, ...} =>
                      (searchBudget.extend small
                         searchBudget.Candidate 3;
                       resume (turns - 1) cursor reversed))
         fun consequence (_, result) =
           case rendered_goals result of
               [(added :: retained, target)] =>
                 if same_goals [(retained, target)] [goal] then
                   SOME added
                 else NONE
             | _ => NONE
       in
         case resume 100 (scan small) [] of
             SOME results =>
               length results > 4 andalso
               ListPair.allEq
                 (fn (SOME left, SOME right) => Term.aconv left right
                   | _ => false)
                 (map consequence results, map consequence reference)
               andalso
               List.all (valid_open_replay goal) results andalso
               #candidates (searchBudget.usage small) =
               #candidates (searchBudget.usage large)
           | NONE => false
       end)

val _ =
  test
    ("a new forward cursor sees a newly available premise",
     fn () =>
       let
         val edge = forward_edge_of forward_a forward_c
         val without_premise = forward_alternatives [edge]
         val with_premise =
           forward_alternatives
             [edge, forward_node_of forward_c]
       in
         null without_premise andalso
         (case with_premise of
              [SOME conclusion] =>
                Term.aconv conclusion (forward_reach_of forward_a)
            | _ => false)
       end)

val _ =
  test
    ("forward duplicates use the candidate's arriving substitution",
     fn () =>
       let
         val a = Term.mk_var ("forward_arriving_a", forward_object)
         val b = Term.mk_var ("forward_arriving_b", forward_object)
         val x = Term.mk_var ("forward_arriving_x", forward_object)
         val p = Term.mk_var
           ("forward_arriving_p", forward_object --> bool_ty)
         val r = Term.mk_var
           ("forward_arriving_r", forward_object --> bool_ty)
         fun app head argument = Term.mk_comb (head, argument)
         val px = app p x
         val rx = app r x
         val rule =
           GEN x
             (DISCH px
               (DISCH rx
                 (CONJ (ASSUME px) (ASSUME rx))))
         val constant_rule =
           GEN x (DISCH px (DISCH rx boolTheory.TRUTH))
         val base = the_store
           (clasetMeta.register_eigen b
             (the_store
               (clasetMeta.register_eigen a clasetMeta.empty)))
         val (meta, store) =
           clasetMeta.new_meta
             {allow = [a, b], ty = forward_object} base
         val known =
           boolSyntax.mk_conj (app r meta, app p meta)
         val premise = [app p meta, app r a]
         fun results_for theorem assumptions =
           let
             val node = create_node
               {goals =
                  [{params = [a, b], asl = assumptions,
                    w = forward_goal_target}],
                store = store, level = 0}
           in
             drain_exact
               (clasetStep.forward_rule_step
                 {theorem = theorem, immediate = NONE,
                  mode = clasetUnify.Unify} searchBudget.free_charger
                 (node, 1))
           end
         fun results assumptions = results_for rule assumptions
         val plain = results premise
         val duplicate = results (premise @ [known])
         val siblings =
           results [app p meta, app r meta, app r a]
         fun is_bound (_, next) =
           Term.aconv
             (clasetMeta.norm (clasetGoal.store next) meta) a
         fun added (_, next) =
           hd (#asl (clasetGoal.goal_at next 1))
         val unbound = List.filter (not o is_bound) siblings
         val bound = List.filter is_bound siblings
         val constant =
           results_for constant_rule
             [app p meta, app r a, app r b]
         fun binds value (_, next) =
           Term.aconv
             (clasetMeta.norm (clasetGoal.store next) meta)
             value
         fun overlaps_unbound (result as (_, next)) =
           let val arriving = clasetGoal.store next
           in
             List.exists
               (fn previous =>
                 Term.aconv
                   (clasetMeta.norm arriving (added previous))
                   (clasetMeta.norm arriving (added result)))
               unbound
           end
         fun duplicate_after_binding (_, next) =
           let
             val next_store = clasetGoal.store next
             val {asl, ...} = clasetGoal.goal_at next 1
           in
             Term.aconv (clasetMeta.norm next_store meta) a andalso
             Term.aconv
               (clasetMeta.norm next_store (hd asl))
               (clasetMeta.norm next_store known)
           end
       in
         List.exists duplicate_after_binding plain andalso
         not (List.exists duplicate_after_binding duplicate) andalso
         List.exists overlaps_unbound bound andalso
         List.exists (binds a) constant andalso
         List.exists (binds b) constant
       end)


val _ =
  test
    ("match-mode derivation grounds and replays without search",
     fn () =>
       let
         val conjunction = boolSyntax.mk_conj (phase1_pa, phase1_qa)
         val original = ([phase1_pa, phase1_qa], conjunction)
         val cs =
           add_sintros
             [("replay-and", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val (rule_record, after_rule) =
           first_node_step safe_step cs
             (clasetGoal.from_goal original) 1
         val (_, after_left) =
           first_node_step safe_step cs after_rule 1
         val (_, solved) =
           first_node_step safe_step cs after_left 1
       in
         (case clasetStep.kind_of rule_record of
              clasetStep.RuleApplication
                {original = theorem, variant = clasetStep.Plain,
                 elim = false, ...} =>
                Term.aconv (concl theorem)
                  (concl boolTheory.AND_INTRO_THM)
            | _ => false) andalso
         clasetGoal.replay_length solved = 3 andalso
         valid_grounded_replay original solved
       end)

val _ =
  test
    ("unify-mode witness is grounded before zero-search replay",
     fn () =>
       let
         val witness = Term.mk_var ("replay_witness", Type.ind)
         val constant = boolSyntax.mk_arb Type.ind
         val predicate =
           Term.mk_var ("replay_predicate", Type.ind --> Type.bool)
         val fact = mk_comb (predicate, constant)
         val target =
           boolSyntax.mk_exists (witness, mk_comb (predicate, witness))
         val original = ([fact], target)
         val cs =
           add_intros
             [("replay-exists", clasetSeedTheory.EXISTS_INTRO_THM)]
             clasetLib.empty_cs
         val (_, after_rule) =
           first_node_step (clasetStep.step_in (Context.snapshot ())) cs
             (clasetGoal.from_goal original) 1
         val (_, solved) =
           first_node_step (clasetStep.inst_step_in (Context.snapshot ())) cs
             after_rule 1
       in
         clasetGoal.replay_length solved = 2 andalso
         valid_grounded_replay original solved
       end)

val _ =
  test
    ("assumption replay recovers only through its recorded action",
     fn () =>
       let
         val goal = ([phase1_qa, phase1_pa], phase1_pa)
         val strict =
           clasetReplay.ASSUMPTION_TAC clasetMeta.empty 1
         val recovered =
           clasetReplay.assumption_action 1 clasetMeta.empty
         val strict_fails =
           (ignore (test_valid strict goal); false)
           handle HOL_ERR _ => true
         val (residues, validate_recovered) = test_valid recovered goal
         val bound = Term.mk_var ("replay_assumption_bound", Type.bool)
         val redex = mk_comb (mk_abs (bound, bound), phase1_pa)
         val preferred_goal = ([phase1_pa, redex], phase1_pa)
         val (preferred_residues, validate_preferred) =
           clasetReplay.assumption_action 2 clasetMeta.empty
             preferred_goal (Context.snapshot ())
         val rejects_children =
           (ignore (validate_preferred [ASSUME phase1_pa]); false)
           handle HOL_ERR _ => true
         fun uses theorem assumption =
           case hyp theorem of [asm] => aconv asm assumption | _ => false
       in
         strict_fails andalso null residues andalso null preferred_residues
         andalso rejects_children
         andalso uses (validate_recovered []) phase1_pa
         andalso uses (validate_preferred []) redex
       end)

val _ =
  test
    ("move-assumption-to-back validates and round-trips",
     fn () =>
       let
         val original = ([phase1_pa, phase1_qa, phase1_ra], goal_r)
         val move = clasetReplay.MOVE_ASSUMPTION_TO_BACK_TAC 1
         val tactic =
           Tactical.THEN (move, Tactical.THEN (move, move))
         val (goals, _) = test_valid tactic original
       in
         same_goals goals [original]
       end)

val _ =
  test
    ("corrupt replay is a catchable outcome",
     fn () =>
       let
         val validation = fn [] => boolTheory.TRUTH
           | _ => raise Fail "bad corrupt validation"
         val record =
           clasetReplay.make_record
             {kind = clasetReplay.Assumption 99, target = 1,
              created = {terms = [], types = []},
              validation = validation,
              action = clasetReplay.assumption_action 99,
              children = []}
         val script =
           clasetReplay.append (clasetReplay.empty 1) record
         val grounded =
           clasetReplay.ground clasetMeta.empty script
       in
         case clasetReplay.replay_in (Context.snapshot ())
                grounded ([phase1_pa], phase1_pa) of
             clasetReplay.ReplayFailed _ => true
           | clasetReplay.Replayed _ => false
       end)

(* Rigid wrapper materialization and opaque replay. *)

val _ =
  test
    ("metavariable wrapper round-trips and replays its validation",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val target = boolSyntax.mk_conj (meta, meta)
         val node =
           create_node
             {goals = [{params = [], asl = [meta], w = target}],
              store = store, level = 0}
         val cs =
           clasetLib.add_safe_wrapper
             ("meta-conjunction", safe_before Tactic.CONJ_TAC)
             clasetLib.empty_cs
       in
         case seq.cases (safe_step cs (node, 1)) of
             NONE => false
           | SOME ((record, lifted), _) =>
               let
                 val children = rendered_goals lifted
                 val grounded =
                   clasetReplay.ground (clasetGoal.store lifted)
                     (clasetGoal.replay lifted)
                 val (replayed, validation) =
                   test_valid (clasetReplay.REPLAY_TAC grounded)
                     (clasetGoal.render node 1)
                 val theorem = validation [ASSUME meta, ASSUME meta]
               in
                 (case clasetStep.kind_of record of
                      clasetStep.Wrapper => true
                    | _ => false) andalso
                 clasetGoal.replay_length lifted = 1 andalso
                 same_goals children
                   [([meta], meta), ([meta], meta)] andalso
                 same_goals replayed children andalso
                 Term.aconv (concl theorem) target
               end
       end)

val _ =
  test
    ("wrapper-selected direct alternative keeps its store and action",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val node =
           create_node
             {goals =
                [{params = [], asl = [boolSyntax.T, boolSyntax.F],
                  w = meta},
                 {params = [], asl = [], w = meta}],
              store = store, level = 0}

         fun second base goal ctxt =
           seq.delay
             (fn () =>
               case seq.cases (base goal ctxt) of
                   NONE => seq.empty
                 | SOME (_, rest) =>
                     case seq.cases rest of
                         NONE => seq.empty
                       | SOME (result, _) => seq.result result)

         val cs =
           clasetLib.add_unsafe_wrapper ("second", second)
             clasetLib.empty_cs
       in
         (* [T] closes the other goal, so it comes first and the wrapper
            takes [F]. *)
         case seq.cases
                (clasetStep.step_in (Context.snapshot ()) cs (node, 1)) of
             NONE => false
           | SOME ((record, next), _) =>
               (case clasetStep.kind_of record of
                    clasetStep.Assumption 2 => true
                  | _ => false) andalso
               Term.aconv
                 (clasetMeta.norm (clasetGoal.store next) meta)
                 boolSyntax.F andalso
               same_goals (rendered_goals next) [([], boolSyntax.F)]
       end)

val _ =
  test
    ("wrapper cannot introduce a marked free it did not receive",
     fn () =>
       let
         val (received, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val (foreign, _) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val node =
           create_node
             {goals = [{params = [], asl = [], w = received}],
              store = store, level = 0}
         fun forged _ _ =
           seq.result
             ([([], foreign)],
              fn _ => raise Fail "a rejected validation was called")
         val cs =
           clasetLib.add_safe_wrapper
             ("foreign-marker", fn _ => forged)
             clasetLib.empty_cs
       in
         case seq.cases (safe_step cs (node, 1)) of
             NONE => true
           | SOME _ => false
       end)

val _ =
  test
    ("unrender rejects an unreceived marked type variable",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val (foreign_type, _) =
           clasetMeta.new_tymeta clasetMeta.empty
         val foreign =
           Term.mk_var ("wrapper_foreign_type", foreign_type)
         val forged = boolSyntax.mk_eq (foreign, foreign)
         val node =
           create_node
             {goals = [{params = [], asl = [], w = meta}],
              store = store, level = 0}
         val result =
           ([([], forged)],
            fn _ => raise Fail "a rejected validation was called")
       in
         not (Option.isSome
                (clasetGoal.unrender (Context.snapshot ()) node 1 result))
       end)

(* Search drivers, dynamic pruning, bounding, and tracing. *)

fun search_node goals store =
  create_node {goals = goals, store = store, level = 0}

fun search_singleton tm =
  search_node [{params = [], asl = [], w = tm}] clasetMeta.empty

fun search_solved store = search_node [] store

fun search_results sequence =
  case seq.cases sequence of
      NONE => []
    | SOME (value, rest) => value :: search_results rest

fun search_target node = #w (hd (clasetGoal.goals node))

val _ =
  test
    ("DEPTH_SOLVE cuts ancestor cycles independently in each sibling",
     fn () =>
       let
         val nodes =
           Vector.tabulate
             (13, fn i =>
                search_singleton (Term.mk_var (Int.toString i, bool_ty)))
         val expanded = ref []
         fun expand node =
           let
             val (name, _) = Term.dest_var (search_target node)
             val i = valOf (Int.fromString name)
             val _ = expanded := i :: !expanded
             val children =
               if i < 9 then [i + 1]
               else
                 case i of
                     9 => [10, 11]
                   | 10 => [12]
                   | 11 => [12]
                   | _ => [10]
           in
             seq.fromList (map (fn j => Vector.sub (nodes, j)) children)
           end
         val results =
           search_results
             (clasetSearch.DEPTH_SOLVE traceUtil.silent expand
                (Vector.sub (nodes, 0)))
       in
         null results andalso
         List.rev (!expanded) = List.tabulate (10, I) @ [10, 12, 11, 12, 10]
       end)

fun bool_function_chain 0 tm = tm
  | bool_function_chain count tm =
      let
        val function =
          Term.mk_var
            ("search_pad_" ^ Int.toString count, bool_ty --> bool_ty)
      in
        bool_function_chain (count - 1) (Term.mk_comb (function, tm))
      end

val best_root_tm = Term.mk_var ("best_root", bool_ty)
val best_small_tm = Term.mk_var ("best_small", bool_ty)
val best_large_tm = bool_function_chain 4
  (Term.mk_var ("best_large", bool_ty))
val best_small_solution_tm = Term.mk_var ("best_small_solution", bool_ty)
val best_large_solution_tm = Term.mk_var ("best_large_solution", bool_ty)

val _ =
  test
    ("BEST_FIRST orders by size and eagerly drains child sequences",
     fn () =>
       let
         val generated = ref 0
         fun satisfied node =
           let val target = search_target node
           in
             Term.aconv target best_small_solution_tm orelse
             Term.aconv target best_large_solution_tm
           end
         fun eager_children values =
           case values of
               [] => seq.empty
             | value :: rest =>
                 seq.delay
                   (fn () =>
                     (generated := !generated + 1;
                      seq.cons value (eager_children rest)))
         fun expand node =
           let val target = search_target node
           in
             if Term.aconv target best_root_tm then
               eager_children
                 [search_singleton best_large_tm,
                  search_singleton best_small_tm]
             else if Term.aconv target best_small_tm then
               seq.result (search_singleton best_small_solution_tm)
             else if Term.aconv target best_large_tm then
               seq.result (search_singleton best_large_solution_tm)
             else seq.empty
           end
         val result =
           seq.hd
             (clasetSearch.BEST_FIRST traceUtil.silent satisfied expand
               (search_singleton best_root_tm))
       in
         !generated = 2 andalso
         Term.aconv (search_target result) best_small_solution_tm
       end)

(* The first proof needs a hypothesis. A caller seeking an unconditional
   theorem must still be able to take the longer proof, whether its first
   step is in the same expansion or already on the frontier. *)
val _ =
  test
    ("a best-first search can continue to a proof without assumptions",
     fn () =>
       let
         val given = ``0n < 1``
         fun next n = Drule.SPECL [``0n``, n] prim_recTheory.LESS_SUC
         val step = next ``SUC 1``
         val first = Thm.MP step (Thm.MP (next ``1n``) (Thm.ASSUME given))
         val other = Thm.SPEC ``1n`` prim_recTheory.LESS_0
         fun proofs rule more target search =
           let
             val cs = add_intros
               ([("given", rule), ("step", step), ("positive", other)] @ more)
               clasetLib.empty_cs
             val goal = ([given], target)
             val ctxt = Context.snapshot ()
             fun seek answers =
               case seq.cases answers of
                   SOME (result as ([], _), rest) =>
                     let
                       val (_, validate) =
                         Tactical.VALID (fn _ => fn _ => result) goal ctxt
                     in null (Thm.hyp (validate [])) orelse seek rest end
                 | _ => false
           in
             seek (search cs goal ctxt)
           end
         fun both rule =
           List.all (proofs rule [] (Thm.concl first))
             [classicalLib.CS_BEST_TAC, classicalLib.CS_FIRST_BEST_TAC,
              classicalLib.CS_ASTAR_TAC]
         (* With many choices for x, the deciding search can solve the
            last premise first and merge the two paths that remain. *)
         val goal = Thm.SPEC ``99n`` prim_recTheory.LESS_0
         val main = Thm.GEN ``x:num``
           (Thm.DISCH ``(x:num) <= x`` (Thm.DISCH ``(x:num) < SUC x``
             (Thm.DISCH (Thm.concl first) goal)))
         fun choice i =
           (Int.toString i, Thm.SPEC (numSyntax.term_of_int (i + 1))
                              arithmeticTheory.LESS_EQ_REFL)
         val rules = ("main", main) ::
           ("finish", Thm.SPEC ``1n`` prim_recTheory.LESS_SUC_REFL) ::
           List.tabulate (128, choice)
       in
         both first andalso both (Thm.DISCH given first) andalso
         proofs first rules (Thm.concl goal) classicalLib.CS_BEST_TAC
       end)

val _ =
  test
    ("BEST_FIRST expands an equal-key node only once",
     fn () =>
       let
         val small_expansions = ref 0
         fun satisfied node =
           Term.aconv (search_target node) best_small_solution_tm
         fun expand node =
           let val target = search_target node
           in
             if Term.aconv target best_root_tm then
               seq.fromList
                 [search_singleton best_small_tm,
                  search_singleton best_small_tm]
             else if Term.aconv target best_small_tm then
               (small_expansions := !small_expansions + 1;
                seq.result (search_singleton best_small_solution_tm))
             else seq.empty
           end
         val results =
           search_results
             (clasetSearch.BEST_FIRST traceUtil.silent satisfied expand
               (search_singleton best_root_tm))
       in
         length results = 1 andalso !small_expansions = 1
       end)

(* A state that reaches the frontier again is one the driver has already
   taken apart, and its children are already in the heap.  Expanding it
   a second time only re-enumerates them, and where a rule consumes an
   assumption a sibling branch restores, the re-enumeration is a cycle
   that never grows and so never loses its place at the front. *)
val _ =
  test
    ("BEST_FIRST expands a state returning to the frontier only once",
     fn () =>
       let
         val saved_limit = !clasetSearch.node_limit
         fun expand node =
           if Term.aconv (search_target node) best_root_tm then
             seq.result (search_singleton best_small_tm)
           else seq.result (search_singleton best_root_tm)
         val _ = clasetSearch.node_limit := 1000
         val results =
           search_results
             (clasetSearch.BEST_FIRST traceUtil.silent (fn _ => false) expand
               (search_singleton best_root_tm))
         val count = clasetSearch.node_count ()
         val _ = clasetSearch.node_limit := saved_limit
       in
         List.null results andalso count = 2
       end)

val astar_root_tm = Term.mk_var ("astar_root", bool_ty)
val astar_parent_tm = Term.mk_var ("astar_parent", bool_ty)
val astar_new_tm = Term.mk_var ("astar_new", bool_ty)
val astar_old_tm = bool_function_chain 5
  (Term.mk_var ("astar_old", bool_ty))
val astar_new_solution_tm =
  Term.mk_var ("astar_new_solution", bool_ty)
val astar_old_solution_tm =
  Term.mk_var ("astar_old_solution", bool_ty)

val _ =
  test
    ("ASTAR uses size plus five times level and LIFO equal costs",
     fn () =>
       let
         fun satisfied node =
           let val target = search_target node
           in
             Term.aconv target astar_new_solution_tm orelse
             Term.aconv target astar_old_solution_tm
           end
         fun expand node =
           let val target = search_target node
           in
             if Term.aconv target astar_root_tm then
               seq.fromList
                 [search_singleton astar_parent_tm,
                  search_singleton astar_old_tm]
             else if Term.aconv target astar_parent_tm then
               seq.result (search_singleton astar_new_tm)
             else if Term.aconv target astar_new_tm then
               seq.result (search_singleton astar_new_solution_tm)
             else if Term.aconv target astar_old_tm then
               seq.result (search_singleton astar_old_solution_tm)
             else seq.empty
           end
         val result =
           seq.hd
             (clasetSearch.ASTAR traceUtil.silent satisfied expand
               (search_singleton astar_root_tm))
       in
         clasetGoal.term_size astar_old_tm = 6 andalso
         Term.aconv (search_target result) astar_new_solution_tm
       end)

val _ =
  test
    ("ASTAR suppresses the first equal-cost duplicate",
     fn () =>
       let
         val parent_expansions = ref 0
         fun satisfied node =
           Term.aconv (search_target node) astar_new_solution_tm
         fun expand node =
           let val target = search_target node
           in
             if Term.aconv target astar_root_tm then
               seq.fromList
                 [search_singleton astar_parent_tm,
                  search_singleton astar_parent_tm]
             else if Term.aconv target astar_parent_tm then
               (parent_expansions := !parent_expansions + 1;
                seq.result (search_singleton astar_new_solution_tm))
             else seq.empty
           end
         val _ =
           search_results
             (clasetSearch.ASTAR traceUtil.silent satisfied expand
               (search_singleton astar_root_tm))
       in
         !parent_expansions = 1
       end)

val _ =
  test
    ("a budgeted best frontier resumes its partial child scan",
     fn () =>
       let
         val generated = ref 0
         val yields = ref 0
         fun satisfied node =
           Term.aconv (search_target node) best_small_solution_tm orelse
           Term.aconv (search_target node) best_large_solution_tm
         fun children [] = seq.empty
           | children (value :: rest) =
               seq.delay
                 (fn () =>
                   (generated := !generated + 1;
                    seq.cons value (children rest)))
         fun expand node =
           let val target = search_target node
           in
             if Term.aconv target best_root_tm then
               children
                 [search_singleton best_large_tm,
                  search_singleton best_small_tm]
             else if Term.aconv target best_small_tm then
               seq.result (search_singleton best_small_solution_tm)
             else if Term.aconv target best_large_tm then
               seq.result (search_singleton best_large_solution_tm)
             else seq.empty
           end
         val budget =
           searchBudget.create
             {candidates = SOME 1, applications = SOME 0,
              normalization = SOME 0}
         val session =
           clasetSearch.new_best_session traceUtil.silent
             budget satisfied expand
             (search_singleton best_root_tm)
         fun resume 0 = NONE
           | resume turns =
               (case clasetSearch.resume_frontier session of
                    clasetSearch.FrontierYielded {kind, ...} =>
                      (yields := !yields + 1;
                       searchBudget.extend budget kind 1;
                       resume (turns - 1))
                  | clasetSearch.FrontierResult {node, ...} => SOME node
                  | _ => NONE)
         val result =
           Lib.with_flag (clasetSearch.node_limit, 1)
             (fn () => resume 100) ()
         val reference_budget = searchBudget.unbounded ()
         val reference =
           clasetSearch.resume_frontier
             (clasetSearch.new_best_session traceUtil.silent reference_budget
               satisfied expand (search_singleton best_root_tm))
         val same_work =
           #candidates (searchBudget.usage budget) =
             #candidates (searchBudget.usage reference_budget) andalso
           #applications (searchBudget.usage budget) =
             #applications (searchBudget.usage reference_budget)
         fun next_solution 0 = NONE
           | next_solution turns =
               (case clasetSearch.resume_frontier session of
                    clasetSearch.FrontierYielded {kind, ...} =>
                      (searchBudget.extend budget kind 1;
                       next_solution (turns - 1))
                  | clasetSearch.FrontierResult {node, ...} => SOME node
                  | _ => NONE)
         val later = next_solution 100
       in
         (case (result, reference) of
              (SOME actual,
               clasetSearch.FrontierResult {node = expected, ...}) =>
                 Term.aconv (search_target actual)
                   (search_target expected) andalso
                 Term.aconv (search_target actual)
                   best_small_solution_tm
            | _ => false) andalso
         !yields > 2 andalso !generated = 4 andalso same_work andalso
         (case later of
              SOME node =>
                Term.aconv (search_target node)
                  best_large_solution_tm
            | NONE => false) andalso
         (case clasetSearch.resume_frontier session of
              clasetSearch.FrontierExhausted => true
            | _ => false)
       end)

val _ =
  test
    ("frontier yields keep every solution from one expansion",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = SOME 1, applications = SOME 1,
              normalization = NONE}
         fun expand node =
           if Term.aconv (search_target node) best_root_tm then
             seq.fromList
               [search_singleton best_small_solution_tm,
                search_singleton best_large_solution_tm]
           else seq.empty
         fun satisfied node =
           Term.aconv (search_target node) best_small_solution_tm orelse
           Term.aconv (search_target node) best_large_solution_tm
         val session =
           clasetSearch.new_best_session traceUtil.silent
             budget satisfied expand
             (search_singleton best_root_tm)
         val first = clasetSearch.resume_frontier session
         val _ = searchBudget.extend budget searchBudget.Candidate 3
         val next = clasetSearch.resume_frontier session
         val after = clasetSearch.resume_frontier session
         val end_result = clasetSearch.resume_frontier session
       in
         (case first of
              clasetSearch.FrontierYielded
                {kind = searchBudget.Candidate, ...} => true
            | _ => false) andalso
         (case (next, after) of
              (clasetSearch.FrontierResult {node = left, ...},
               clasetSearch.FrontierResult {node = right, ...}) =>
                 Term.aconv (search_target left)
                   best_small_solution_tm andalso
                 Term.aconv (search_target right)
                   best_large_solution_tm
            | _ => false) andalso
         (case end_result of
              clasetSearch.FrontierExhausted => true
            | _ => false)
       end)

val _ =
  test
    ("duplicate child floods spend candidate work but few expansions",
     fn () =>
       let
         fun expand node =
           if Term.aconv (search_target node) best_root_tm then
             seq.fromList
               (List.tabulate
                 (251, fn _ => search_singleton best_small_tm))
           else seq.empty
         val budget =
           searchBudget.create
             {candidates = SOME 2, applications = SOME 2,
              normalization = NONE}
         val session =
           clasetSearch.new_best_session traceUtil.silent
             budget (fn _ => false) expand
             (search_singleton best_root_tm)
         val yields = ref 0
         fun finish 0 = false
           | finish turns =
               (case clasetSearch.resume_frontier session of
                    clasetSearch.FrontierYielded
                      {kind = searchBudget.Candidate, ...} =>
                        (yields := !yields + 1;
                         searchBudget.extend budget
                           searchBudget.Candidate 7;
                         finish (turns - 1))
                  | clasetSearch.FrontierExhausted => true
                  | _ => false)
         val exhausted = finish 100
         val reference_budget = searchBudget.unbounded ()
         val reference =
           clasetSearch.resume_frontier
             (clasetSearch.new_best_session traceUtil.silent reference_budget
               (fn _ => false) expand
               (search_singleton best_root_tm))
       in
         exhausted andalso !yields > 1 andalso
         (case reference of
              clasetSearch.FrontierExhausted => true
            | _ => false) andalso
         #applications (searchBudget.usage budget) = 2 andalso
         #applications (searchBudget.usage reference_budget) = 2 andalso
         #candidates (searchBudget.usage budget) =
           #candidates (searchBudget.usage reference_budget) andalso
         #candidates (searchBudget.usage budget) > 251
       end)

val _ =
  test
    ("an inner frontier cutoff retains its cursor and interrupts propagate",
     fn () =>
       let
         val inner =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         fun limited _ =
           (searchBudget.charge inner searchBudget.Candidate;
            seq.empty)
         val session =
           clasetSearch.new_best_session traceUtil.silent
             (searchBudget.unbounded ()) (fn _ => false) limited
             (search_singleton best_root_tm)
         val cutoff = clasetSearch.resume_frontier session
         val _ = searchBudget.extend inner searchBudget.Candidate 1
         val resumed = clasetSearch.resume_frontier session
         val interrupted_session =
           clasetSearch.new_best_session traceUtil.silent
             (searchBudget.unbounded ()) (fn _ => false)
             (fn _ => raise Portable.Interrupt)
             (search_singleton best_root_tm)
         val interrupted =
           ((ignore
               (clasetSearch.resume_frontier interrupted_session);
             false)
            handle Portable.Interrupt => true)
       in
         interrupted andalso
         (case clasetSearch.resume_frontier interrupted_session of
              clasetSearch.FrontierExhausted => true
            | _ => false) andalso
         (case cutoff of
              clasetSearch.FrontierYielded
                {kind = searchBudget.Candidate, usage, ...} =>
                  #candidates usage = 0
            | _ => false) andalso
         (case resumed of
              clasetSearch.FrontierExhausted => true
            | _ => false)
       end)

val deepen_root_tm = Term.mk_var ("deepen_root", bool_ty)
val deepen_solution_tm = Term.mk_var ("deepen_solution", bool_ty)

val _ =
  test
    ("DEEPEN restarts and commits to its first successful bound",
     fn () =>
       let
         val attempted = ref ([] : int list)
         val later_forced = ref false
         val solved_invoked = ref false
         fun bounded _ bound node =
           (attempted := !attempted @ [bound];
            if bound < 3 then seq.empty
            else if bound = 3 then
              seq.fromList [node, search_singleton deepen_solution_tm]
            else
              (later_forced := true; seq.result node))
         val results =
           search_results
             (clasetSearch.DEEPEN traceUtil.silent (2, 7) bounded 1
               (search_singleton deepen_root_tm))
         val solved_results =
           search_results
             (clasetSearch.DEEPEN traceUtil.silent (2, 7)
               (fn _ => fn _ => fn node =>
                 (solved_invoked := true; seq.result node))
               1 (search_solved clasetMeta.empty))
       in
         !attempted = [1, 3] andalso length results = 2 andalso
         not (!later_forced) andalso List.null solved_results andalso
         not (!solved_invoked)
       end)

val _ =
  test
    ("BEST_FIRST node counter stops a runaway frontier cleanly",
     fn () =>
       let
         val saved_limit = !clasetSearch.node_limit
         fun expand node =
           let
             val next = clasetGoal.level node + 1
             val target =
               Term.mk_var
                 ("bounded_node_" ^ Int.toString next, bool_ty)
           in
             seq.result (search_singleton target)
           end
         val _ = clasetSearch.node_limit := 2
         val results =
           search_results
             (clasetSearch.BEST_FIRST traceUtil.silent (fn _ => false) expand
               (search_singleton best_root_tm))
         val count = clasetSearch.node_count ()
         val _ = clasetSearch.node_limit := saved_limit
       in
         List.null results andalso count = 2
       end)

val _ =
  test
    ("swapped implication and universal builtins are valid safe steps",
     fn () =>
       let
         val x = Term.mk_var ("swapped_builtin_x", Type.ind)
         val predicate =
           Term.mk_var
             ("swapped_builtin_predicate", Type.ind --> Type.bool)
         val universal =
           boolSyntax.mk_forall (x, Term.mk_comb (predicate, x))
         val inputs =
           [([boolSyntax.mk_neg
                (boolSyntax.mk_imp (goal_p, goal_q))], goal_r),
            ([boolSyntax.mk_neg universal], goal_r)]
         val _ =
           List.app
             (fn input =>
               ignore
                 (test_valid
                   (classicalLib.SAFE_STEP_TAC []) input))
             inputs
         val beta_p = Term.mk_var ("swapped_beta_p", Type.bool)
         val abstraction =
           Term.mk_abs
             (beta_p, boolSyntax.mk_imp (beta_p, goal_q))
         val beta_implication = Term.mk_comb (abstraction, goal_p)
         val beta_goal =
           ([], boolSyntax.mk_imp
             (boolSyntax.mk_neg beta_implication,
              boolSyntax.mk_imp (goal_q, goal_p)))
         val (residues, _) =
           test_valid (classicalLib.FAST_TAC []) beta_goal
       in
         List.null residues
       end
       handle error as HOL_ERR _ =>
         (Feedback.HOL_MESG (Feedback.exn_to_string error); false))

(* Pelletier fast-parity corpus: HOL4 translations of Pelletier 1--17 and
   of 24, 26 and 28, the easy-quantifier problems for which Paulson's
   blast report (Table 1) records successful Isabelle Fast_tac runs.  The
   BLAST_TAC corpus in src/auto/blast/selftest.sml covers Pelletier
   1--46, 52 and 62. *)

val pelletier_fast_corpus : (int * term) list =
  [(1, “(P ==> Q) <=> (~Q ==> ~P)”),
   (2, “~~P <=> P”),
   (3, “~(P ==> Q) ==> (Q ==> P)”),
   (4, “(~P ==> Q) <=> (~Q ==> P)”),
   (5, “((P \/ Q) ==> (P \/ R)) ==> (P \/ (Q ==> R))”),
   (6, “P \/ ~P”),
   (7, “P \/ ~~~P”),
   (8, “((P ==> Q) ==> P) ==> P”),
   (9, “((P \/ Q) /\ (~P \/ Q) /\ (P \/ ~Q)) ==>
         ~(~P \/ ~Q)”),
   (10, “(Q ==> R) /\ (R ==> P /\ Q) /\ (P ==> Q \/ R) ==>
          (P <=> Q)”),
   (11, “P <=> P”),
   (12, “((P <=> Q) <=> R) <=> (P <=> (Q <=> R))”),
   (13, “(P \/ (Q /\ R)) <=> ((P \/ Q) /\ (P \/ R))”),
   (14, “(P <=> Q) <=> ((Q \/ ~P) /\ (~Q \/ P))”),
   (15, “(P ==> Q) <=> (~P \/ Q)”),
   (16, “(P ==> Q) \/ (Q ==> P)”),
   (17, “((P /\ (Q ==> R)) ==> ss) <=>
          ((~P \/ Q \/ ss) /\ (~P \/ ~R \/ ss))”),
   (24, “~(?x:'a. ss x /\ Q x) /\
          (!x. P x ==> Q x \/ R x) /\
          (~(?x. P x) ==> ?x. Q x) /\
          (!x. Q x \/ R x ==> ss x) ==>
          ?x. P x /\ R x”),
   (26, “((?x:'a. p x) <=> (?x. q x)) /\
          (!x y. p x /\ q y ==> (r x <=> s y)) ==>
          ((!x. p x ==> r x) <=> (!x. q x ==> s x))”),
   (28, “(!x:'a. P x ==> (!y. Q y)) /\
          ((!x. Q x \/ R x) ==> ?x. Q x /\ ss x) /\
          ((?x. ss x) ==> !x. L x ==> M x) ==>
          (!x. P x /\ L x ==> M x)”)]

val pelletier_fast_budget = Time.fromSeconds 30
val pelletier_fast_solved = ref 0

fun run_pelletier_fast (number, proposition) =
  let
    val name = "FAST_TAC Pelletier " ^ Int.toString number
    val _ = tprint name
    val start = Time.now ()
    val timed_out = ref false
    val result =
      SOME
        (autoTestTimeout.apply pelletier_fast_budget
          (fn () =>
            test_valid
              (classicalLib.FAST_TAC []) ([], proposition)) ())
      handle autoTestTimeout.TIMEOUT _ => (timed_out := true; NONE)
           | HOL_ERR _ => NONE
    val elapsed = Time.- (Time.now (), start)
    val solved =
      case result of
          SOME (residues, _) => List.null residues
        | NONE => false
    val within_budget = Time.< (elapsed, pelletier_fast_budget)
  in
    if solved andalso within_budget then
      (pelletier_fast_solved := !pelletier_fast_solved + 1; OK ())
    else if !timed_out orelse not within_budget then
      die (name ^ " exceeded its 30 second budget")
    else
      die (name ^ " did not solve the goal")
  end

val _ = List.app run_pelletier_fast pelletier_fast_corpus

val _ =
  test
    ("FAST_TAC Pelletier solved-goal count",
     fn () =>
       !pelletier_fast_solved = length pelletier_fast_corpus andalso
       !pelletier_fast_solved = 20)

val _ =
  test
    ("commitment prunes alternatives whose bindings cannot reach a sibling",
     fn () =>
       let
         val rigid = Term.mk_var ("prune_rigid", bool_ty)
         val (meta, store0) = bool_meta [] clasetMeta.empty
         val store1 = the_store (clasetMeta.bind (meta, boolSyntax.T) store0)
         val root =
           search_node
             [{params = [], asl = [], w = meta},
              {params = [], asl = [], w = rigid}]
             store0
         fun child () =
           search_node [{params = [], asl = [], w = rigid}] store1
         val expansions = ref 0
         fun expand node =
           (expansions := !expansions + 1;
            case clasetGoal.goals node of
                [_, _] => seq.fromList [child (), child ()]
              | [_] => seq.result (search_solved (clasetGoal.store node))
              | _ => seq.empty)
         val results =
           search_results (clasetSearch.DEPTH_SOLVE traceUtil.silent
             expand root)
       in
         length results = 1 andalso !expansions = 2
       end)

val _ =
  test
    ("commitment keeps alternatives binding an indirect sibling metavariable",
     fn () =>
       let
         val (tymeta, type_store) =
           clasetMeta.new_tymeta clasetMeta.empty
         val (outer, fresh_store) =
           clasetMeta.new_meta {allow = [], ty = tymeta} type_store
         val (middle, fresh_store) =
           clasetMeta.new_meta {allow = [], ty = tymeta} fresh_store
         val (shared, unbound_store) =
           clasetMeta.new_meta {allow = [], ty = tymeta} fresh_store
         val chained_store =
           the_store (clasetMeta.bind (outer, middle) unbound_store)
         val chained_store =
           the_store (clasetMeta.bind (middle, shared) chained_store)
         val store0 =
           the_store (clasetMeta.bind_ty (tymeta, bool_ty) chained_store)
         val true_store =
           the_store (clasetMeta.bind (shared, boolSyntax.T) store0)
         val false_store =
           the_store (clasetMeta.bind (shared, boolSyntax.F) store0)
         val root =
           search_node
             [{params = [], asl = [], w = shared},
              {params = [], asl = [], w = outer}]
             store0
         fun child store =
           clasetGoal.replace_goal root {pos = 1, children = [], store = store}
         val expansions = ref 0
         fun expand node =
           (expansions := !expansions + 1;
            case clasetGoal.goals node of
                [_, _] =>
                  seq.fromList [child true_store, child false_store]
              | [_] =>
                  if Term.aconv (#2 (clasetGoal.render node 1)) boolSyntax.F
                  then seq.result (search_solved (clasetGoal.store node))
                  else seq.empty
              | _ => seq.empty)
         val results =
           search_results (clasetSearch.DEPTH_SOLVE traceUtil.silent
             expand root)
       in
         length results = 1 andalso !expansions = 3
       end)

val _ =
  test
    ("commitment follows type dependencies inside term binding residues",
     fn () =>
       let
         val (outer_ty, store) = clasetMeta.new_tymeta clasetMeta.empty
         val (middle_ty, store) = clasetMeta.new_tymeta store
         val (inner_ty, store) = clasetMeta.new_tymeta store
         val (sibling, store) = bool_meta [] store
         val arb = boolSyntax.mk_arb outer_ty
         val store = the_store
           (clasetMeta.bind (sibling, boolSyntax.mk_eq (arb, arb)) store)
         val store = the_store
           (clasetMeta.bind_ty (outer_ty, middle_ty) store)
         val store = the_store
           (clasetMeta.bind_ty (middle_ty, inner_ty) store)
         val root = search_node
           [{params = [], asl = [], w = boolSyntax.T},
            {params = [], asl = [], w = sibling}] store
         fun child ty =
           clasetGoal.replace_goal root
             {pos = 1, children = [],
              store = the_store (clasetMeta.bind_ty (inner_ty, ty) store)}
         fun expand node =
           case clasetGoal.goals node of
               [_, _] => seq.fromList [child alpha, child bool_ty]
             | [_] =>
                 if Term.type_of (boolSyntax.lhs
                      (#2 (clasetGoal.render node 1))) = bool_ty
                 then seq.result (search_solved (clasetGoal.store node))
                 else seq.empty
             | _ => seq.empty
       in
         length (search_results (clasetSearch.DEPTH_SOLVE traceUtil.silent
           expand root)) = 1
       end)

val _ =
  test
    ("commitment does not mistake a solved later sibling for the active goal",
     fn () =>
       let
         val active = Term.mk_var ("prune_active", bool_ty)
         val later = Term.mk_var ("prune_later", bool_ty)
         val dead = Term.mk_var ("prune_dead", bool_ty)
         val live = Term.mk_var ("prune_live", bool_ty)
         val root =
           search_node
             [{params = [], asl = [], w = active},
              {params = [], asl = [], w = later}]
             clasetMeta.empty
         fun expand node =
           case clasetGoal.goals node of
               [_, _] =>
                 seq.fromList
                   [search_singleton dead, search_singleton live]
             | [_] =>
                 if Term.aconv (search_target node) live then
                   seq.result (search_solved (clasetGoal.store node))
                 else seq.empty
             | _ => seq.empty
       in
         length
           (search_results (clasetSearch.DEPTH_SOLVE traceUtil.silent
             expand root)) = 1
       end)

val _ =
  test
    ("classical trace levels report summaries and full candidates",
     fn () =>
       let
         val notices = ref ([] : string list)
         fun remember message = notices := message :: !notices
         val _ =
           Lib.with_flag
             (Feedback.MESG_outstream, remember)
             (fn () =>
               ignore
                 (search_results
                   (clasetSearch.BEST_FIRST
                     (traceUtil.level_of clasetReplay.tracer
                       (HOLFlags.set_flagC
                         (traceUtil.flag clasetReplay.tracer, 3)
                         (Context.snapshot ())))
                     (fn _ => false)
                     (fn _ => seq.empty)
                     (search_singleton best_root_tm)))) ()
       in
         List.exists (String.isSubstring "best-first expansion") (!notices)
         andalso
         List.exists (String.isSubstring "candidate:") (!notices)
         andalso
         List.exists (String.isSubstring "search exhausted") (!notices)
       end)

(* A step tactic consults only the context it is applied in.  The
   instantiating step has no wrappers to hand it to, so nothing reads one
   at all. *)
val _ =
  test
    ("CS_INST_STEP_TAC reads no ambient context in a proof",
     fn () =>
       let
         val p = mk_var ("inst_step_p", bool_ty)
         val goal = ([p], p)
         val ctxt = Context.snapshot ()
         val warnings = ref ([] : string list)
         fun run () =
           (Context.set_ambient_report_level 2;
            Lib.with_flag
              (Feedback.WARNING_outstream,
               fn s => warnings := s :: !warnings)
              (Context.in_proof
                 (fn () =>
                    Lib.total
                      (classicalLib.CS_INST_STEP_TAC clasetLib.empty_cs
                         goal) ctxt))
              ())
         val _ =
           Portable.finally (fn () => Context.set_ambient_report_level 1)
             run ()
       in
         null (!warnings)
       end)

(* A search tactic reports at the classical.trace level of the context it
   is run in; the ambient level, which runtac's context starts from and
   trace_tac then overrides, is not consulted. *)
val _ =
  test
    ("classical search tactics trace at their context's level",
     fn () =>
       let
         fun notices_of ambient tactic =
           let
             val notices = ref ([] : string list)
             fun remember message = notices := message :: !notices
             val old_trace = HOLFlags.current_trace "classical.trace"
             fun attempt () =
               (HOLFlags.set_trace "classical.trace" ambient;
                ignore (Lib.total (runtac tactic) ([], boolSyntax.F)))
             val _ =
               Portable.finally
                 (fn () => HOLFlags.set_trace "classical.trace" old_trace)
                 (Lib.with_flag (Feedback.MESG_outstream, remember) attempt)
                 ()
           in
             !notices
           end
         val best = NTactical.DETERM (classicalLib.CS_BEST_TAC
                                        clasetLib.empty_cs)
         val exhausted = List.exists (String.isSubstring "search exhausted")
       in
         exhausted
           (notices_of 0 (Tactical.trace_tac ("classical.trace", 1) best))
         andalso
         null (notices_of 3 (Tactical.trace_tac ("classical.trace", 0) best))
       end)

(* Public and claset-explicit driver surfaces. *)

fun tactic_solves tactic goal =
  let val (residues, _) = test_valid tactic goal
  in List.null residues end

(* A membership in an unknown set is looked up applied too, after the
   rest: a rule about an application of one argument chooses the set,
   here [$~], also where another rule applies first and leads nowhere. *)
val _ =
  test
    ("a rule stated applied chooses an unknown set",
     fn () =>
       let
         val r = Term.mk_var ("applied_r", Type.bool)
         val negated_truth = boolSyntax.mk_neg boolSyntax.T
         val contradiction =
           MP (Thm.NOT_ELIM (ASSUME negated_truth)) boolTheory.TRUTH
         val not_true =
           Thm.GEN r (DISCH negated_truth (Drule.CONTR r contradiction))
         val not_false = Drule.EQF_ELIM (REFL boolSyntax.F)
         val exists =
           [("applied-exists", clasetSeedTheory.EXISTS_INTRO_THM)]
         val x = Term.mk_var ("applied_x", Type.bool)
         val s = Term.mk_var ("applied_s", Type.bool --> Type.bool)
         val member =
           Term.list_mk_comb
             (Term.inst [Type.alpha |-> Type.bool] boolSyntax.IN_tm, [x, s])
         val falsity = ASSUME boolSyntax.F
         val dead_end =
           Thm.GENL [x, s, r]
             (DISCH member (DISCH boolSyntax.F (Drule.CONTR r falsity)))
         val elim_cs =
           add_elims [("applied-elim", not_true)]
             (add_intros exists clasetLib.empty_cs)
         val dead_end_cs =
           add_elims [("applied-dead-end", dead_end)] elim_cs
         val intro_cs =
           add_intros (("applied-intro", not_false) :: exists)
             clasetLib.empty_cs
         fun solves cs goal =
           tactic_solves (NTactical.DETERM (classicalLib.CS_BEST_TAC cs))
             ([], goal)
           handle HOL_ERR _ => false
       in
         solves elim_cs ``?s. T IN s ==> F`` andalso
         solves dead_end_cs ``?s. T IN s ==> F`` andalso
         solves intro_cs ``?s. F IN s``
       end)

val driver_witness = Term.mk_var ("driver_witness", Type.ind)
val driver_constant = Term.mk_var ("driver_constant", Type.ind)
val driver_exists_goal : Abbrev.goal =
  ([], boolSyntax.mk_exists
    (driver_witness,
     boolSyntax.mk_eq (driver_witness, driver_constant)))

val _ =
  test
    ("FAST_TAC instantiates a witness and replays the solution",
     fn () => tactic_solves (classicalLib.FAST_TAC []) driver_exists_goal)

(* The universal assumption is the rule, and one of its premises is a
   negated equality: the branch that assumes the equality has to keep the
   goal's own variables, or the contradiction that settles the unknown no
   longer finds them. *)
val _ =
  test
    ("FAST_TAC chains through a negated-equality guard",
     fn () =>
       tactic_solves (classicalLib.FAST_TAC [])
         ([], “(!l:'a. l <> a ==> q l) ==> b <> a ==> q b”) andalso
       tactic_solves (classicalLib.FAST_TAC [])
         ([], “(!l r:'a. ss l /\ ss r /\ l <> r ==> p l r) ==>
               (!x y:'a. p x y ==> q x y) ==>
               ss c ==> ss d ==> c <> d ==> q c d”))

(* Eta contracts [!x. P x] to [$! P], and [dest_forall] fails on the
   contracted form, so as posed such a goal has no binder a step can take
   apart.  The goal normalisation spells the quantifier back out, which is
   what makes the two spellings one goal. *)
val _ =
  test
    ("an eta-contracted universal goal is still stripped",
     fn () =>
       let
         val expanded =
           “(!x:'a. eta_goal_q x ==> eta_goal_p x) ==>
            (!x:'a. eta_goal_q x) ==> !x:'a. eta_goal_p x”
         val contracted =
           boolSyntax.rhs (concl
             (Conv.RAND_CONV
               (Conv.RAND_CONV (Conv.RAND_CONV Drule.ETA_CONV))
               expanded))
       in
         not (Term.aconv contracted expanded) andalso
         tactic_solves (classicalLib.FAST_TAC []) ([], contracted)
       end)

val _ =
  test
    ("single engine step drivers replay their resulting nodes",
     fn () =>
       let
         val implication = boolSyntax.mk_imp (goal_p, goal_q)
         val goal = ([], implication)
         val expected = [([], goal_q)]
         val (step_goals, _) =
           test_valid (classicalLib.STEP_TAC []) goal
         val (slow_goals, _) =
           test_valid (classicalLib.SLOW_STEP_TAC []) goal
         val (inst_goals, _) =
           test_valid
             (classicalLib.INST_STEP_TAC [])
             ([goal_p], goal_p)
       in
         same_goals step_goals expected andalso
         same_goals slow_goals expected andalso
         List.null inst_goals
       end)

fun nested_exists 0 body = body
  | nested_exists count body =
      let
        val witness =
          Term.mk_var
            ("deep_witness_" ^ Int.toString count, Type.ind)
      in
        boolSyntax.mk_exists
          (witness, nested_exists (count - 1) body)
      end

val _ =
  test
    ("DEEPEN supports a raised programmatic start beyond four",
     fn () =>
       let
         val goal = ([], nested_exists 5 boolSyntax.T)
         val tactic =
           NTactical.DETERM
             (classicalLib.CS_DEEPEN_TAC (clasetLib.the_claset ())
               {start = 6})
       in
         tactic_solves tactic goal andalso
         tactic_solves (classicalLib.DEEPEN_TAC []) goal
       end)

val _ =
  test
    ("DEEPEN saturates safe siblings before bounded search",
     fn () =>
       let
         val x = Term.mk_var ("deepen_safe_x", Type.ind)
         val a = Term.mk_var ("deepen_safe_a", Type.ind)
         val b = Term.mk_var ("deepen_safe_b", Type.ind)
         val left =
           boolSyntax.mk_exists (x, boolSyntax.mk_eq (x, a))
         val right =
           boolSyntax.mk_exists (x, boolSyntax.mk_eq (x, b))
         val goal = ([], boolSyntax.mk_conj (left, right))
         val tactic =
           NTactical.DETERM
             (classicalLib.CS_DEEPEN_TAC (clasetLib.the_claset ())
               {start = 1})
       in
         tactic_solves tactic goal
       end)

fun depth_duplication_fixture () =
  let
    val bound = Term.mk_var ("depth_duplication_bound", Type.ind)
    val left = Term.mk_var ("depth_duplication_left", Type.ind)
    val right = Term.mk_var ("depth_duplication_right", Type.ind)
    val predicate =
      Term.mk_var
        ("depth_duplication_predicate", Type.ind --> Type.bool)
    val pbound = mk_comb (predicate, bound)
    val pleft = mk_comb (predicate, left)
    val pright = mk_comb (predicate, right)
    val target = boolSyntax.mk_eq (pleft, pright)
    val equality =
      TRANS (Drule.EQT_INTRO (ASSUME pleft))
        (SYM (Drule.EQT_INTRO (ASSUME pright)))
    val bridge = DISCH pleft (DISCH pright equality)
    val cs =
      add_elims
        [("depth-duplication-forall",
          clasetSeedTheory.FORALL_ELIM_THM),
         ("depth-duplication-bridge", bridge)]
        clasetLib.empty_cs
  in
    (cs, ([boolSyntax.mk_forall (bound, pbound)], target))
  end

val _ =
  test
    ("CS_DEPTH_SOLVE_TAC distinguishes duplication at one bound",
     fn () =>
       let
         val (cs, goal) = depth_duplication_fixture ()
         fun depth dup =
           NTactical.DETERM
             (classicalLib.CS_DEPTH_SOLVE_TAC {dup = dup} 3 cs)
       in
         tactic_solves (depth true) goal andalso
         tactic_fails (depth false) goal
       end)

val _ =
  test
    ("CS_DEEPEN_TAC retains duplicating bounded-search behavior",
     fn () =>
       let
         val (cs, goal) = depth_duplication_fixture ()
         val tactic =
           NTactical.DETERM
             (classicalLib.CS_DEEPEN_TAC cs {start = 3})
       in
         tactic_solves tactic goal
       end)

(* An unsafe destruction rule whose conclusion carries an unknown that none
   of its own premises fixes.  The rule leaves two goals: the premise
   [~ p v], which stands on the unknown, and the conclusion, which the
   caller's goal settles.  The premise stands on the unknown applied to a
   parameter, which no assumption here matches, so a search that insists on
   it abandons a state it can solve and the rule is unusable however deep
   the search goes.  The claset holds nothing but the rule, so this is the
   only route to the goal. *)
val selection_fixture =
  let
    val predicate_ty = Type.mk_type ("fun", [Type.ind, bool_ty])
    val element = Term.mk_var ("selection_element", Type.ind)
    val predicate = Term.mk_var ("selection_predicate", predicate_ty)
    val bound = Term.mk_var ("selection_bound", Type.ind)
    val major = Term.mk_var ("selection_major", predicate_ty)
    val flaw = Term.mk_var ("selection_flaw", predicate_ty)
    val witness = Term.mk_var ("selection_witness", Type.ind)

    val major_premise = Term.mk_comb (major, element)
    val negated_instance =
      boolSyntax.mk_neg (Term.mk_comb (predicate, element))
    val universal =
      boolSyntax.mk_forall (bound, Term.mk_comb (predicate, bound))
    val instance = SPEC element (ASSUME universal)
    val absurd = MP (NOT_ELIM (ASSUME negated_instance)) instance
    val rule =
      GENL [element, predicate]
        (DISCH major_premise
          (DISCH negated_instance
            (NOT_INTRO (DISCH universal absurd))))

    val other = Term.mk_var ("selection_other", predicate_ty)
    fun body term =
      boolSyntax.mk_conj
        (Term.mk_comb (flaw, term), Term.mk_comb (other, term))
    val goal : Abbrev.goal =
      ([Term.mk_comb (major, witness), boolSyntax.mk_neg (body witness)],
       boolSyntax.mk_neg (boolSyntax.mk_forall (bound, body bound)))
    val cs =
      clasetLib.add_rule
        {kind = clasetRules.Dest, safe = false, prio = NONE}
        ("selection-dest", rule) clasetLib.empty_cs
  in
    (cs, goal)
  end

val _ =
  test
    ("the bounded depth search takes the goal a rule's unknown is settled \
     \in, not the goal that stands on it",
     fn () =>
       let
         val (cs, goal) = selection_fixture
       in
         tactic_solves
           (NTactical.DETERM
             (classicalLib.CS_DEPTH_SOLVE_TAC {dup = true} 4 cs)) goal
       end)

val _ =
  test
    ("CS_DEEPEN_TAC reaches the same rule",
     fn () =>
       let
         val (cs, goal) = selection_fixture
       in
         tactic_solves
           (NTactical.DETERM (classicalLib.CS_DEEPEN_TAC cs {start = 4}))
           goal
       end)

val _ =
  test
    ("CS_FAST_TAC reaches the same rule",
     fn () =>
       let
         val (cs, goal) = selection_fixture
       in
         tactic_solves
           (NTactical.DETERM (classicalLib.CS_FAST_TAC cs)) goal
       end)

val _ =
  test
    ("all solve-completely drivers fail cleanly on a non-theorem",
     fn () =>
       let
         val goal = ([], Term.mk_var ("driver_non_theorem", bool_ty))
         val drivers =
           [classicalLib.FAST_TAC [], classicalLib.SLOW_TAC [],
            classicalLib.BEST_TAC [], classicalLib.SLOW_BEST_TAC [],
            classicalLib.FIRST_BEST_TAC [], classicalLib.ASTAR_TAC [],
            classicalLib.SLOW_ASTAR_TAC [], classicalLib.DEEPEN_TAC []]
       in
         List.all (fn tactic => tactic_fails tactic goal) drivers
       end)

val _ =
  test
    ("frontier drivers replay Tactical.VALID-checked solutions",
     fn () =>
       let
         val drivers =
           [classicalLib.BEST_TAC [],
            classicalLib.SLOW_BEST_TAC [],
            classicalLib.FIRST_BEST_TAC [],
            classicalLib.ASTAR_TAC [],
            classicalLib.SLOW_ASTAR_TAC []]
       in
         List.all
           (fn tactic => tactic_solves tactic driver_exists_goal)
           drivers
       end)

(* Eigenvariable discipline through every driver. *)

val complete_drivers =
  [("FAST_TAC", classicalLib.FAST_TAC []),
   ("SLOW_TAC", classicalLib.SLOW_TAC []),
   ("BEST_TAC", classicalLib.BEST_TAC []),
   ("SLOW_BEST_TAC", classicalLib.SLOW_BEST_TAC []),
   ("FIRST_BEST_TAC", classicalLib.FIRST_BEST_TAC []),
   ("ASTAR_TAC", classicalLib.ASTAR_TAC []),
   ("SLOW_ASTAR_TAC", classicalLib.SLOW_ASTAR_TAC []),
   ("DEEPEN_TAC", classicalLib.DEEPEN_TAC [])]

val eigen_x = Term.mk_var ("eigen_x", Type.ind)
val eigen_y = Term.mk_var ("eigen_y", Type.ind)
val eigen_z = Term.mk_var ("eigen_z", Type.ind)
val eigen_predicate =
  Term.mk_var
    ("eigen_predicate", Type.ind --> Type.ind --> Type.bool)

fun eigen_app left right =
  Term.list_mk_comb (eigen_predicate, [left, right])

val early_meta_non_theorem : Abbrev.goal =
  ([], boolSyntax.mk_exists
    (eigen_x,
     boolSyntax.mk_forall
       (eigen_y, boolSyntax.mk_eq (eigen_x, eigen_y))))

val dual_eigen_non_theorem : Abbrev.goal =
  ([], boolSyntax.mk_imp
    (boolSyntax.mk_forall
      (eigen_x,
       boolSyntax.mk_exists
         (eigen_y, eigen_app eigen_x eigen_y)),
     boolSyntax.mk_exists
       (eigen_y,
        boolSyntax.mk_forall
          (eigen_x, eigen_app eigen_x eigen_y))))

val sibling_eigen_non_theorem : Abbrev.goal =
  ([], boolSyntax.mk_exists
    (eigen_z,
     boolSyntax.mk_conj
       (boolSyntax.mk_forall
         (eigen_x, boolSyntax.mk_eq (eigen_z, eigen_x)),
        boolSyntax.mk_eq (eigen_z, eigen_z))))

fun every_driver_fails goal =
  List.all (fn (_, tactic) => tactic_fails tactic goal) complete_drivers

val _ =
  test
    ("all drivers reject capture by a later eigenvariable",
     fn () => every_driver_fails early_meta_non_theorem)

val _ =
  test
    ("all drivers reject the dual quantifier interchange",
     fn () => every_driver_fails dual_eigen_non_theorem)

val _ =
  test
    ("all drivers reject capture from a sibling-local parameter",
     fn () => every_driver_fails sibling_eigen_non_theorem)

(* Replay and grounding at the driver boundary. *)

fun theorem_equal left right =
  Term.aconv (concl left) (concl right) andalso
  ListPair.allEq
    (fn (left_hyp, right_hyp) => Term.aconv left_hyp right_hyp)
    (hyp left, hyp right)

fun solved_theorem tactic goal =
  let
    val (residues, validation) = test_valid tactic goal
  in
    if List.null residues then validation []
    else raise Fail "a complete driver left residual goals"
  end

val _ =
  test
    ("every complete driver success passes Tactical.VALID replay",
     fn () =>
       List.all
         (fn (_, tactic) =>
           tactic_solves tactic driver_exists_goal)
         complete_drivers)

val _ =
  test
    ("grounded driver theorems are deterministic across identical runs",
     fn () =>
       List.all
         (fn (_, tactic) =>
           theorem_equal
             (solved_theorem tactic driver_exists_goal)
             (solved_theorem tactic driver_exists_goal))
         complete_drivers)

val _ =
  test
    ("safe wrapper sees metavariable goals inside a complete driver",
     fn () =>
       let
         val witness = Term.mk_var ("wrapper_driver_witness", Type.bool)
         val target =
           boolSyntax.mk_exists
             (witness, boolSyntax.mk_conj (witness, witness))
         val saw_marked_goal = ref false

         fun observed_conjunction (goal as (_, conclusion)) ctxt =
           (if List.exists clasetMeta.is_meta (free_vars conclusion) then
              saw_marked_goal := true
            else ();
            Tactic.CONJ_TAC goal ctxt)

         val cs =
           clasetLib.add_safe_wrapper
             ("driver-meta-conjunction",
              safe_before observed_conjunction)
             (clasetLib.the_claset ())
         val tactic = NTactical.DETERM (classicalLib.CS_FAST_TAC cs)
       in
         tactic_solves tactic ([], target) andalso !saw_marked_goal
       end)

(* Driver selection, bounds, and dynamic pruning. *)

val _ =
  test
    ("SLOW backtracks past the instantiation rung that commits FAST",
     fn () =>
       let
         val schematic = Term.mk_var ("driver_slow_m", Type.ind)
         val constant = Term.mk_var ("driver_slow_c", Type.ind)
         val predicate =
           Term.mk_var ("driver_slow_p", Type.ind --> Type.bool)
         val available = mk_comb (predicate, constant)
         val unsafe_p = Term.mk_var ("driver_slow_u", Type.bool)
         val reflexive = boolSyntax.mk_eq (schematic, schematic)
         (* True for every instance, but this claset has no rule for
            double negation. *)
         val blocked = boolSyntax.mk_imp
           (reflexive, boolSyntax.mk_neg (boolSyntax.mk_neg reflexive))
         val inst_rule =
           GEN schematic (DISCH blocked boolTheory.TRUTH)
         val unsafe_rule =
           GEN unsafe_p (DISCH unsafe_p boolTheory.TRUTH)
         val cs =
           add_intros [("driver-unsafe", unsafe_rule)]
             (add_sintros [("driver-inst", inst_rule)]
               clasetLib.empty_cs)
         val goal = ([available], boolSyntax.T)
         val fast = NTactical.DETERM (classicalLib.CS_FAST_TAC cs)
         val slow = NTactical.DETERM (classicalLib.CS_SLOW_TAC cs)
       in
         tactic_fails fast goal andalso tactic_solves slow goal
       end)

val _ =
  test
    ("BEST driver expands the smaller child before an earlier large one",
     fn () =>
       let
         (* Two fixed propositions of different size, and fixed means
            closed: a free variable in a rule is a parameter the matcher
            may instantiate, never a particular proposition. *)
         val opaque = Term.inst [Type.alpha |-> bool_ty] boolSyntax.arb
         val opaque_pad =
           Term.inst [Type.alpha |-> (bool_ty --> bool_ty)]
             boolSyntax.arb
         fun pad 0 tm = tm
           | pad count tm = pad (count - 1) (mk_comb (opaque_pad, tm))
         val small = opaque
         val large = pad 5 small
         val large_rule = DISCH large boolTheory.TRUTH
         val small_rule = DISCH small boolTheory.TRUTH
         val visited = ref ([] : term list)

         fun observe base (goal as (_, target)) ctxt =
           (visited := target :: !visited; base goal ctxt)

         val plain_cs =
           add_intros
             [("best-driver-small", small_rule),
              ("best-driver-large", large_rule)]
             clasetLib.empty_cs
         val cs =
           clasetLib.add_safe_wrapper ("best-driver-observe", observe)
             plain_cs
         val goal = ([large, small], boolSyntax.T)
         val first_target =
           case first_step (clasetStep.step_in (Context.snapshot ()))
                  plain_cs goal of
               NONE => raise Fail "expected a large first alternative"
             | SOME (_, node) => #2 (the_singleton (rendered_goals node))
         val tactic = NTactical.DETERM (classicalLib.CS_BEST_TAC cs)
         val solved = tactic_solves tactic goal
         val order = List.rev (!visited)
       in
         Term.aconv first_target large andalso solved
         andalso length order >= 2
         andalso Term.aconv (List.nth (order, 1)) small
       end)

fun depth_solves cs bound node =
  List.exists
    (List.null o clasetGoal.goals o #2)
    (drain_steps
      (clasetStep.depth_step_in_with NONE ignore
         (Context.snapshot ()) cs (clasetLib.dup_part cs) bound (node, 1)))

val _ =
  test
    ("DEEPEN accounting leaves safe steps and inst0 free",
     fn () =>
       let
         val implication = boolSyntax.mk_imp (phase1_pa, phase1_pa)
         val safe_node = clasetGoal.from_goal ([], implication)
         val (meta, store) = bool_meta [] clasetMeta.empty
         val inst0_node =
           create_node
             {goals = [{params = [], asl = [phase1_pa], w = meta}],
              store = store, level = 0}
         val cs = clasetLib.the_claset ()
       in
         depth_solves cs 0 safe_node andalso
         depth_solves cs 0 inst0_node
       end)

val _ =
  test
    ("DEEPEN charges exactly one for an unsafe witness step",
     fn () =>
       let
         val witness = Term.mk_var ("bound_witness", Type.ind)
         val constant = Term.mk_var ("bound_constant", Type.ind)
         val predicate =
           Term.mk_var ("bound_predicate", Type.ind --> Type.bool)
         val fact = mk_comb (predicate, constant)
         val target =
           boolSyntax.mk_exists
             (witness, mk_comb (predicate, witness))
         val node = clasetGoal.from_goal ([fact], target)
         val cs = clasetLib.the_claset ()
       in
         not (depth_solves cs 0 node) andalso depth_solves cs 1 node
       end)

val _ =
  test
    ("DEEPEN charges exactly one for a duplicating elimination",
     fn () =>
       let
         val bound = Term.mk_var ("dup_bound", Type.ind)
         val constant = Term.mk_var ("dup_constant", Type.ind)
         val predicate =
           Term.mk_var ("dup_predicate", Type.ind --> Type.bool)
         val universal =
           boolSyntax.mk_forall (bound, mk_comb (predicate, bound))
         val target = mk_comb (predicate, constant)
         val node = clasetGoal.from_goal ([universal], target)
         val cs = clasetLib.the_claset ()
       in
         not (depth_solves cs 0 node) andalso depth_solves cs 1 node
       end)

val _ =
  test
    ("commitment keeps alternatives binding a shared sibling metavariable",
     fn () =>
       let
         val (shared, store0) = bool_meta [] clasetMeta.empty
         val true_store =
           the_store (clasetMeta.bind (shared, boolSyntax.T) store0)
         val false_store =
           the_store (clasetMeta.bind (shared, boolSyntax.F) store0)
         val root =
           search_node
             [{params = [], asl = [], w = shared},
              {params = [], asl = [], w = shared}]
             store0
         fun child store =
           search_node [{params = [], asl = [], w = shared}] store
         val steps = ref 0
         fun expand node =
           (steps := !steps + 1;
            case clasetGoal.goals node of
                [_, _] =>
                  seq.fromList [child true_store, child false_store]
              | [_] =>
                  if Term.aconv (#2 (clasetGoal.render node 1))
                       boolSyntax.F
                  then seq.result
                    (search_solved (clasetGoal.store node))
                  else seq.empty
              | _ => seq.empty)
         val results =
           search_results (clasetSearch.DEPTH_SOLVE traceUtil.silent
             expand root)
       in
         length results = 1 andalso !steps = 3
       end)

val _ =
  test
    ("blast hyp-subst skips unsuitable equations and stably reorders",
     fn () =>
       let
         val x = Term.mk_var ("x", Type.bool)
         val y = Term.mk_var ("y", Type.bool)
         val a = Term.mk_var ("a", Type.bool)
         val f = Term.mk_var ("f", Type.bool --> Type.bool)
         val p = Term.mk_var ("P", Type.bool --> Type.bool)
         val q = Term.mk_var ("Q", Type.bool --> Type.bool)
         fun app operator operand = Term.mk_comb (operator, operand)
         val unsuitable = boolSyntax.mk_eq (app f x, x)
         val selected = boolSyntax.mk_eq (x, y)
         val unchanged = app p a
         val px = app p x
         val qx = app q x
         val py = app p y
         val qy = app q y
         val original =
           ([unsuitable, selected, unchanged, px, qx], py)
         val node = clasetGoal.from_goal original
         val (_, substituted) =
           case seq.cases
             (clasetStep.blast_hyp_subst_step_in (Context.snapshot ())
               (node, 1)) of
               SOME (result, _) => result
             | NONE => raise Fail "blast hyp-subst did not apply"
         val expected =
           [boolSyntax.mk_eq (app f y, y), py, qy, unchanged]
         val order_ok =
           case clasetGoal.goals substituted of
               [{asl, ...}] =>
                 ListPair.allEq
                   (fn (left, right) => Term.aconv left right)
                   (asl, expected)
             | _ => false
         val (_, closed) =
           case seq.cases
             (clasetStep.blast_assumption_step (substituted, 1)) of
               SOME (result, _) => result
             | NONE => raise Fail "substituted goal did not close"
         val grounded =
           clasetReplay.ground (clasetGoal.store closed)
             (clasetGoal.replay closed)
         val (residuals, validation) =
           test_valid (clasetReplay.REPLAY_TAC grounded) original
       in
         order_ok andalso null residuals andalso
         (ignore (validation []); true)
       end)

val _ =
  test
    ("an unsubstitutable recorded hyp-subst side falls back to the other",
     fn () =>
       let
         val x = Term.mk_var ("fallback_side_x", Type.bool)
         val y = Term.mk_var ("fallback_side_y", Type.bool)
         val a = Term.mk_var ("fallback_side_a", Type.bool)
         val z = Term.mk_var ("fallback_side_z", Type.bool)
         val p = Term.mk_var ("fallback_side_P", Type.bool --> Type.bool)
         val q = Term.mk_var ("fallback_side_Q", Type.bool --> Type.bool)
         fun app operator operand = Term.mk_comb (operator, operand)
         val redex = app (Term.mk_abs (z, x)) a
         (* The search orients the beta-reduced equality and so records the
            left side; the goal keeps the redex, where only the right side
            is substitutable and the recorded preference cannot be met. *)
         val goal =
           ([boolSyntax.mk_eq (redex, y), app p x, app q y], app q y)
         val (children, validation) =
           clasetReplay.BLAST_HYP_SUBST_TAC_AT
             {position = 1, changed = [false, true],
              side = clasetReplay.EliminateLeft} goal
             (Context.snapshot())
         val expected = ([app q redex, app p x], app q redex)
         val child_ok =
           case children of
               [child] => same_goal (child, expected)
             | _ => false
         val replayed = validation [ASSUME (app q redex)]
       in
         child_ok andalso Term.aconv (concl replayed) (app q y)
       end)

val _ =
  test
    ("blast hyp-subst does not beta-normalize equality orientation",
     fn () =>
       let
         val x = Term.mk_var ("beta_x", Type.bool)
         val y = Term.mk_var ("beta_y", Type.bool)
         val a = Term.mk_var ("beta_a", Type.bool)
         val z = Term.mk_var ("beta_z", Type.bool)
         val p = Term.mk_var ("beta_P", Type.bool --> Type.bool)
         val q = Term.mk_var ("beta_Q", Type.bool --> Type.bool)
         fun app operator operand = Term.mk_comb (operator, operand)
         val redex = app (Term.mk_abs (z, x)) a
         val equality = boolSyntax.mk_eq (redex, y)
         val px = app p x
         val qy = app q y
         val goal = ([equality, px, qy], qy)
         val (_, (children, validation)) =
           clasetReplay.COMPUTE_BLAST_HYP_SUBST_TAC_AT_IN
             (Context.snapshot ()) 1 goal
         val expected = ([app q redex, px], app q redex)
         val child_ok =
           case children of
               [child] => same_goal (child, expected)
             | _ => false
         val theorem = ASSUME (app q redex)
         val replayed = validation [theorem]
       in
         child_ok andalso Term.aconv (concl replayed) qy
       end)

val _ =
  test
    ("recorded beta-redex hyp-subst and close replay exactly",
     fn () =>
       let
         val alpha = Type.mk_vartype "'beta_replay"
         val x = Term.mk_var ("beta_replay_x", alpha)
         val y = Term.mk_var ("beta_replay_y", alpha)
         val a = Term.mk_var ("beta_replay_a", alpha)
         val z = Term.mk_var ("beta_replay_z", alpha)
         val p = Term.mk_var ("beta_replay_P", alpha --> Type.bool)
         val redex = Term.mk_comb (Term.mk_abs (z, x), a)
         val goal =
           ([boolSyntax.mk_eq (redex, y), Term.mk_comb (p, y)],
            Term.mk_comb (p, redex))
         val root = clasetGoal.from_goal goal
         val (_, substituted) =
           case seq.cases
             (clasetStep.blast_hyp_subst_step_in (Context.snapshot ())
               (root, 1)) of
               SOME (result, _) => result
             | NONE => raise Fail "beta replay substitution"
         val (_, closed) =
           case seq.cases
             (clasetStep.blast_assumption_step (substituted, 1)) of
               SOME (result, _) => result
             | NONE => raise Fail "beta replay close"
         val grounded =
           clasetReplay.ground (clasetGoal.store closed)
             (clasetGoal.replay closed)
       in
         case total
           (test_valid (clasetReplay.REPLAY_TAC grounded)) goal of
             SOME ([], validation) =>
               let
                 val theorem = validation []
               in
                 Term.term_eq (concl theorem) (#2 goal) andalso
                 HOLset.equal
                   (Thm.hypset theorem,
                    HOLset.fromList Term.compare (#1 goal))
               end
           | _ => false
       end)

val _ =
  test
    ("recorded beta/eta target contradiction replay exactly",
     fn () =>
       let
         val alpha = Type.mk_vartype "'contradiction_replay"
         val x = Term.mk_var ("contradiction_replay_x", alpha)
         val a = Term.mk_var ("contradiction_replay_a", alpha)
         val z = Term.mk_var ("contradiction_replay_z", alpha)
         val f =
           Term.mk_var
             ("contradiction_replay_f", alpha --> Type.bool)
         val p = Term.mk_var ("contradiction_replay_p", Type.bool)
         val eta = Term.mk_abs (x, Term.mk_comb (f, x))
         val q = boolSyntax.mk_eq (eta, f)
         val target = Term.mk_comb (Term.mk_abs (z, q), a)
         val goal = ([boolSyntax.mk_neg p, p], target)
         val root = clasetGoal.from_goal goal
         val (_, closed) =
           case seq.cases
             (clasetStep.blast_contradiction_step (root, 1)) of
               SOME (result, _) => result
             | NONE => raise Fail "beta/eta contradiction close"
         val grounded =
           clasetReplay.ground (clasetGoal.store closed)
             (clasetGoal.replay closed)
       in
         case total
           (test_valid (clasetReplay.REPLAY_TAC grounded)) goal of
             SOME ([], validation) =>
               let
                 val theorem = validation []
               in
                 Term.term_eq (concl theorem) (#2 goal) andalso
                 HOLset.equal
                   (Thm.hypset theorem,
                    HOLset.fromList Term.compare (#1 goal))
               end
           | _ => false
       end)

val _ =
  test
    ("unifying assumption resumes oldest first",
     fn () =>
       let
         val p = Term.mk_var ("assumption_order_p", Type.bool)
         val q = Term.mk_var ("assumption_order_q", Type.bool)
         val asl = [p, q, p]
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool} clasetMeta.empty
         val node = create_node
           {goals = [{params = [], asl = asl, w = meta}],
            store = store, level = 0}
         val results = clasetStep.blast_assumption_step (node, 1)
         fun check (position, expected) (result as (record, next)) =
           case clasetStep.kind_of record of
               clasetStep.Assumption selected =>
                 let val instance = clasetMeta.norm (clasetGoal.store next) meta
                 in selected = position andalso Term.aconv instance expected
                    andalso valid_open_replay (asl, instance) result
                 end
             | _ => false
       in
         case seq.cases results of
             SOME (first, rest) =>
               check (3, p) first andalso
               ListPair.allEq (fn (expected, result) => check expected result)
                 ([(2, q), (1, p)], drain_exact rest)
           | NONE => false
       end)

val _ =
  test
    ("unifying contradiction prefers the oldest exact assumption",
     fn () =>
       let
         val p = Term.mk_var ("contradiction_match_p", Type.bool)
         val q = Term.mk_var ("contradiction_match_q", Type.bool)
         val negative = boolSyntax.mk_neg p
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool} clasetMeta.empty
         fun positive_positions asl =
           let
             val node = create_node
               {goals = [{params = [], asl = asl, w = q}],
                store = store, level = 0}
             val results = drain_exact
               (clasetStep.blast_contradiction_step (node, 1))
           in
             List.mapPartial
               (fn (record, _) =>
                 case clasetStep.kind_of record of
                     clasetStep.Contradiction (2, position) => SOME position
                   | _ => NONE)
               results
           end
       in
         positive_positions [meta, negative, p, p] = [4] andalso
         positive_positions [meta, negative, meta] = [3, 1]
       end)

val _ =
  test
    ("a contradiction replays with the unknown and offset on opposite sides",
     fn () =>
       let
         val (i, store) =
           clasetMeta.new_meta {allow = [], ty = numSyntax.num}
             clasetMeta.empty
         val known = ``P (a + 7n) : bool``
         val wanted = ``P (^i + a) : bool``
         val target = ``q:bool``
         fun closes (p, n) =
           let
             val asl = [p, boolSyntax.mk_neg n]
             val node = create_node
               {goals = [{params = [], asl = asl, w = target}],
                store = store, level = 0}
           in
             case seq.cases (clasetStep.blast_contradiction_step (node, 1)) of
                 SOME (result as (_, next), _) =>
                   let val norm = clasetMeta.norm (clasetGoal.store next)
                   in
                     Term.aconv (norm i) ``7n`` andalso
                     valid_open_replay (map norm asl, target) result
                   end
               | NONE => false
           end
       in
         closes (known, wanted) andalso closes (wanted, known)
       end)

val _ =
  test
    ("unifying contradiction resumes with the older negative",
     fn () =>
       let
         val p = Term.mk_var ("contradiction_order_p", Type.bool)
         val q = Term.mk_var ("contradiction_order_q", Type.bool)
         val r = Term.mk_var ("contradiction_order_r", Type.bool)
         val goal = ([p, boolSyntax.mk_neg q, q, boolSyntax.mk_neg p, q], r)
         val node = clasetGoal.from_goal goal
         val results = clasetStep.blast_contradiction_step (node, 1)
         fun check (negative, positive) (result as (record, _)) =
           case clasetStep.kind_of record of
               clasetStep.Contradiction (major, minor) =>
                 major = negative andalso minor = positive andalso
                 valid_open_replay goal result
             | _ => false
       in
         case seq.cases results of
             SOME (first, rest) =>
               check (4, 1) first andalso
               (case drain_exact rest of
                    [second] => check (2, 5) second
                  | _ => false)
           | NONE => false
       end)

(* Search work is reported to the shared meter, not just to the per-search
   counter [clasetSearch.node_count]. *)
val _ =
  test
    ("classical search charges the shared work meter",
     fn () =>
       let
         val goal =
           ([] : term list,
            boolSyntax.mk_imp
              (boolSyntax.mk_imp (goal_p, goal_q),
               boolSyntax.mk_imp
                 (boolSyntax.mk_neg goal_q, boolSyntax.mk_neg goal_p)))
         val (solved, work) =
           searchWork.measure
             (fn () =>
               case total (test_valid (classicalLib.BEST_TAC [])) goal of
                   SOME ([], validation) => (ignore (validation []); true)
                 | _ => false)
       in
         solved andalso #expansions work > 0
       end)

(* [IN] is a boolTheory constant, [IN = \x f. f x], so [x IN P] and [P x] are
   one proposition written two ways.  A rule stated in either spelling has to
   reach a goal stated in the other.  These goals are not benchmark goals. *)

val member_a = Term.mk_var ("member_a", Type.ind)
val member_x = Term.mk_var ("member_x", Type.ind)
val member_p = Term.mk_var ("member_p", Type.ind --> bool_ty)
val member_q = Term.mk_var ("member_q", Type.ind --> bool_ty)

fun member_in item set =
  Term.list_mk_comb
    (Term.inst [Type.alpha |-> Type.ind] boolSyntax.IN_tm, [item, set])

(* A set need not be a variable.  [member_fp] stands for the shape the
   translation writes for a set comprehension over a pair, [UNCURRY P],
   whose head is a constant and whose spelling therefore anchors on
   neither side: it is the position where the two directions of the
   crossing have to agree without a variable to agree on. *)
val member_f =
  Term.mk_var
    ("member_f", (Type.ind --> bool_ty) --> (Type.ind --> bool_ty))
val member_fp = mk_comb (member_f, member_p)

fun member_step iff goal expected =
  let
    val intro = GEN member_x (fst (EQ_IMP_RULE (SPEC member_x (ASSUME iff))))
    val cs =
      add_sintros [("member-crossing", intro)] clasetLib.empty_cs
  in
    case first_step safe_step cs goal of
        NONE => false
      | SOME (record, node) =>
          same_goals (rendered_goals node) [expected] andalso
          valid_step goal (record, node)
  end

val _ =
  test
    ("a rule stated with IN reaches an applied goal atom",
     fn () =>
       let
         val iff =
           boolSyntax.mk_forall
             (member_x,
              boolSyntax.mk_eq
                (mk_comb (member_q, member_x),
                 member_in member_x member_p))
         val goal = ([iff], mk_comb (member_p, member_a))
       in
         member_step iff goal ([iff], mk_comb (member_q, member_a))
       end)

val _ =
  test
    ("an applied rule reaches a goal atom stated with IN",
     fn () =>
       let
         val iff =
           boolSyntax.mk_forall
             (member_x,
              boolSyntax.mk_eq
                (member_in member_x member_q,
                 mk_comb (member_p, member_x)))
         val goal = ([iff], member_in member_a member_p)
       in
         member_step iff goal ([iff], member_in member_a member_q)
       end)

val _ =
  test
    ("an applied rule over a compound set reaches a goal atom stated with IN",
     fn () =>
       let
         val iff =
           boolSyntax.mk_forall
             (member_x,
              boolSyntax.mk_eq
                (mk_comb (member_q, member_x),
                 mk_comb (member_fp, member_x)))
         val goal = ([iff], member_in member_a member_fp)
       in
         member_step iff goal ([iff], mk_comb (member_q, member_a))
       end)

val _ =
  test
    ("a rule stated with IN over a compound set reaches an applied goal atom",
     fn () =>
       let
         val iff =
           boolSyntax.mk_forall
             (member_x,
              boolSyntax.mk_eq
                (mk_comb (member_q, member_x),
                 member_in member_x member_fp))
         val goal = ([iff], mk_comb (member_fp, member_a))
       in
         member_step iff goal ([iff], mk_comb (member_q, member_a))
       end)

(* A step states its children in the spelling the tactic that produced them
   returned, and the engine renders every goal reduced, so substituting an
   abstraction for a function variable leaves a child whose proof comes back
   beta-reduced while the step's own validation was built on the unreduced
   spelling.  The goal is not a corpus entry.

   Only the safe saturation is asserted: a complete search replays its
   record against the caller's own goal, so it reconstructs the unreduced
   spelling for itself and the boundary does not decide it. *)
local
  val redex_g = mk_var ("g", alpha --> bool)
  val redex_b = mk_var ("b", alpha)
  val redex_x = mk_var ("x", alpha)
  val redex_goal =
    ([] : term list,
     boolSyntax.list_mk_forall ([redex_g, redex_b],
       boolSyntax.mk_imp
         (boolSyntax.mk_eq (redex_g, mk_abs (redex_x, boolSyntax.T)),
          mk_comb (redex_g, redex_b))))
  fun closes tactic =
    case Tactical.VALID tactic redex_goal (Context.snapshot()) of
        ([], validation) => (ignore (validation []); true)
      | _ => false
in
val _ =
  test
    ("a substituted abstraction leaves a safe step its own spelling",
     fn () => closes (classicalLib.SAFE_TAC [boolTheory.TRUTH]))
end

(* The engine reduces the caller's goal on the way in, so a result assembled
   from its own validations proves the reduced goal and not the one the
   caller posed.  SAFE_TAC and SAFE_STEP_TAC, which hand back engine goals
   directly, are asserted; the complete-search drivers replay their record
   against the caller's goal and reconstruct the spelling for themselves.
   The goal is not a corpus entry. *)
local
  val posed_b = mk_var ("b", alpha)
  val posed_x = mk_var ("x", alpha)
  val posed_goal =
    ([] : term list,
     boolSyntax.mk_forall
       (posed_b, mk_comb (mk_abs (posed_x, boolSyntax.T), posed_b)))
  fun closes tactic =
    case Tactical.VALID tactic posed_goal (Context.snapshot()) of
        ([], validation) => (ignore (validation []); true)
      | _ => false
in
val _ =
  test
    ("safe saturation proves the goal the caller posed",
     fn () => closes (classicalLib.SAFE_TAC [boolTheory.TRUTH]))

val _ =
  test
    ("a safe step proves the goal the caller posed",
     fn () =>
       closes
         (Tactical.REPEAT (classicalLib.SAFE_STEP_TAC [boolTheory.TRUTH])))
end

val _ = Theory.new_theory "classicalFactSelftest"

val _ =
  test
    ("substitution and unification distinguish redeclared type operators",
     fn () =>
       let
         val name = "classical_redeclared"
         fun declared f =
           Portable.bracket (fn () => Theory.new_type (name, 1))
             (fn () => Theory.delete_type name) f
         fun applied ty = Type.mk_thy_type
           {Thy = Theory.current_theory (), Tyop = name, Args = [ty]}
         val (a, store) = clasetMeta.new_tymeta clasetMeta.empty
         val (old, expected) = declared (fn () => (applied a, applied bool_ty))
         val (b, store') = clasetMeta.new_tymeta store
         val alias = the_store (clasetMeta.bind_ty (b, old) store')
         val bound = the_store (clasetMeta.bind_ty (a, bool_ty) alias)
         val unify = clasetUnify.unify_types store
           {mode = clasetUnify.Unify, rule_metas = no_rule_metas,
            imitate = clasetUnify.NoImitation}
       in
         clasetMeta.norm_type bound b = expected andalso
         declared (fn () =>
           clasetMeta.norm_type bound old = expected andalso
           Option.isSome (unify (old, expected)) andalso
           not (Option.isSome (unify (old, applied bool_ty))))
       end)

val _ = Datatype.Datatype
  `classical_clash_narrow =
   ClassicalClashN0 | ClassicalClashN1 | ClassicalClashN2 |
   ClassicalClashN3 | ClassicalClashN4 | ClassicalClashN5 |
   ClassicalClashN6 | ClassicalClashN7 | ClassicalClashN8 |
   ClassicalClashN9 | ClassicalClashN10 | ClassicalClashN11 |
   ClassicalClashN12 | ClassicalClashN13 | ClassicalClashN14`

val _ = Datatype.Datatype
  `classical_clash_wide =
   ClassicalClashW0 | ClassicalClashW1 | ClassicalClashW2 |
   ClassicalClashW3 | ClassicalClashW4 | ClassicalClashW5 |
   ClassicalClashW6 | ClassicalClashW7 | ClassicalClashW8 |
   ClassicalClashW9 | ClassicalClashW10 | ClassicalClashW11 |
   ClassicalClashW12 | ClassicalClashW13 | ClassicalClashW14 |
   ClassicalClashW15 num`

val _ = Datatype.Datatype
  `classical_clash_enum =
   ClassicalClashE0 | ClassicalClashE1 | ClassicalClashE2 |
   ClassicalClashE3 | ClassicalClashE4 | ClassicalClashE5 |
   ClassicalClashE6 | ClassicalClashE7 | ClassicalClashE8 |
   ClassicalClashE9 | ClassicalClashE10 | ClassicalClashE11 |
   ClassicalClashE12 | ClassicalClashE13 | ClassicalClashE14 |
   ClassicalClashE15`

val _ =
  test
    ("SAFE refutes narrow and wide constructor clashes without hints",
     fn () => List.all (fn equality =>
       let
         val (residues, validation) = test_valid
           (classicalLib.SAFE_TAC []) ([equality], ``p:bool``)
       in
         null residues andalso Term.aconv (concl (validation [])) ``p:bool``
       end)
       [``ClassicalClashN0 = ClassicalClashN14``,
        ``ClassicalClashW0 = ClassicalClashW15 n``,
        ``ClassicalClashW15 n = ClassicalClashW0``,
        ``ClassicalClashE0 = ClassicalClashE15``])

val _ =
  test
    ("FAST finds constructor witnesses through schematic clashes",
     fn () => List.all (fn target =>
       let
         val (residues, validation) =
           test_valid (classicalLib.FAST_TAC []) ([], target)
       in
         null residues andalso Term.aconv (concl (validation [])) target
       end)
       [``?x:classical_clash_wide. ClassicalClashW0 = x ==> p``,
        ``?x y:classical_clash_wide. x = y ==> p``])

val _ =
  test
    ("BEST finds constructor witnesses through schematic clashes",
     fn () => List.all (fn target =>
       let
         val (residues, validation) =
           test_valid (classicalLib.BEST_TAC []) ([], target)
       in
         null residues andalso Term.aconv (concl (validation [])) target
       end)
       [``?x:classical_clash_wide. ClassicalClashW0 = x ==> p``,
        ``?x y:classical_clash_wide. x = y ==> p``])

val _ =
  test
    ("FAST refutes narrow and wide constructor clashes without hints",
     fn () => List.all (fn equality =>
       let
         val (residues, validation) = test_valid
           (classicalLib.FAST_TAC []) ([equality], ``p:bool``)
       in
         null residues andalso Term.aconv (concl (validation [])) ``p:bool``
       end)
       [``ClassicalClashN0 = ClassicalClashN14``,
        ``ClassicalClashW0 = ClassicalClashW15 n``,
        ``ClassicalClashW15 n = ClassicalClashW0``,
        ``ClassicalClashE0 = ClassicalClashE15``])

val _ =
  test
    ("BEST refutes narrow and wide constructor clashes without hints",
     fn () => List.all (fn equality =>
       let
         val (residues, validation) = test_valid
           (classicalLib.BEST_TAC []) ([equality], ``p:bool``)
       in
         null residues andalso Term.aconv (concl (validation [])) ``p:bool``
       end)
       [``ClassicalClashN0 = ClassicalClashN14``,
        ``ClassicalClashW0 = ClassicalClashW15 n``,
        ``ClassicalClashW15 n = ClassicalClashW0``,
        ``ClassicalClashE0 = ClassicalClashE15``])

val _ =
  test
    ("SAFE refuses a rigid equality between datatype-valued applications",
     fn () =>
       let
         val equality = ``(f:classical_clash_wide -> classical_clash_wide) x
                           = g y``
         val goal = ([equality], ``p:bool``)
       in
         tactic_error_message (classicalLib.SAFE_TAC []) goal =
           SOME "no change"
       end)

(* A safe rule's weight orders it among the safe rules in place of its
   subgoal count.  EVERY_MEM's introduction leaves one subgoal, so it comes
   before the cons view's two and leaves [MEM e (h :: t)]; weighted 3, it
   comes after them.  CLARIFY's one-subgoal step still reads the count,
   which is still one. *)
val every_mem_intro =
  Tactical.prove
    (``!P (l : 'a list). (!e. MEM e l ==> P e) ==> EVERY P l``,
     Rewrite.REWRITE_TAC [listTheory.EVERY_MEM])
val every_cons_intro =
  Tactical.prove
    (``!P (h : 'a) t. P h ==> EVERY P t ==> EVERY P (h :: t)``,
     Tactical.THEN
       (Tactical.REPEAT Tactic.STRIP_TAC,
        Rewrite.ASM_REWRITE_TAC [listTheory.EVERY_DEF]))

fun every_views weight =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = true, prio = weight}
    [("every_mem_intro", every_mem_intro)]
    (add_sintros [("every_cons_intro", every_cons_intro)]
       (clasetLib.the_claset ()))

val _ =
  test
    ("a safe rule's weight orders it after the lighter safe rules",
     fn () =>
       let
         val p = mk_var ("every_view_p", alpha --> bool_ty)
         val h = mk_var ("every_view_h", alpha)
         val t = mk_var ("every_view_t", listSyntax.mk_list_type alpha)
         val goal = ([], listSyntax.mk_every (p, listSyntax.mk_cons (h, t)))
         fun residues tactic weight =
           #1 (test_valid (NTactical.DETERM (tactic (every_views weight)))
                 goal)
         fun member_of list ([assumption], conclusion) =
               is_comb conclusion andalso aconv (rator conclusion) p andalso
               aconv assumption (listSyntax.mk_mem (rand conclusion, list))
           | member_of _ _ = false
         val cons = listSyntax.mk_cons (h, t)
       in
         (case residues classicalLib.CS_SAFE_TAC NONE of
              [only] => member_of cons only
            | _ => false) andalso
         (case residues classicalLib.CS_SAFE_TAC (SOME 3) of
              [head, rest] =>
                same_goal (head, ([], mk_comb (p, h))) andalso
                member_of t rest
            | _ => false) andalso
         (case residues classicalLib.CS_CLARIFY_TAC (SOME 3) of
              [only] => member_of cons only
            | _ => false)
       end)

(* A plain citation must be available to safe inference even when its
   implication shape also admits an unsafe search-rule reading. *)
val safe_fact_q_def =
  new_definition
    ("safe_fact_q_def", ``safe_fact_q (x:'a) <=> T``)
val safe_implication_fact =
  Tactical.prove
    (``!x:'a. safe_fact_p x ==> safe_fact_q x``,
     Rewrite.REWRITE_TAC [safe_fact_q_def])
val safe_fact_goal =
  ([``safe_fact_p (a:'a):bool``], ``safe_fact_q (a:'a)``)

fun safe_fact_residual tactic =
  SOME (#1 (test_valid tactic safe_fact_goal))
    handle HOL_ERR _ => NONE

val _ =
  test
    ("the conditional fact fixture has a visible insertion control",
     fn () =>
       let
         val inserted =
           safe_fact_residual
             (Tactical.THEN
               (Tactic.ASSUME_TAC safe_implication_fact,
                Tactical.TRY (classicalLib.SAFE_TAC [])))
       in
         case inserted of
             SOME [(assumptions, _)] =>
               List.exists
                 (fn assumption =>
                   aconv assumption (concl safe_implication_fact))
                 assumptions
           | _ => false
       end)

val _ =
  test
    ("SAFE_TAC retains a supplied conditional fact",
     fn () =>
       let
         val explicit =
           safe_fact_residual
             (Tactical.THEN
               (Tactic.ASSUME_TAC safe_implication_fact,
                Tactical.TRY (classicalLib.SAFE_TAC [])))
         val supplied =
           safe_fact_residual
             (classicalLib.SAFE_TAC [safe_implication_fact])
       in
         case (explicit, supplied) of
             (SOME left, SOME right) =>
               not (null left) andalso same_goals left right
           | _ => false
       end)

val _ =
  test
    ("CLARIFY_TAC retains a supplied conditional fact",
     fn () =>
       let
         val explicit =
           safe_fact_residual
             (Tactical.THEN
               (Tactic.ASSUME_TAC safe_implication_fact,
                Tactical.TRY (classicalLib.CLARIFY_TAC [])))
         val supplied =
           safe_fact_residual
             (classicalLib.CLARIFY_TAC [safe_implication_fact])
       in
         case (explicit, supplied) of
             (SOME left, SOME right) =>
               not (null left) andalso same_goals left right
           | _ => false
       end)

val _ =
  test
    ("safe methods do not invent a conditional fact's premise",
     fn () =>
       let
         val target = ``safe_fact_q (a:'a)``
         val goal = ([], target)
         fun residual tactic =
           SOME (#1 (test_valid tactic goal))
             handle HOL_ERR _ => NONE
         fun open_target outcome =
           case outcome of
               SOME [(assumptions, remaining)] =>
                 aconv remaining target andalso
                 List.exists
                   (fn assumption =>
                     aconv assumption (concl safe_implication_fact))
                   assumptions
             | _ => false
       in
         open_target
           (residual
             (classicalLib.SAFE_TAC [safe_implication_fact])) andalso
         open_target
           (residual
             (classicalLib.CLARIFY_TAC [safe_implication_fact]))
       end)

val _ =
  test
    ("search can use a conditional citation beneath an antecedent",
     fn () =>
       let
         val result = ``safe_fact_result:bool``
         val goal =
           ([boolSyntax.mk_imp
               (concl safe_implication_fact, result)],
            result)
         fun closes tactic =
           null (#1 (test_valid tactic goal))
             handle HOL_ERR _ => false
       in
         not (closes (classicalLib.FAST_TAC [])) andalso
         closes (classicalLib.FAST_TAC [safe_implication_fact])
       end)

val _ =
  test
    ("budgeted first-best preserves a proof pending kernel replay",
     fn () =>
       let
         val p = mk_var ("budgeted_classical_p", bool_ty)
         val target = boolSyntax.mk_imp (p, p)
         val budget =
           searchBudget.create
             {candidates = NONE, applications = NONE,
              normalization = SOME 0}
         val session =
           classicalLib.CS_FIRST_BEST_SESSION budget
             clasetLib.empty_cs ([], target) (Context.snapshot())
         val first = classicalLib.RESUME_FIRST_BEST_SESSION session
         val used_before = searchBudget.usage budget
         val _ = searchBudget.extend budget searchBudget.Normalization 1
         val second = classicalLib.RESUME_FIRST_BEST_SESSION session
         val used_after = searchBudget.usage budget
       in
         (case first of
              classicalLib.BudgetYielded
                {kind = searchBudget.Normalization, usage, ...} =>
                  #normalization usage = 0
            | _ => false) andalso
         (case second of
              classicalLib.BudgetProved
                {result = (remaining, validate), ...} =>
                  null remaining andalso
                  Term.aconv (Thm.concl (validate [])) target
            | _ => false) andalso
         #candidates used_before = #candidates used_after andalso
         #applications used_before = #applications used_after andalso
         #normalization used_after = 1
       end)

val _ =
  test
    ("budgeted first-best separates exhaustion from a work yield",
     fn () =>
       let
         val p = mk_var ("budgeted_classical_open_p", bool_ty)
         val ctxt = Context.snapshot ()
         val empty_budget =
           searchBudget.create
             {candidates = NONE, applications = SOME 0,
              normalization = NONE}
         val yielded =
           classicalLib.RESUME_FIRST_BEST_SESSION
             (classicalLib.CS_FIRST_BEST_SESSION empty_budget
               clasetLib.empty_cs ([], boolSyntax.mk_imp (p, p))
               ctxt)
         val exhausted =
           classicalLib.RESUME_FIRST_BEST_SESSION
             (classicalLib.CS_FIRST_BEST_SESSION
               (searchBudget.unbounded ()) clasetLib.empty_cs
               ([], p) ctxt)
       in
         (case yielded of
              classicalLib.BudgetYielded
                {kind = searchBudget.Application, usage, ...} =>
                  #applications usage = 0
            | _ => false) andalso
         (case exhausted of
              classicalLib.BudgetExhausted => true
            | _ => false)
       end)

val _ =
  test
    ("budgeted depth charges its stage before safe saturation",
     fn () =>
       let
         val p = mk_var ("budgeted_depth_p", bool_ty)
         val goal = ([], boolSyntax.mk_imp (p, p))
         val ctxt = Context.snapshot ()
         val zero =
           searchBudget.create
             {candidates = NONE, applications = SOME 0,
              normalization = NONE}
         val no_candidates =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         val candidate_cutoff =
           (ignore
              (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED no_candidates
                 {dup = false} 1 clasetLib.empty_cs goal ctxt);
            false)
           handle searchBudget.LimitReached
                    (searchBudget.Candidate, used) =>
                    #candidates used = 0
                | _ => false
         val cutoff =
           (ignore
              (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED zero
                 {dup = false} 1 clasetLib.empty_cs goal ctxt);
            false)
           handle searchBudget.LimitReached
                    (searchBudget.Application, used) =>
                    #applications used = 0
                | _ => false
         val funded = searchBudget.unbounded ()
         val (remaining, _) =
           test_valid
             (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED funded
                {dup = false} 1 clasetLib.empty_cs)
             goal
       in
         cutoff andalso candidate_cutoff andalso null remaining andalso
         #applications (searchBudget.usage funded) > 0
       end)

val _ =
  test
    ("depth session keeps a candidate pending kernel replay",
     fn () =>
       let
         val p = mk_var ("depth_replay_p", bool_ty)
         val goal = ([], boolSyntax.mk_imp (p, p))
         val budget =
           searchBudget.create
             {candidates = NONE, applications = NONE,
              normalization = SOME 0}
         val session =
           classicalLib.CS_DEPTH_SESSION budget
             {dup = false} 1 clasetLib.empty_cs goal
             (Context.snapshot ())
         val first = classicalLib.RESUME_DEPTH_SESSION session
         val _ = searchBudget.extend budget searchBudget.Normalization 1
         val second = classicalLib.RESUME_DEPTH_SESSION session
       in
         (case first of
              classicalLib.DepthYielded
                {kind = searchBudget.Normalization, usage, ...} =>
                  #normalization usage = 0
            | _ => false) andalso
         (case second of
              classicalLib.DepthProved
                {result = (remaining, validate), ...} =>
                  null remaining andalso
                  Term.aconv (Thm.concl (validate [])) (#2 goal)
            | _ => false)
       end)

fun small_depth_resumes dup depth (cs, goal) =
  let
    val budget = searchBudget.create
      {candidates = SOME 0, applications = SOME 0, normalization = SOME 0}
    val session = classicalLib.CS_DEPTH_SESSION budget
      {dup = dup} depth cs goal (Context.snapshot ())
    fun finish 0 _ = false
      | finish remaining yields =
          case classicalLib.RESUME_DEPTH_SESSION session of
              classicalLib.DepthYielded {kind, ...} =>
                (searchBudget.extend budget kind 1;
                 finish (remaining - 1) (yields + 1))
            | classicalLib.DepthProved
                {result = (residual, validate), ...} =>
                yields > 1 andalso null residual andalso
                Term.aconv (Thm.concl (validate [])) (#2 goal)
            | classicalLib.DepthExhausted => false
  in finish 2000 0 end

val _ =
  test
    ("small depth resumes retain a proof under one budget",
     fn () => small_depth_resumes true 3 (depth_duplication_fixture ()))

val _ =
  test
    ("a resumed depth search finishes both conjuncts of a shared witness",
     fn () => small_depth_resumes false 2
       (clasetLib.the_claset (),
        ([], ``?x:num. (P x ==> P x) /\ (Q x ==> Q x)``)))

(* Lazy constructor pairs under a budget.  Each test has an enumeration
   of its own, so its pairs start underived; [clash_goal] reaches the
   lookup of an assumption ?x = ?y through two universal eliminations. *)
val clash_size = 10
val clash_pairs = clash_size * (clash_size - 1)

fun clash_enum tyop prefix =
  let
    val constructors =
      List.tabulate (clash_size, fn i => prefix ^ Int.toString i)
    val _ = Datatype.Datatype
      [QUOTE (tyop ^ " = " ^ String.concatWith " | " constructors)]
  in
    mk_thy_type {Thy = current_theory (), Tyop = tyop, Args = []}
  end

val pair_first_ty = clash_enum "classical_pair_first" "ClassicalPairFirst"
val pair_depth_ty = clash_enum "classical_pair_depth" "ClassicalPairDepth"
val pair_zero_ty = clash_enum "classical_pair_zero" "ClassicalPairZero"
val pair_resume_ty = clash_enum "classical_pair_resume" "ClassicalPairResume"
val pair_cut_ty = clash_enum "classical_pair_cut" "ClassicalPairCut"
val pair_turns_ty = clash_enum "classical_pair_turns" "ClassicalPairTurns"
val pair_rigid_ty = clash_enum "classical_pair_rigid" "ClassicalPairRigid"
val pair_meta_ty = clash_enum "classical_pair_meta" "ClassicalPairMeta"

fun clash_goal ty =
  let
    val x = mk_var ("x", ty)
    val y = mk_var ("y", ty)
  in
    ([] : term list,
     boolSyntax.mk_imp
       (boolSyntax.list_mk_forall ([x, y], boolSyntax.mk_eq (x, y)),
        mk_var ("clash_p", bool)))
  end

(* A lookup polls once per branch of each pair it derives, beyond the
   polls it makes for every pair.  Counting derives the remaining pairs. *)
fun underived_pairs ty =
  let
    val equality = boolSyntax.mk_eq (mk_var ("x", ty), mk_var ("y", ty))
    fun polls () =
      let
        val count = ref 0
        fun poll () = count := !count + 1
      in
        ignore
          (clasetLib.unify_elim_candidates_with
             {checkpoint = poll, derive = listUtil.no_checkpoint}
             (clasetLib.safe0_part (clasetLib.the_claset ()))
             (clasetNet.termView poll is_genvar true) (equality, [])
             (SOME
                {q = equality, qvars = Term.FVL [equality] Term.empty_tmset,
                 flexible_type = K true}));
        !count
      end
    val cold = polls ()
  in
    (cold - polls ()) div clash_size
  end

fun candidate_budget limit =
  searchBudget.create
    {candidates = limit, applications = NONE, normalization = NONE}

fun charge_candidate budget () =
  searchBudget.charge budget searchBudget.Candidate

fun first_best_session budget goal =
  classicalLib.CS_FIRST_BEST_SESSION budget (clasetLib.the_claset ())
    goal (Context.snapshot ())

fun proves (goal : term list * term) (remaining, validate) =
  null remaining andalso Term.aconv (Thm.concl (validate [])) (#2 goal)

(* Usage of a proof, or NONE without one. *)
fun first_best_usage goal =
  let
    val budget = candidate_budget NONE
  in
    case classicalLib.RESUME_FIRST_BEST_SESSION
           (first_best_session budget goal) of
        classicalLib.BudgetProved {result, ...} =>
          if proves goal result then SOME (searchBudget.usage budget)
          else NONE
      | _ => NONE
  end

fun depth_usage goal =
  let
    val budget = candidate_budget NONE
    val (remaining, validate) =
      test_valid
        (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED budget {dup = false} 2
           (clasetLib.the_claset ()))
        goal
  in
    if proves goal (remaining, validate) then
      SOME (searchBudget.usage budget)
    else NONE
  end

val first_best_pair_usage =
  let
    val goal = clash_goal pair_first_ty
  in
    (first_best_usage goal, first_best_usage goal)
  end

val depth_pair_usage =
  let
    val goal = clash_goal pair_depth_ty
  in
    (depth_usage goal, depth_usage goal)
  end

val _ =
  test
    ("first-best charges a candidate per constructor pair it derives",
     fn () =>
       case first_best_pair_usage of
           (SOME cold, SOME warm) =>
             #candidates cold - #candidates warm = clash_pairs
         | _ => false)

val _ =
  test
    ("budgeted depth charges a candidate per constructor pair it derives",
     fn () =>
       case depth_pair_usage of
           (SOME cold, SOME warm) =>
             #candidates cold - #candidates warm = clash_pairs
         | _ => false)

val _ = new_constant ("growing", ``:num -> bool``)
val grown_def = new_definition ("grown_def", ``grown <=> growing 0``)

(* Wrapping the argument in the identity preserves the proposition but
   grows the goal for ever. Only the budget ends the search. *)
val growing_cs =
  let
    fun rule goal =
      Tactical.prove
        (goal, Rewrite.REWRITE_TAC [combinTheory.I_THM, grown_def])
  in
    add_sintros [("growing", rule ``!n. growing (I n) ==> growing n``)]
      (add_intros [("grown", rule ``growing 0 ==> grown``)]
         clasetLib.empty_cs)
  end

(* Each step makes the goal larger, which is charged as normalization, so
   that ends the search as well as the number of steps does. *)
fun yields_in_time resume =
  let
    fun within (limits, expected) =
      autoTestTimeout.apply
        (Time.fromSeconds (if Systeml.ML_SYSNAME = "mosml" then 120 else 10))
        (fn () =>
          resume (searchBudget.create limits) ([], ``grown``)
            (Context.snapshot ()) = SOME expected) ()
      handle autoTestTimeout.TIMEOUT _ => false
  in
    List.all within
      [({candidates = SOME 100, applications = NONE, normalization = NONE},
        searchBudget.Candidate),
       ({candidates = NONE, applications = SOME 100, normalization = NONE},
        searchBudget.Application),
       ({candidates = NONE, applications = NONE, normalization = SOME 100},
        searchBudget.Normalization)]
  end

val _ =
  test
    ("budgeted first-best yields among safe steps that do not end",
     fn () =>
       yields_in_time
         (fn budget => fn goal => fn ctxt =>
           case classicalLib.RESUME_FIRST_BEST_SESSION
                  (classicalLib.CS_FIRST_BEST_SESSION budget growing_cs
                     goal ctxt) of
               classicalLib.BudgetYielded {kind, ...} => SOME kind
             | _ => NONE))

val _ =
  test
    ("budgeted depth yields among safe steps that do not end",
     fn () =>
       yields_in_time
         (fn budget => fn goal => fn ctxt =>
           case classicalLib.RESUME_DEPTH_SESSION
                  (classicalLib.CS_DEPTH_SESSION budget {dup = false} 2
                     growing_cs goal ctxt) of
               classicalLib.DepthYielded {kind, ...} => SOME kind
             | _ => NONE))

val _ =
  test
    ("a pair lookup against no candidates derives no pair",
     fn () =>
       let
         val ty = pair_zero_ty
         val ctxt = Context.snapshot ()
         val cs = clasetLib.the_claset ()
         fun first_child node =
           case seq.cases (clasetStep.step_in ctxt cs (node, 1)) of
               SOME ((_, child), _) => child
             | NONE => raise Fail "expected a classical step"
         val node =
           first_child (first_child (first_child
             (clasetGoal.from_goal (clash_goal ty))))
         val zero = candidate_budget (SOME 0)
         val cut =
           (ignore
              (seq.cases
                 (clasetStep.step_in_with
                    {derive = charge_candidate zero, taken = ignore} ctxt cs
                    (node, 1)));
            false)
           handle searchBudget.LimitReached
                    (searchBudget.Candidate, used) =>
                    #candidates used = 0
       in
         List.exists boolSyntax.is_eq (#1 (clasetGoal.render node 1))
         andalso cut andalso underived_pairs ty = clash_pairs
       end)

val _ =
  test
    ("first-best resumes a cut pair lookup one candidate at a time",
     fn () =>
       case first_best_pair_usage of
           (SOME cold, SOME _) =>
             let
               (* Every candidate is a cut, so some land inside the
                  lookup. *)
               val goal = clash_goal pair_resume_ty
               val budget = candidate_budget (SOME 0)
               val session = first_best_session budget goal
               fun finish yields =
                 if yields > #candidates cold then false
                 else
                   case classicalLib.RESUME_FIRST_BEST_SESSION session of
                       classicalLib.BudgetYielded
                         {kind = searchBudget.Candidate, ...} =>
                         (searchBudget.extend budget searchBudget.Candidate 1;
                          finish (yields + 1))
                     | classicalLib.BudgetProved {result, ...} =>
                         yields > 1 andalso proves goal result andalso
                         searchBudget.usage budget = cold
                     | _ => false
             in
               finish 0
             end
         | _ => false)

val _ =
  test
    ("budgeted depth cuts a pair lookup and keeps the pairs it derived",
     fn () =>
       case depth_pair_usage of
           (SOME _, SOME warm) =>
             let
               val ty = pair_cut_ty
               val budget =
                 candidate_budget
                   (SOME (#candidates warm + clash_pairs div 2))
               val cut =
                 (ignore
                    (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED budget
                       {dup = false} 2 (clasetLib.the_claset ())
                       (clash_goal ty) (Context.snapshot ()));
                  false)
                 handle searchBudget.LimitReached
                          (searchBudget.Candidate, _) => true
               val underived = underived_pairs ty
             in
               cut andalso 0 < underived andalso underived < clash_pairs
             end
         | _ => false)

val _ =
  test
    ("a depth session resumes a cut pair lookup one candidate at a time",
     fn () =>
       case depth_pair_usage of
           (SOME cold, SOME warm) =>
             let
               (* Every candidate from [warm] on is a cut; the test
                  above shows one inside the lookup. *)
               val goal = clash_goal pair_turns_ty
               val budget = candidate_budget (SOME (#candidates warm))
               val session =
                 classicalLib.CS_DEPTH_SESSION budget {dup = false} 2
                   (clasetLib.the_claset ()) goal (Context.snapshot ())
               fun finish yields =
                 if yields > clash_pairs then false
                 else
                   case classicalLib.RESUME_DEPTH_SESSION session of
                       classicalLib.DepthYielded
                         {kind = searchBudget.Candidate, ...} =>
                         (searchBudget.extend budget searchBudget.Candidate 1;
                          finish (yields + 1))
                     | classicalLib.DepthProved {result, ...} =>
                         let
                           val used = searchBudget.usage budget
                         in
                           (* The session also charges its replay. *)
                           yields > 1 andalso proves goal result andalso
                           #candidates used = #candidates cold andalso
                           #applications used = #applications cold
                         end
                     | _ => false
             in
               finish 0
             end
         | _ => false)

val _ =
  test
    ("a rigid type variable enumerates no constructor pairs",
     fn () =>
       let
         val ty = pair_rigid_ty
         val _ =
           ignore
             (classicalLib.CS_DEPTH_SOLVE_TAC_BUDGETED (candidate_budget NONE)
                {dup = false} 2 (clasetLib.the_claset ())
                (clash_goal (mk_vartype "'a")) (Context.snapshot ()))
           handle HOL_ERR _ => ()
       in
         underived_pairs ty = clash_pairs
       end)

val _ =
  test
    ("a type metavariable still enumerates constructor pairs",
     fn () =>
       let
         val ty = pair_meta_ty
         val {Thy, Tyop, ...} = dest_thy_type ty
         fun handle_of (thy, tyop) =
           "__claset_tyinfo_" ^ thy ^ "_" ^ tyop ^ "_distinct"
         val own = handle_of (Thy, Tyop)
         val all = clasetLib.the_claset ()
         val only_own =
           List.foldl
             (fn (name, cs) =>
                if name = own then cs else clasetLib.remove_rule name cs)
             (List.foldl
                (fn ((_, (name, _)), cs) => clasetLib.remove_rule name cs)
                all (clasetLib.rules_of all))
             (map (handle_of o TypeBasePure.ty_name_of) (TypeBase.elts ()))
         val (tymeta, _) = clasetMeta.new_tymeta clasetMeta.empty
         fun lookup alpha =
           let
             val x = mk_var ("x", alpha)
             val y = mk_var ("y", alpha)
             val equality = boolSyntax.mk_eq (x, y)
           in
             length
               (clasetLib.unify_elim_candidates_with
                  {checkpoint = listUtil.no_checkpoint,
                   derive = listUtil.no_checkpoint}
                  (clasetLib.safe0_part only_own)
                  (clasetNet.termView listUtil.no_checkpoint is_genvar true)
                  (equality, [])
                  (SOME
                     {q = equality,
                      qvars = HOLset.fromList Term.compare [x, y],
                      flexible_type = clasetMeta.is_tymeta}))
           end
       in
         lookup tymeta = clash_pairs andalso
         lookup (mk_vartype "'a") = 0
       end)

val safe_context_slot =
  Context.Data.new
    {name = "classical-safe-explicit-context", empty = 0,
     pp = Int.toString}

val _ =
  test
    ("safe wrappers receive the explicit tactic context",
     fn () =>
       let
         val ctxt =
           Context.Data.put safe_context_slot 1 (Context.snapshot ())
         val seen = ref ([] : int list)
         fun observe base goal current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            base goal current)
         val cs =
           clasetLib.add_safe_wrapper ("observe-context", observe)
             clasetLib.empty_cs
         val p = mk_var ("safe_context_p", bool_ty)
         val goal = ([], boolSyntax.mk_imp (p, p))
       in
         case seq.cases (classicalLib.CS_SAFE_STEP_TAC cs goal ctxt) of
             SOME (_, _) =>
               not (null (!seen)) andalso
               List.all (fn value => value = 1) (!seen)
           | NONE => false
       end)

val _ =
  test
    ("FAST_TAC gives an unsafe wrapper its explicit context",
     fn () =>
       let
         val ctxt =
           Context.Data.put safe_context_slot 2 (Context.snapshot ())
         val seen = ref ([] : int list)
         val p = mk_var ("unsafe_context_p", bool_ty)
         val theorem = DISJ1 boolTheory.TRUTH p
         val goal = ([], Thm.concl theorem)
         fun observe base target current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            NTactical.NORELSE
              (NTactical.LIFT (Tactic.ACCEPT_TAC theorem), base)
              target current)
         val cs =
           clasetLib.add_unsafe_wrapper ("observe-context", observe)
             clasetLib.empty_cs
         val safe_only =
           null
             (clasetStep.fold_safe_saturation NONE
                (Context.snapshot ()) clasetLib.empty_cs
                (clasetGoal.from_goal goal) op:: [])
       in
         safe_only andalso
         (case seq.cases (classicalLib.CS_FAST_TAC cs goal ctxt) of
              SOME (_, _) =>
                not (null (!seen)) andalso
                List.all (fn value => value = 2) (!seen)
            | NONE => false)
       end)

val _ =
  test
    ("bounded depth search gives wrappers its explicit context",
     fn () =>
       let
         val ctxt =
           Context.Data.put safe_context_slot 3 (Context.snapshot ())
         val seen = ref ([] : int list)
         val p = mk_var ("depth_context_p", bool_ty)
         val theorem = DISJ1 boolTheory.TRUTH p
         val goal = ([], Thm.concl theorem)
         fun observe base target current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            NTactical.NORELSE
              (NTactical.LIFT (Tactic.ACCEPT_TAC theorem), base)
              target current)
         val cs =
           clasetLib.add_unsafe_wrapper ("observe-depth-context", observe)
             clasetLib.empty_cs
       in
         case seq.cases
                (classicalLib.CS_DEPTH_SOLVE_TAC {dup = false} 2 cs
                   goal ctxt) of
             SOME (_, _) =>
               not (null (!seen)) andalso
               List.all (fn value => value = 3) (!seen)
           | NONE => false
       end)

val _ =
  test
    ("depth search stops when a fresh predicate repeats the same cases",
     fn () =>
       let
         (* A witness can make p t be ~b \/ b. Splitting its negation
            recreates the cases with a fresh b. Isolate that cycle from
            the unrelated constructor pairs of the datatypes above. *)
         val cs = clasetLib.empty_cs
           |> add_sintros [("conjI", boolTheory.AND_INTRO_THM),
                           ("notI", boolTheory.IMP_F),
                           ("disjCI", clasetSeedTheory.DISJ_CINTRO_THM)]
           |> clasetLib.add_selims [("disjE", boolTheory.OR_ELIM_THM)]
           |> add_intros [("exI", clasetSeedTheory.EXISTS_INTRO_THM)]
         val search = classicalLib.CS_DEPTH_SOLVE_TAC {dup = false} 2 cs
         val goal = ([], ``?z. (\(x:ind,p:ind->bool). !t. p t) z /\
                               ~SND z (FST z)``)
       in
         autoTestTimeout.apply (Time.fromSeconds 5)
           (fn () => seq.null (search goal (Context.snapshot ()))) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

val _ =
  test
    ("interleaved first-best sessions retain explicit contexts",
     fn () =>
       let
         val ambient = Context.snapshot ()
         val first_ctxt = Context.Data.put safe_context_slot 4 ambient
         val second_ctxt = Context.Data.put safe_context_slot 5 ambient
         val seen = ref ([] : int list)
         val p = mk_var ("session_context_p", bool_ty)
         val theorem = DISJ1 boolTheory.TRUTH p
         val goal = ([], Thm.concl theorem)
         fun observe base target current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            NTactical.NORELSE
              (NTactical.LIFT (Tactic.ACCEPT_TAC theorem), base)
              target current)
         val cs =
           clasetLib.add_unsafe_wrapper ("session-context", observe)
             clasetLib.empty_cs
         fun meter () =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         val first_budget = meter ()
         val second_budget = meter ()
         val first =
           classicalLib.CS_FIRST_BEST_SESSION first_budget cs goal
             first_ctxt
         val second =
           classicalLib.CS_FIRST_BEST_SESSION second_budget cs goal
             second_ctxt
         fun yielded session =
           case classicalLib.RESUME_FIRST_BEST_SESSION session of
               classicalLib.BudgetYielded
                 {kind = searchBudget.Candidate, ...} => true
             | _ => false
         fun proved session =
           case classicalLib.RESUME_FIRST_BEST_SESSION session of
               classicalLib.BudgetProved
                 {result = ([], validation), ...} =>
                   Term.aconv (Thm.concl (validation [])) (#2 goal)
             | _ => false
       in
         yielded first andalso yielded second andalso
         (searchBudget.extend first_budget searchBudget.Candidate 100;
          searchBudget.extend second_budget searchBudget.Candidate 100;
          proved second andalso
          not (null (!seen)) andalso
          List.all (fn value => value = 5) (!seen) andalso
          proved first andalso
          List.exists (fn value => value = 4) (!seen) andalso
          List.all (fn value => value = 4 orelse value = 5) (!seen))
       end)

val _ =
  test
    ("kernel replay passes its explicit context to recorded actions",
     fn () =>
       let
         val ctxt =
           Context.Data.put safe_context_slot 6 (Context.snapshot ())
         val seen = ref ([] : int list)
         fun action _ goal current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            Tactic.ACCEPT_TAC boolTheory.TRUTH goal current)
         val record =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => boolTheory.TRUTH),
              action = action, children = []}
         val script =
           clasetReplay.append (clasetReplay.empty 1) record
         val grounded = clasetReplay.ground clasetMeta.empty script
       in
         case Tactical.VALID
                (clasetReplay.REPLAY_TAC grounded)
                ([], boolSyntax.T) ctxt of
             ([], validation) =>
               Term.aconv (Thm.concl (validation [])) boolSyntax.T
                 andalso !seen = [6]
           | _ => false
       end)

val _ =
  test
    ("recursive replay keeps the same context for child actions",
     fn () =>
       let
         val ctxt =
           Context.Data.put safe_context_slot 7 (Context.snapshot ())
         val seen = ref ([] : int list)
         fun close _ goal current =
           (seen := Context.Data.get safe_context_slot current :: !seen;
            Tactic.ACCEPT_TAC boolTheory.TRUTH goal current)
         val leaf =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => boolTheory.TRUTH),
              action = close, children = []}
         val parent =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => boolTheory.TRUTH),
              action = fn _ => Tactic.CONJ_TAC,
              children = [SOME leaf, SOME leaf]}
         val script =
           clasetReplay.append (clasetReplay.empty 1) parent
         val grounded = clasetReplay.ground clasetMeta.empty script
         val target = boolSyntax.mk_conj (boolSyntax.T, boolSyntax.T)
       in
         case Tactical.VALID
                (clasetReplay.REPLAY_TAC grounded) ([], target) ctxt of
             ([], validation) =>
               Term.aconv (Thm.concl (validation [])) target andalso
               !seen = [7, 7]
           | _ => false
       end)

val _ =
  test
    ("editing a replay frontier preserves siblings and earlier scripts",
     fn () =>
       let
         open clasetReplay
         val ctxt = Context.snapshot ()
         val p = Term.mk_var ("replay_p", Type.bool)
         val q = Term.mk_var ("replay_q", Type.bool)
         val r = Term.mk_var ("replay_r", Type.bool)
         val target = boolSyntax.mk_conj (p, boolSyntax.mk_conj (q, r))
         val goal = ([p, q, r], target)
         fun record kind target action children =
           make_record
             {kind = kind, target = target,
              created = {terms = [], types = []},
              validation = (fn _ => raise Fail "use the replay action"),
              action = fn _ => action, children = children}
         fun split position children =
           record Wrapper position Tactic.CONJ_TAC children
         fun close position tm =
           record (Assumption position) position
             (Tactic.ACCEPT_TAC (Thm.ASSUME tm)) []
         val first =
           append (empty 1)
             (split 1 [NONE, SOME (split 1 [NONE, NONE])])
         val last = append first (close 3 r)
         val left = append last (close 1 p)
         val middle = append last (close 2 q)
         fun matches script residuals =
           case replay_in ctxt (ground clasetMeta.empty script) goal of
               Replayed (goals, validate) =>
                 ListPair.allEq
                   (fn ((_, tm), expected) => Term.aconv tm expected)
                   (goals, residuals) andalso
                 Term.aconv (Thm.concl (validate (map Thm.ASSUME residuals)))
                   target
             | ReplayFailed _ => false
         fun rejects script position =
           ((ignore (append script (close position p)); false)
            handle Feedback.HOL_ERR _ => true)
         val two_roots = append (empty 2) (close 2 p)
       in
         matches first [p, q, r] andalso matches last [p, q] andalso
         matches left [q] andalso matches middle [p] andalso
         length left = 3 andalso
         to_string two_roots = "open\n2: assumption 2" andalso
         rejects first 0 andalso rejects first 4 andalso
         rejects (append left (close 1 q)) 1
       end)

val _ =
  test
    ("an interrupt in a recorded action escapes replay",
     fn () =>
       let
         val record =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => boolTheory.TRUTH),
              action = fn _ => fn _ => fn _ =>
                raise Portable.Interrupt,
              children = []}
         val script =
           clasetReplay.append (clasetReplay.empty 1) record
         val grounded = clasetReplay.ground clasetMeta.empty script
       in
         ((ignore
             (clasetReplay.REPLAY_TAC grounded
               ([], boolSyntax.T) (Context.snapshot ()));
           false)
          handle Portable.Interrupt => true
               | Feedback.HOL_ERR _ => false)
       end)

val _ =
  test
    ("a shared work cutoff in a recorded action escapes replay",
     fn () =>
       let
         val meter =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         fun action _ goal ctxt =
           (searchBudget.charge meter searchBudget.Candidate;
            Tactic.ACCEPT_TAC boolTheory.TRUTH goal ctxt)
         val record =
           clasetReplay.make_record
             {kind = clasetReplay.Wrapper, target = 1,
              created = {terms = [], types = []},
              validation = (fn _ => boolTheory.TRUTH),
              action = action, children = []}
         val script =
           clasetReplay.append (clasetReplay.empty 1) record
         val grounded = clasetReplay.ground clasetMeta.empty script
       in
         ((ignore
             (clasetReplay.REPLAY_TAC grounded
               ([], boolSyntax.T) (Context.snapshot ()));
           false)
          handle searchBudget.LimitReached
                   (searchBudget.Candidate, usage) =>
                   #candidates usage = 0
               | Feedback.HOL_ERR _ => false)
       end)

val _ =
  test
    ("lifting empty results still checks the goal position",
     fn () =>
       let val node = clasetGoal.from_goal ([], boolSyntax.T)
       in
         null (clasetGoal.lift_children node 1 []) andalso
         ((ignore (clasetGoal.lift_children node 2 []); false)
          handle Feedback.HOL_ERR _ => true)
       end)

val _ =
  test
    ("rendered variable membership distinguishes types and keeps order",
     fn () =>
       let
         val typed = mk_var ("typed", Type.bool)
         val other_typed = mk_var ("typed", Type.alpha)
         val fresh = mk_var ("fresh", Type.bool)
         val eq = boolSyntax.mk_eq (other_typed, other_typed)
         val parent = ([], typed)
         val child = ([fresh], eq)
         val node = clasetGoal.from_goal parent
         val expected = free_varsl [eq, fresh]
       in
         case clasetGoal.lift_children node 1 [child] of
             [(_, names)] =>
               ListPair.allEq (uncurry Term.aconv) (names, expected)
           | _ => false
       end)

(* [CARD_SUBSET] states Isabelle's [card_mono] with its second parameter
   bound after the first premise; read in hhf, the rule proves the atom. *)
val _ =
  test
    ("a supplied introduction rule is used through its nested binder",
     fn () =>
       let
         val goal =
           ([], ``!A B : 'a set. FINITE B ==> A SUBSET B ==>
                                 CARD A <= CARD B``)
         val (residues, _) =
           test_valid
             (classicalLib.FAST_TAC
                [clasetLib.Intro pred_setTheory.CARD_SUBSET]) goal
       in
         List.null residues
       end
       handle HOL_ERR _ => false)

(* A safe introduction rule is invertible only as stated.  Lifted to its
   atom, [!x. x <= x ==> !y. EVEN y ==> safe_nested_dd x y] would apply to
   every [safe_nested_dd a 1] and leave [EVEN 1], which is false.
   Isabelle's hhf never lifts an object-level binder, so its safe rules
   keep theirs.  Not a corpus entry; the review of 2026-12-20 found it. *)
val safe_nested_dd_def =
  new_definition
    ("safe_nested_dd_def",
     ``safe_nested_dd (x:num) (y:num) <=> x <= x + y``)
val safe_nested_rule =
  Tactical.prove
    (``!x:num. x <= x ==> !y. EVEN y ==> safe_nested_dd x y``,
     Rewrite.REWRITE_TAC
       [safe_nested_dd_def, arithmeticTheory.LESS_EQ_ADD])
val safe_nested_goal =
  ([``!n:num. safe_nested_dd n 1``], ``safe_nested_dd (a:num) 1``)

val _ =
  test
    ("a safe introduction rule keeps the binder it states",
     fn () =>
       let
         val rules = [clasetLib.SIntro safe_nested_rule]
         fun closes tactic =
           case total (test_valid tactic) safe_nested_goal of
               SOME ([], _) => true
             | _ => false
         val no_false_residue =
           case total (test_valid (classicalLib.SAFE_TAC rules))
                  safe_nested_goal of
               NONE => true
             | SOME (residues, _) =>
                 not (List.exists
                        (fn (_, w) => Term.aconv w ``EVEN 1``) residues)
       in
         closes (classicalLib.FAST_TAC rules) andalso
         closes (classicalLib.BEST_TAC rules) andalso no_false_residue
       end)

(* Two instances close [gd_P ?x]; one of them closes the next goal on
   sight but leaves [gd_R ?x] to a rule whose premise is its conclusion
   about a larger term, so its branch never ends.  The search must reach
   the other instance whichever premise comes first.  Isabelle's fast
   proves each goal in one order of the premises.  Not corpus entries;
   the review of 2026-12-21 found them. *)
val _ = new_constant ("gd_P", ``:num -> bool``)
val _ = new_constant ("gd_Q1", ``:num -> bool``)
val _ = new_constant ("gd_R1", ``:num -> bool``)
val gd_Q_def = new_definition ("gd_Q_def", ``gd_Q (x:num) = gd_Q1 x``)
val gd_R_def = new_definition ("gd_R_def", ``gd_R (x:num) = gd_R1 x``)
val gd_gg_def = new_definition ("gd_gg_def", ``gd_gg (x:num) = x``)
val growing_rules =
  [clasetLib.Intro
     (Tactical.prove
        (``!x. gd_Q1 x ==> gd_Q x``, Rewrite.REWRITE_TAC [gd_Q_def])),
   clasetLib.Intro
     (Tactical.prove
        (``!x. gd_R1 x ==> gd_R x``, Rewrite.REWRITE_TAC [gd_R_def])),
   clasetLib.Intro
     (Tactical.prove
        (``!x. gd_R (gd_gg (gd_gg x)) ==> gd_R (gd_gg x)``,
         Rewrite.REWRITE_TAC [gd_gg_def]))]

val growing_goals : Abbrev.goal list =
  let
    val first = ``?x. (gd_P x /\ gd_Q x) /\ gd_R x``
    val second = ``?x. gd_P x /\ gd_R x``
    val premises_first =
      [``gd_P b``, ``gd_P (gd_gg c)``, ``gd_Q (gd_gg c)``, ``gd_Q1 b``,
       ``gd_R1 b``]
    val premises_second = [``gd_P 0``, ``gd_P (gd_gg c)``, ``gd_R1 0``]
    fun chain premises conclusion =
      ([], boolSyntax.list_mk_imp (premises, conclusion))
  in
    [chain premises_first first, chain (rev premises_first) first,
     chain premises_second second, chain (rev premises_second) second]
  end

val _ =
  test
    ("a depth-first search leaves a branch that keeps growing",
     fn () =>
       let
         fun closes tactic goal =
           (case autoTestTimeout.apply (Time.fromSeconds 20)
                   (total (test_valid tactic)) goal of
                SOME ([], _) => true
              | _ => false)
           handle autoTestTimeout.TIMEOUT _ => false
       in
         List.all
           (fn tactic => List.all (closes tactic) growing_goals)
           [classicalLib.FAST_TAC growing_rules,
            classicalLib.SLOW_TAC growing_rules,
            classicalLib.BEST_TAC growing_rules]
       end)

(* Two assumptions close [gd_P ?x]; the instance the other goal's
   conclusion names, [c], leaves [gd_K c] to a rule whose premise assumes
   one more fact at every step, so its branch never ends.  The oldest
   assumption, [a], leads to the proof.  Isabelle's fast proves the goal.
   Not a corpus entry; the review of 2026-12-21 found it. *)
val _ = new_constant ("gd_Z", ``:num -> bool``)
val _ = new_constant ("gd_rr", ``:num -> bool``)
val gd_K_def = new_definition ("gd_K_def", ``gd_K (x:num) <=> T``)
val gd_S_def = new_definition ("gd_S_def", ``gd_S (x:num) (y:num) <=> T``)
val gd_g2_def = new_definition ("gd_g2_def", ``gd_g2 (x:num) = x``)
val naming_theorems =
  [Tactical.prove
     (``!u y z. gd_Z u ==> gd_K u ==> gd_S y z``,
      Rewrite.REWRITE_TAC [gd_S_def]),
   Tactical.prove
     (``!x. (gd_rr (gd_g2 x) ==> gd_K (gd_g2 x)) ==> gd_K x``,
      Rewrite.REWRITE_TAC [gd_K_def])]
val naming_rules = map clasetLib.Intro naming_theorems

(* Opening a witness fixed by an equation would turn the ordinary
   introduction into [gd_K (SUC n) ==> gd_K n]. No ancestor repeats. *)
val _ =
  test
    ("a recursive elimination does not make a goal grow in safe steps",
     fn () =>
       let
         val elim = Tactical.prove
           (``!n r. gd_K n ==> (!m. m = SUC n ==> gd_K m ==> r) ==> r``,
            simpLib.SIMP_TAC boolSimps.bool_ss [gd_K_def])
         val intro = Tactical.prove
           (``!n m. m = SUC n ==> gd_K m ==> gd_K n``,
            Rewrite.REWRITE_TAC [gd_K_def])
         fun refuses tac =
           let val rules = [clasetLib.SElim elim, clasetLib.Intro intro]
           in
             case autoTestTimeout.apply (Time.fromSeconds 10)
                    (total (test_valid (tac rules))) ([], ``gd_K 0``) of
                 NONE => true
               | SOME _ => false
           end handle autoTestTimeout.TIMEOUT _ => false
       in
         List.all refuses [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC]
       end)

(* The elimination and introduction together expose a witness. A rule
   about that existential can take us straight back to the original
   question, or to the same question about a successor. *)
local
  fun rule kind statement = kind (Tactical.prove
    (statement, simpLib.SIMP_TAC boolSimps.bool_ss [gd_K_def,gd_S_def]))
  val expose = rule clasetLib.SElim
    ``!n r. gd_K (SUC n) ==> (!m. gd_S n m ==> gd_K n ==> r) ==> r``
  val choose = rule clasetLib.Intro
    ``!n m. gd_S n m ==> gd_K n ==> gd_K (SUC n)``
  (* Exposing a witness alone gives neither the diagonal case of gd_S
     nor the next instance of gd_K. Give each introduction its converse. *)
  val diagonal = rule clasetLib.Dest
    ``!n. gd_K (SUC n) ==> gd_S n n``
  val split = rule clasetLib.SIntro
    ``!n. gd_K n ==> gd_S n n ==> gd_K (SUC n)``
  val back = rule clasetLib.SIntro
    ``!n. gd_K (SUC n) ==> ?m. gd_S n m /\ gd_K n``
  val advance = rule clasetLib.Dest
    ``!n. gd_K (SUC n) ==> gd_K (SUC (SUC n))``
  val grow = rule clasetLib.SIntro
    ``!n. gd_K (SUC (SUC n)) ==> ?m. gd_S n m /\ gd_K n``
  fun run tac rules goal =
    clasetLib.with_claset clasetLib.empty_cs
      (fn () => #1 (test_valid (tac (rules @ [expose,choose])) goal)) ()
  val target = ``gd_K (SUC n)``
in
val _ = test
  ("SAFE keeps the split when exposing a witness leads back to the goal",
   fn () => boolSyntax.goals_eq
     (run classicalLib.SAFE_TAC [split,back,diagonal] ([],target))
     [([],``gd_K n``), ([],``gd_S n n``)])

val _ = test
  ("exposing a witness cannot keep adding successors in safe steps",
   fn () =>
     List.all (fn tac =>
       boolSyntax.goals_eq
         (autoTestTimeout.apply (Time.fromSeconds 10)
           (run tac [grow,advance]) ([],``gd_P n ==> ^target``))
         [([``gd_P n``],target)])
       [classicalLib.SAFE_TAC,classicalLib.CLARIFY_TAC])
end

(* The bytecode interpreter is some thirty times slower: BEST_TAC's split
   of a goal with many parameters below takes 21 s there. *)
val closing_budget_seconds =
  if Systeml.ML_SYSNAME = "mosml" then 120 else 20

fun closes_in_time tactic goal =
  (case autoTestTimeout.apply
          (Time.fromSeconds (Int.toLarge closing_budget_seconds))
          (total (test_valid tactic)) goal of
       SOME ([], _) => true
     | _ => false)
  handle autoTestTimeout.TIMEOUT _ => false

fun naming_goal premises : Abbrev.goal =
  ([], boolSyntax.list_mk_imp
         (premises, ``?x y. gd_P x /\ (gd_Z x ==> gd_S y c)``))

val _ =
  test
    ("the oldest closing instance comes before one a conclusion names",
     fn () =>
       let val goal = naming_goal [``gd_P a``, ``gd_P c``, ``gd_K a``]
       in
         closes_in_time (classicalLib.FAST_TAC naming_rules) goal andalso
         closes_in_time (classicalLib.SLOW_TAC naming_rules) goal
       end)

(* Each of these goals has an equation for [x] and the unknown [y], which
   may come to hold [x], so [x] stays while another goal has [y].  Whether
   one has is asked of every goal after each step.  With all the other goals
   gone through for the answer, 200 goals took seven times the processor
   time they take with another premise in the equation's place.  The two are
   compared, as a busy machine slows both. *)
val _ = new_constant ("sh_K", ``:num -> bool``)
val sh_R_def = new_definition ("sh_R_def", ``sh_R (x:num) (i:num) <=> T``)

val _ =
  test
    ("many goals with an equation share an unknown",
     fn () =>
       let
         val rule =
           Tactical.prove (``!x i. sh_R x i``, Rewrite.REWRITE_TAC [sh_R_def])
         val tactic = classicalLib.FAST_TAC [clasetLib.Intro rule]
         fun goal premise =
           let
             fun conjunct i =
               ``^premise ==> sh_K y ==> sh_R x ^(numSyntax.term_of_int i)``
             val goals =
               boolSyntax.list_mk_conj (List.tabulate (200, conjunct))
           in
             ([], ``!x. ?y. ^goals``)
           end
         fun closing_time goal =
           let
             val timer = Timer.startCPUTimer ()
             val (goals, _) = test_valid tactic goal
             val {nongc = {usr, ...}, ...} = Timer.checkCPUTimes timer
           in
             if null goals then Time.toReal usr
             else raise Fail "goals left"
           end
       in
         closing_time (goal ``x = 0``) <=
         3.0 * closing_time (goal ``sh_K x``)
       end)

(* [set_former]: a theory gives the classical engines the reading of a
   membership in a former, here a constant of this test's.  A goal reads
   it from the declaration on and not after the declaration's removal,
   and of two declarations the one whose left side the other also
   rewrites is the reading taken: read through the general equation, the
   membership in [cf_former r r] would be a conjunction SAFE splits in
   two. *)
val cf_former_def =
  new_definition
    ("cf_former_def",
     ``cf_former (p : 'a -> bool) q = \x. p x /\ q x``)

val cf_former_same =
  Tactical.prove
    (``!p : 'a -> bool. cf_former p p = \x. p x``,
     Rewrite.REWRITE_TAC [cf_former_def])

val _ =
  test
    ("a set former's declared reading reaches the classical engines",
     fn () =>
       let
         val saved = Context.snapshot ()
         fun proves () =
           List.all
             (fn goal =>
                (case total (test_valid (classicalLib.FAST_TAC [])) goal
                 of
                     SOME ([], _) => true
                   | _ => false))
             [([], ``(x : 'a) IN cf_former p q ==> p x``),
              ([], ``cf_former (p : 'a -> bool) q x ==> q x``)]
         fun split () =
           case total (test_valid (classicalLib.SAFE_TAC []))
                  ([], ``(x : 'a) IN cf_former r r``)
           of
               SOME (residue, _) => length residue
             | NONE => 0
         fun run () =
           let
             val undeclared = proves ()
             val _ = boolLib.save_thm ("cf_general[set_former]", cf_former_def)
             val declared = proves ()
             val general_alone = split ()
             val _ = boolLib.save_thm ("cf_same[set_former]", cf_former_same)
             val specific_first = split ()
             val _ = clasetFormer.remove_set_former "cf_general"
             val _ = clasetFormer.remove_set_former "cf_same"
             val removed = proves ()
           in
             not undeclared andalso declared andalso general_alone = 2 andalso
             specific_first = 1 andalso not removed
           end
       in
         Portable.finally (fn () => Context.restore saved) run ()
       end)

(* A [set_former] equation whose left side has no constant head names no
   former the intake could look for; the declaration is dropped with a
   warning, and the engines go on with the readings they have. *)
val cf_variable_head =
  Tactical.prove
    (``!p : 'a -> bool. p = \x. p x``,
     Rewrite.REWRITE_TAC [boolTheory.ETA_AX])

val _ =
  test
    ("an ill-formed set former declaration is dropped when declared",
     fn () =>
       let
         val saved = Context.snapshot ()
         fun run () =
           let
             val _ = boolLib.save_thm ("cf_general[set_former]", cf_former_def)
             val _ =
               boolLib.save_thm
                 ("cf_variable_head[set_former]", cf_variable_head)
           in
             (case total
                     (test_valid (classicalLib.FAST_TAC []))
                     ([], ``(x : 'a) IN cf_former p q ==> p x``)
              of
                  SOME ([], _) => true
                | _ => false)
           end
       in
         Portable.finally (fn () => Context.restore saved) run ()
       end)

(* A depth-first search follows its first alternative wherever it leads.
   Each goal below has an alternative that never ends without growing --
   every step assumes one more fact -- and a short proof beside it; the
   search must reach the proof in each declaration order of the rules, and
   with the instance the other goal names oldest.  Isabelle's fast and
   slow prove each goal in one order.  Not corpus
   entries; the review of 2026-12-21 found them. *)
val _ = new_constant ("fair_rr", ``:num -> bool``)
val _ = new_constant ("fair_kk", ``:num -> bool``)
val _ = new_constant ("fair_pp", ``:num -> bool``)
val fair_g2_def = new_definition ("fair_g2_def", ``fair_g2 (x:num) = x``)
val fair_gg_def = new_definition ("fair_gg_def", ``fair_gg (x:num) = x``)
val fair_hf_def = new_definition ("fair_hf_def", ``fair_hf (x:num) = x``)
val fair_top_def =
  new_definition ("fair_top_def", ``fair_top (x:num) <=> T``)
val fair_gR_def = new_definition ("fair_gR_def", ``fair_gR (x:num) <=> T``)
val fair_tt_def = new_definition ("fair_tt_def", ``fair_tt (x:num) <=> T``)
val fair_member_def =
  new_definition ("fair_member_def", ``fair_member (x:num) <=> T``)
fun fair_rule (statement, definitions) =
  clasetLib.Intro
    (Tactical.prove (statement, Rewrite.REWRITE_TAC definitions))
val fair_grow =
  fair_rule
    (``!x. fair_gR (fair_gg (fair_gg x)) ==> fair_gR (fair_gg x)``,
     [fair_gg_def])
val fair_assume_R =
  fair_rule
    (``!x. (fair_rr (fair_g2 x) ==> fair_gR (fair_g2 x)) ==> fair_gR x``,
     [fair_gR_def])
val fair_unfold =
  fair_rule (``!y. fair_kk y ==> fair_hf y = y``, [fair_hf_def])
val fair_witness =
  fair_rule
    (``!x. (?w. w = x /\ fair_pp w) ==> fair_top x``, [fair_top_def])
val fair_assume_top =
  fair_rule
    (``!x. (fair_rr (fair_g2 x) ==> fair_top (fair_g2 x)) ==> fair_top x``,
     [fair_top_def])

fun fair_chain premises conclusion : Abbrev.goal =
  ([], boolSyntax.list_mk_imp (premises, conclusion))

fun both_orders rules = [rules, rev rules]

val _ =
  test
    ("a depth-first search reaches a proof beside an endless branch",
     fn () =>
       let
         val growing =
           fair_chain [``fair_gR (fair_gg (fair_gg c))``]
             ``fair_gR (fair_gg c)``
         val witnessed =
           fair_chain [``fair_kk l``, ``fair_pp (fair_hf l)``]
             ``fair_top l``
         val newest_named =
           naming_goal [``gd_P c``, ``gd_P a``, ``gd_K a``]
         fun proves tactics goal rules =
           List.all
             (fn tactic => closes_in_time (tactic rules) goal) tactics
         val fast_slow = [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
       in
         List.all (proves fast_slow growing)
           (both_orders [fair_grow, fair_assume_R]) andalso
         List.all (proves [classicalLib.SLOW_TAC] witnessed)
           (both_orders [fair_unfold, fair_witness, fair_assume_top]) andalso
         proves fast_slow newest_named naming_rules
       end)

(* The same for a rule an unknown set meets only applied: [?s y] meets
   [fair_tt 0] with the set [\y. fair_tt 0], and the membership rule,
   offered before it, assumes one more fact at every step. *)
val _ =
  test
    ("a depth-first search reaches an applied set beside an endless branch",
     fn () =>
       let
         val membership =
           Tactical.prove
             (``!x (s:num->bool).
                  (fair_member x ==> fair_g2 x IN s) ==> x IN s``,
              Rewrite.REWRITE_TAC [fair_member_def, fair_g2_def])
         val tt =
           Tactical.prove (``fair_tt 0``, Rewrite.REWRITE_TAC [fair_tt_def])
         val base =
           add_intros [("fair-exists", clasetSeedTheory.EXISTS_INTRO_THM)]
             clasetLib.empty_cs
         val goal = ([], ``?s:num->bool. !y. y IN s``)
         fun proves cs =
           List.all
             (fn tactic =>
               closes_in_time (NTactical.DETERM (tactic cs)) goal)
             [classicalLib.CS_FAST_TAC, classicalLib.CS_SLOW_TAC]
       in
         List.all proves
           [add_intros [("fair-membership", membership)]
              (add_intros [("fair-tt", tt)] base),
            add_intros [("fair-tt", tt)]
              (add_intros [("fair-membership", membership)] base)]
       end)

(* Two assumptions close [gd_P ?x]: [d], which no other fact names, and
   [a], of which [gd_K a] holds too.  Every fact about [d] holds of [a],
   so [a] stands in for [d] and comes first although [d] is older.  [d]
   leaves [gd_K d] to the rule that assumes one more fact at every step,
   which a depth search follows to its bound. *)
val _ =
  test
    ("a closing instance another stands in for comes after it",
     fn () =>
       let
         val cs =
           add_intros
             (Lib.mapi
                (fn index => fn theorem =>
                  ("stand-in-" ^ Int.toString index, theorem))
                naming_theorems)
             (clasetLib.the_claset ())
       in
         closes_in_time
           (NTactical.DETERM
              (classicalLib.CS_DEPTH_SOLVE_TAC {dup = false} 1000 cs))
           (naming_goal [``gd_P d``, ``gd_P a``, ``gd_K a``])
       end)

(* An unknown under a premise's binder: [!Q. (!x. Q x) ==> ar_kA] applied
   to [ar_kA] leaves [!x. ?Q x] spelt [$! ?Q], which a later step takes
   apart, and [ar_kB 0] or [!y. ar_kB y] closes [?Q x].  Replay meets the
   premise grounded, [!x. ar_kB 0], and takes apart at the rule step only
   what the search took there.  Isabelle's fast, slow and best prove
   both; the review of 2026-12-22 found them. *)
val ar_kA_def = new_definition ("ar_kA_def", ``ar_kA = T``)
val ar_kB_def = new_definition ("ar_kB_def", ``ar_kB (n:num) = T``)
val unknown_binder_rule =
  clasetLib.Intro
    (Tactical.prove
       (``!Q. (!x:num. Q x) ==> ar_kA``, Rewrite.REWRITE_TAC [ar_kA_def]))

val _ =
  test
    ("a rule step replays the prefix the search took of its premise",
     fn () =>
       List.all
         (fn closing =>
            List.all
              (fn tactic =>
                 closes_in_time (tactic [unknown_binder_rule, closing])
                   ([], ``ar_kA``))
              [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
               classicalLib.BEST_TAC])
         (map
            (fn statement =>
               clasetLib.Intro
                 (Tactical.prove
                    (statement, Rewrite.REWRITE_TAC [ar_kB_def])))
            [``ar_kB 0``, ``!y. ar_kB y``]))

(* [!P x. P x ==> ar_kA] instantiated leaves the assumption
   [?P ?x ==> ar_kA], which the safe elimination of an implication takes
   apart: the rule's bare [?p] stands for the applied unknown [?P ?x].
   [ar_kB 0], swapped, then closes [~(?P ?x)].  Isabelle's fast, slow and
   best prove it; the review of 2026-12-22 found it. *)
val _ =
  test
    ("an implication from an applied unknown is taken apart",
     fn () =>
       let
         val closing =
           clasetLib.Intro
             (Tactical.prove (``ar_kB 0``, Rewrite.REWRITE_TAC [ar_kB_def]))
       in
         List.all
           (fn tactic =>
              closes_in_time (tactic [closing])
                ([``!P (x:num). P x ==> ar_kA``], ``ar_kA``))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC]
       end)

(* With no rule supplied, [~(?P ?x)] is closed by the truth swapped,
   [~T ==> r]: [?P ?x] stands for [T] with [?P] the constant function
   [\x. T].  Isabelle's fast, slow and best prove it so. *)
val _ =
  test
    ("an applied unknown is closed by a constant rule",
     fn () =>
       List.all
         (fn tactic =>
            closes_in_time (tactic [])
              ([``!P (x:num). P x ==> ar_kA``], ``ar_kA``))
         [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
          classicalLib.BEST_TAC])

(* The inferences of a call that fails in time. *)
fun fails_within inferences tactic goal =
  let
    val _ = Count.counting_thms true
    val _ = Count.reset_thm_count ()
    val failed =
      autoTestTimeout.apply
        (Time.fromSeconds (Int.toLarge closing_budget_seconds))
        (tactic_fails tactic) goal
      handle autoTestTimeout.TIMEOUT _ => false
    val total = #total (Count.thm_count ())
    val _ = Count.counting_thms false
  in
    failed andalso total < inferences
  end

(* [DIV_P] equates [P (p DIV q)] with another formula for any [P], and
   splitting that equation leaves [?P (?p DIV ?q)] by itself, which every
   formula of the goal answers.  DEEPEN_TAC reads the fact as an assumption
   too, and tries that at each depth. *)
val _ =
  test
    ("a fact about any predicate ends a search it does not help",
     fn () =>
       let
         fun fails_soon inferences tactic =
           fails_within inferences (tactic [arithmeticTheory.DIV_P])
             ([], ``0 < x ==> ((x * y + r) DIV x = y + r DIV x)``)
       in
         List.all (fails_soon 30000)
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC] andalso
         fails_soon 600000 classicalLib.DEEPEN_TAC
       end)

val _ =
  test
    ("a search splits an equation of an applied unknown that a proof needs",
     fn () =>
       List.all
         (fn tactic =>
            closes_in_time (tactic [])
              ([``!P. P (0:num) <=> ar_kA``], ``ar_kA``))
         [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
          classicalLib.BEST_TAC])

val lo_next_def = new_definition ("lo_next_def", ``lo_next (n:num) = SUC n``)
val lo_same_def = new_definition ("lo_same_def", ``lo_same (n:num) = n``)
val lo_is_def = new_definition ("lo_is_def", ``lo_is (m:num) n = (n = m)``)
val lo_goal_def = new_definition ("lo_goal_def", ``lo_goal (n:num) = T``)
val lo_mid_def = new_definition ("lo_mid_def", ``lo_mid (n:num) = T``)
val lo_start_def = new_definition ("lo_start_def", ``lo_start (n:num) = T``)

val _ =
  test
    ("a search splits an equation of an applied unknown after other steps",
     fn () =>
       let
         val equation =
           Tactical.prove
             (``!P a. P (lo_same a) <=> ?k. lo_is a k /\ P k``,
              Rewrite.REWRITE_TAC
                [lo_is_def, lo_same_def, boolTheory.UNWIND_THM2])
         fun rule tm =
           clasetLib.Intro
             (Tactical.prove
                (tm, Rewrite.REWRITE_TAC [lo_goal_def, lo_mid_def]))
         val rules =
           map rule
             [``!x. lo_start (lo_same x) ==> lo_mid x``,
              ``!x. lo_mid (lo_same x) ==> lo_goal x``,
              ``!x. lo_mid (lo_next x) ==> lo_goal x``]
       in
         List.all
           (fn tactic =>
              closes_in_time (tactic (equation :: rules))
                ([``lo_is (lo_next a) b``, ``lo_start b``], ``lo_goal a``))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC, classicalLib.DEEPEN_TAC]
       end)

(* The fact applies an unknown to unknowns, and no goal has it bare: to
   leave that goal for last lets the others go round for long. *)
val _ =
  test
    ("a goal that applies an unknown waits only for one that settles it",
     fn () =>
       let
         val statement =
           concl
             (INST_TYPE [alpha |-> ``:num``] pred_setTheory.FINITE_ISO_NUM)
         val conclusion =
           #2 (boolSyntax.strip_imp (#2 (boolSyntax.strip_forall statement)))
       in
         List.all
           (fn tactic =>
              fails_within 10000 (tactic [pred_setTheory.FINITE_ISO_NUM])
                ([], conclusion))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC]
       end)

val dead_fits_def =
  new_definition ("dead_fits_def", ``dead_fits (m:num) (l:num) = F``)
val dead_take_def =
  new_definition ("dead_take_def", ``dead_take (m:num) (l:num) = m``)

(* The fact splits the equation into the goal and [dead_fits] of either
   side, which nothing proves, and applies to the goal again. *)
val _ =
  test
    ("a search gives up a line with a goal that can get no step",
     fn () =>
       let
         val fact =
           Tactical.prove
             (``!l m n. dead_fits m l /\ dead_fits n l ==>
                        ((dead_take m l = dead_take n l) <=> (m = n))``,
              Rewrite.REWRITE_TAC [dead_fits_def])
       in
         List.all
           (fn tactic =>
              fails_within 5000 (tactic [fact])
                ([], ``(dead_take m l = dead_take n l) <=> (m = n)``))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
       end)

val _ = new_constant ("late_holds", ``:num -> (num -> bool) -> bool``)

(* [?P 29] has a step only at the last value of [?P] that is tried. *)
val _ =
  test
    ("a goal that gets its step from another goal's value is not given up",
     fn () =>
       let
         val assumptions =
           List.tabulate
             (30, fn i =>
                let val n = numSyntax.term_of_int i
                in ``late_holds ^n (\x:num. x = ^n)`` end)
       in
         List.all
           (fn tactic =>
              closes_in_time (tactic [])
                (assumptions, ``?n P. late_holds n P /\ P 29``))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC]
       end)

(* A proof the depth-first search finds on its first alternative, past the
   first work bound, while every frame on its path holds an alternative
   whose failing subtree is exponential: [fair_left] and [fair_right]
   count the argument down, either taking each step, and neither reaches
   zero.  The fair search must go on with the path the depth-first search
   follows rather than leave it for the frames beneath it.  Isabelle's
   fast proves the goal in about a second.  Not a corpus entry; the review
   of 2026-12-22 found it. *)
val fair_succ_def = new_definition ("fair_succ_def", ``fair_succ (x:num) = x``)
val fair_path_def =
  new_definition ("fair_path_def", ``fair_path (x:num) <=> T``)
val fair_left_def =
  new_definition ("fair_left_def", ``fair_left (x:num) <=> T``)
val fair_right_def =
  new_definition ("fair_right_def", ``fair_right (x:num) <=> T``)

val _ =
  test
    ("a fair search keeps to the path depth-first search follows",
     fn () =>
       let
         fun rule statement definition = fair_rule (statement, [definition])
         val rules =
           [rule ``!x. fair_left x ==> fair_path (fair_succ x)``
              fair_path_def,
            rule ``!x. fair_path x ==> fair_path (fair_succ x)``
              fair_path_def,
            rule ``!k. fair_left k ==> fair_left (fair_succ k)``
              fair_left_def,
            rule ``!k. fair_right k ==> fair_left (fair_succ k)``
              fair_left_def,
            rule ``!k. fair_left k ==> fair_right (fair_succ k)``
              fair_right_def,
            rule ``!k. fair_right k ==> fair_right (fair_succ k)``
              fair_right_def,
            rule ``fair_path 0`` fair_path_def]
         fun numeral 0 = ``0:num``
           | numeral n = mk_comb (``fair_succ``, numeral (n - 1))
         val goal = ([], mk_comb (``fair_path``, numeral 300))
       in
         List.all
           (fn tactic => closes_in_time (tactic rules) goal)
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
       end)

(* A rule attempt that fails to unify proves nothing, so it makes no
   theorem: FAST spends the same kernel inferences on a failing goal with
   or without elimination rules whose major premise [lz_q x x] the
   assumption [lz_q a b] retrieves and does not meet. *)
val lz_q_def =
  new_definition ("lz_q_def", ``lz_q (x:num) (y:num) <=> x <> y``)
val _ = new_constant ("lz_P", ``:num -> bool``)
val _ = new_constant ("lz_C", ``:bool``)

val _ =
  test
    ("a rule that does not unify costs no inference",
     fn () =>
       let
         fun rule i =
           Tactical.prove
             (``!x r. lz_q x x ==> (lz_P ^(numSyntax.term_of_int i) ==> r)
                      ==> r``,
              Rewrite.REWRITE_TAC [lz_q_def])
         val unmet =
           add_elims
             (List.tabulate (16, fn i => ("lz_unmet" ^ Int.toString i,
                                         rule i)))
             clasetLib.empty_cs
         val goal = ([``lz_q a b``], ``lz_C``)
         fun inferences cs =
           let
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val outcome =
               total
                 (test_valid
                    (NTactical.DETERM (classicalLib.CS_FAST_TAC cs)))
                 goal
             val count = #total (Count.thm_count ())
             val _ = Count.counting_thms false
           in
             (Option.isSome outcome, count)
           end
       in
         inferences unmet = inferences clasetLib.empty_cs
       end)

(* src/Provers/hypsubst.ML:200 @ Isabelle2025-2 substitutes a variable
   through an equality with an unknown on the other side: here [x] by the
   witness still to be chosen, which the assumption about [x] then meets.
   The unknown is made before [x] is, so it cannot become [x].  Where [x]
   occurs on the unknown's side, the substitution would not remove it, so
   the equality stays, and closes the disjunct.  A free variable [b] is
   substituted by a witness the goal shares with a sibling branch, which
   chooses it: closing the first branch by choosing [b] instead leaves
   [b = c] to the second. *)
local
  val witness_cs =
    add_sintros
      [("subst-unknown-disj", clasetSeedTheory.DISJ_CINTRO_THM),
       ("subst-unknown-conj", boolTheory.AND_INTRO_THM)]
      (add_intros
         [("subst-unknown-exists", clasetSeedTheory.EXISTS_INTRO_THM),
          ("subst-unknown-refl", boolTheory.EQ_REFL)]
         clasetLib.empty_cs)
  fun solves goal =
    tactic_solves (NTactical.DETERM (classicalLib.CS_FAST_TAC witness_cs))
      ([], goal)
    handle HOL_ERR _ => false
in
val _ =
  test
    ("CS_FAST_TAC substitutes a variable by an unknown",
     fn () => solves “?y:'a. !x. x = y ==> P x ==> P y”)

val _ =
  test
    ("CS_FAST_TAC keeps an equality whose variable occurs on both sides",
     fn () => solves “?y:'a. !x. x = f x y ==> x = f x y \/ R”)

val _ =
  test
    ("CS_FAST_TAC substitutes a variable by a shared unknown",
     fn () => solves “?y:'a. (b = y ==> P b ==> P y) /\ y = c”)
end

(* A rule's hypothesis is an assumption of the goal the caller posed,
   as a fact proved in a context from one of its assumptions is in
   Isabelle2025-2, where fast and blast apply it whatever the search
   has done to the subgoal's premises.  Here a safe step takes the
   assumption apart first: a conjunction is split, an equality
   substituted. *)
local
  val s = mk_var ("context_rule_s", ``:'a set``)
  val u = mk_var ("context_rule_u", ``:'a set``)
  fun member name = mk_var (name, Type.alpha)
  val (x, y, a, b) =
    (member "context_rule_x", member "context_rule_y",
     member "context_rule_a", member "context_rule_b")
  val n = mk_var ("context_rule_n", ``:num``)
  val both = ``^x IN ^s /\ ^y IN ^s``
  val base =
    GENL [x, y]
      (DISCH both
         (EQ_MP (SYM (Drule.SPECL [s, u, x] pred_setTheory.IN_UNION))
            (DISJ1 (CONJUNCT1 (ASSUME both)) ``^x IN ^u``)))
  val pair = ``^y IN ^u /\ ^x IN ^u``
  val zero = ``^n = 0``
  fun goal_of hypothesis =
    ([hypothesis, ``^a IN ^s``, ``^b IN ^s``], ``^a IN ^s UNION ^u``)
  fun with_hypothesis hypothesis =
    [clasetLib.Intro (Drule.ADD_ASSUM hypothesis base)]
in
val _ =
  test
    ("FAST_TAC applies a rule whose hypothesis the posed goal assumes",
     fn () =>
       List.all
         (fn hypothesis =>
            tactic_solves (classicalLib.FAST_TAC (with_hypothesis hypothesis))
              (goal_of hypothesis))
         [pair, zero])

(* A hypothesis the goal does not assume is the context's all the same:
   Isabelle2025-2's fast applies a fact whatever hyps it carries, and its
   proof keeps them. *)
val _ =
  test
    ("FAST_TAC applies a rule whose hypothesis the goal does not assume",
     fn () =>
       let
         val (asl, w) = goal_of zero
         val (residues, validation) =
           classicalLib.FAST_TAC (with_hypothesis pair) (asl, w)
             (Context.snapshot ())
         val theorem = validation []
       in
         List.null residues andalso aconv (concl theorem) w andalso
         boolSyntax.tmem pair (hyp theorem) andalso
         List.all (fn h => boolSyntax.tmem h (pair :: asl))
           (hyp theorem)
       end)
end

(* A rule stated about a membership in an abstraction, [x IN (\y. P (SUC
   y))], meets the applied atom [h (SUC a)] as the unifier reads it,
   [P (SUC x)], and the index has to offer it there; FAST failed here
   before it did. *)
val in_abs_R_def =
  new_definition ("in_abs_R_def", ``in_abs_R (x:num) = (x = x)``)
val _ =
  test
    ("FAST_TAC uses a rule about a membership in an abstraction",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!P x. x IN (\y. P (SUC y)) ==> in_abs_R x``,
              Rewrite.REWRITE_TAC [in_abs_R_def])
       in
         tactic_solves (classicalLib.FAST_TAC [clasetLib.Dest rule])
           ([], ``(h:num -> bool) (SUC a) ==> in_abs_R a``)
       end
       handle HOL_ERR _ => false)

(* An existential over pairs is opened with one unknown for the pair.  A
   goal that takes the pair apart, as [a = FST ?p] does, says what its
   components are and nothing of the pair, so a search that never wrote
   the unknown as a pair stopped there. *)
val _ =
  List.app
    (fn (name, tactic) =>
      test
        (name ^ " finds a pair by its components",
         fn () =>
           List.all (fn w => closes_in_time (tactic []) ([], w))
             [``par_r (a : 'a, b : 'b) ==> ?p. (a = FST p) /\ par_r p``,
              ``par_r (a : 'a, b : 'b) ==> ?p. par_r p /\ (b = SND p)``,
              ``par_r (a : 'a, b : 'b, c : 'c) ==>
                ?p. (b = FST (SND p)) /\ par_r p``,
              ``par_r (a : 'a, b : 'b) ==>
                ?p. ((b, a) = (\(x, y). (y, x)) p) /\ par_r p``,
              ``par_r (q : 'a # 'b) /\ (a = FST q) ==>
                ?p. (a = FST p) /\ par_r p``]))
    [("FAST_TAC", classicalLib.FAST_TAC),
     ("SLOW_TAC", classicalLib.SLOW_TAC),
     ("BEST_TAC", classicalLib.BEST_TAC),
     ("ASTAR_TAC", classicalLib.ASTAR_TAC),
     ("DEEPEN_TAC", classicalLib.DEEPEN_TAC)]

(* A wrapper can first try the displayed goal under fewer assumptions.
   That copy has no permission to instantiate the original pair. *)
val _ =
  test
    ("FAST can fall back after weakening a goal about an unknown pair",
     fn () =>
       let
         fun weaken base (goal as (asl,w)) ctxt =
           case asl of
               [] => base goal ctxt
             | _ :: rest =>
                 if same_const (fst (boolSyntax.strip_comb w))
                      pairSyntax.uncurry_tm then base (rest,w) ctxt
                 else base goal ctxt
         fun wrap base = NTactical.NORELSE (weaken base, base)
         val cs = clasetLib.empty_cs
           |> clasetLib.add_rule {kind=clasetRules.Intro,safe=false,prio=NONE}
                ("exists", clasetSeedTheory.EXISTS_INTRO_THM)
           |> clasetLib.add_unsafe_wrapper ("weaken", wrap)
       in
         closes_in_time (NTactical.DETERM (classicalLib.CS_FAST_TAC cs))
           ([``~R (v:'a)``, ``q:bool``],
            ``?t. (\(a:'a,c:'b). R a ==> (J c:bool)) t``)
       end)

(* An implication is taken apart by a step of the engine and not by a rule,
   also where it is a tupled abstraction's body applied to a pair the
   search has yet to find. *)
val pair_sub_def =
  new_definition
    ("pair_sub_def",
     ``pair_sub (r : 'a # 'b -> bool) s = !z. r z ==> s z``)
val _ =
  List.app
    (fn (name, tactic) =>
      test
        (name ^ " takes an implication about an unknown pair apart",
         fn () =>
           let
             val dest =
               Tactical.prove
                 (``!r s z. pair_sub r s ==> r z ==> (s z : bool)``,
                  Tactical.EVERY
                    [Rewrite.REWRITE_TAC [pair_sub_def],
                     Tactical.REPEAT Tactic.STRIP_TAC, Tactic.RES_TAC])
             val implication =
               ``\(x : 'a, y : 'b). par_p x ==> (par_q y : bool)``
           in
             List.all (fn goal => closes_in_time (tactic [dest]) goal)
               [([``~par_p (a : 'a)``], ``?z. ^implication z``),
                ([``~par_p (a : 'a)``],
                 ``?z. (\(x : 'a, y : bool). par_p x ==> y) z``),
                ([``par_q (b : 'b) : bool``], ``?z. ^implication z``),
                ([``~par_p (a : 'a)``, ``!z. ~(^implication z)``],
                 ``par_g : bool``),
                ([``par_q (c : 'c) : bool``],
                 ``?z. (\(x : 'a, y : 'b, w : 'c). par_r x y ==> par_q w) z``),
                ([``par_p (a : 'a) : bool``],
                 ``?z. (\(x : 'a, y : 'b).
                         !w : 'c. par_r x y w ==> par_p x) z``),
                ([``pair_sub ^implication par_s``, ``^implication (a, b)``],
                 ``par_s (a : 'a, b : 'b) : bool``)]
           end
           handle HOL_ERR _ => false))
    [("FAST_TAC", classicalLib.FAST_TAC),
     ("SLOW_TAC", classicalLib.SLOW_TAC),
     ("BEST_TAC", classicalLib.BEST_TAC),
     ("ASTAR_TAC", classicalLib.ASTAR_TAC),
     ("DEEPEN_TAC", classicalLib.DEEPEN_TAC)]

(* Isabelle's fast and best prove [using_k] from [p 3] using
   [(?n. p n) ==> using_k]: the inserted implication is taken apart and
   its premise proved by [exI].  The destruction rule the call makes of
   it first needs an assumption [?n. p n], which the goal never has. *)
val using_k_def = new_definition ("using_k_def", ``using_k = T``)
val _ =
  test
    ("FAST_TAC and BEST_TAC prove an implication's premise as using does",
     fn () =>
       let
         val implication =
           Tactical.prove
             (``(?n:num. p n) ==> using_k``,
              Rewrite.REWRITE_TAC [using_k_def])
         val goal = ([``(p:num -> bool) 3``], ``using_k``)
       in
         List.all
           (fn tactic => tactic_solves (tactic [implication]) goal)
           [classicalLib.FAST_TAC, classicalLib.BEST_TAC]
       end
       handle HOL_ERR _ => false)

(* An inserted induction theorem applies to every goal it leaves, and the
   search with it need not end.  The user has not asked for that search,
   so it has a budget. *)
val _ =
  test
    ("the closing tactics fail with an induction theorem cited in vain",
     fn () =>
       List.all
         (fn (tactic, theorem) =>
            autoTestTimeout.apply
              (Time.fromSeconds
                 (if Systeml.ML_SYSNAME = "mosml" then 300 else 60))
              (tactic_fails (tactic [theorem])) ([], ``p ==> (q:bool)``)
            handle autoTestTimeout.TIMEOUT _ => false)
         ((classicalLib.DEEPEN_TAC, numTheory.INDUCTION) ::
          map (fn tactic => (tactic, relationTheory.TC_STRONG_INDUCT))
            [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
             classicalLib.BEST_TAC, classicalLib.SLOW_BEST_TAC,
             classicalLib.FIRST_BEST_TAC, classicalLib.ASTAR_TAC,
             classicalLib.SLOW_ASTAR_TAC, classicalLib.DEEPEN_TAC]))

(* What [tactic] charges a second reading of [goal] as applications. *)
fun reading_applications tactic goal =
  let
    val used = ref 0
    fun search goal ctxt =
      Portable.finally
        (fn () =>
           used :=
             #applications
               (searchBudget.usage (valOf (clasetLib.reading_budget ctxt))))
        (NTactical.DETERM tactic goal) ctxt
  in
    ignore
      (clasetLib.closing_retry {own_budget = NONE} Tactical.NO_TAC
         (fn _ => SOME search) goal (Context.snapshot ()))
    handle HOL_ERR _ => ();
    !used
  end

val less_refl_cs =
  add_elims
    [("less-refl",
      Tactical.prove
        (``!x b. x < x ==> b``,
         Rewrite.REWRITE_TAC [prim_recTheory.LESS_REFL]))]
    clasetLib.empty_cs

fun with_forty assumption =
  (List.tabulate
     (40, fn index =>
        subst [``x:num`` |-> mk_var ("x" ^ Int.toString index, ``:num``)]
          assumption),
   ``q:bool``)

(* A step of a second reading is charged for the rules it tries, also
   where they do not apply: each of these assumptions has the constant of
   the elimination's major premise, and none is an instance of it. *)
val _ =
  test
    ("a second reading is charged for the rules a step tries",
     fn () =>
       let
         val applications =
           reading_applications (classicalLib.CS_FAST_TAC less_refl_cs) o
           with_forty
         val apart = applications ``x > (c:num)``
         val met = applications ``x < (c:num)``
       in
         apart > 0 andalso met >= apart + 40 * 30
       end)

(* The nodes of all depths count the rules tried together, and each depth
   is charged for its own only.  So one more depth of a search that fails
   alike at each costs the same, however many went before. *)
val _ =
  test
    ("a second reading is charged once for the rules DEEPEN tries",
     fn () =>
       let
         fun from start =
           reading_applications
             (classicalLib.CS_DEEPEN_TAC less_refl_cs {start = start})
             (with_forty ``x < (c:num)``)
         val one = from 10
         val two = from 8
         val three = from 6
       in
         one > 0 andalso two > one andalso three - two = two - one
       end)

(* A split leaves both subgoals the parameters of the goal it divides.
   Best-first search weighs a state's parameters, and one that weighed
   them once for each subgoal took half a minute here: every split cost
   as much as six new parameters, so the search tried all else first. *)
val _ =
  test
    ("BEST_TAC splits a goal with many parameters",
     fn () =>
       closes_in_time (classicalLib.BEST_TAC [])
         ([], ``(!a b c d e f. par_P a b c d e f ==> par_Q f e d c b a) ==>
                (!a b c d e f. par_P a b c d e f) ==>
                !a b c d e f. ?x y z. par_Q a b c x y z``))

(* The first two rules lead from [again_g ?x] back to it, each time about
   a new unknown.  Best-first search took these for new states, all of one
   size, and never came to the larger ones that the third rule makes. *)
val _ =
  test
    ("BEST_TAC knows a state again whose unknowns have other names",
     fn () =>
       let
         val definitions =
           map new_definition
             [("again_g_def", ``again_g (x:num) = T``),
              ("again_r_def", ``again_r (x:num) (y:num) = T``),
              ("again_h_def", ``again_h (x:num) = T``)]
         fun rule statement =
           clasetLib.Intro
             (Tactical.prove (statement, Rewrite.REWRITE_TAC definitions))
         val circle =
           [rule ``!x y. again_r x y ==> again_g x``,
            rule ``!x y. again_g y ==> again_r x y``]
         val way_out = rule ``!x. again_h x /\ again_h (SUC x) ==> again_g x``
         val goal = ([``again_h a``, ``again_h (SUC a)``], ``?x. again_g x``)
         fun gives_up tactic =
           autoTestTimeout.apply (Time.fromSeconds 20)
             (fn () => not (isSome (total (test_valid tactic) goal))) ()
           handle autoTestTimeout.TIMEOUT _ => false
       in
         closes_in_time (classicalLib.BEST_TAC (way_out :: circle)) goal
         andalso
         closes_in_time (classicalLib.BEST_TAC (circle @ [way_out])) goal
         andalso gives_up (classicalLib.BEST_TAC circle)
       end)

(* What a search state computes of its open goals is kept with the state,
   so a step that binds an unknown they share must not leave the new state
   with its parent's. *)
val _ =
  test
    ("a step that binds a shared unknown leaves none undetermined",
     fn () =>
       let
         val ty = Type.ind
         val (unknown, store) =
           clasetMeta.new_meta {allow = [], ty = ty} clasetMeta.empty
         fun holds name tm = mk_comb (mk_var (name, ty --> bool), tm)
         fun goal asl name =
           {params = [], asl = asl, w = holds name unknown}
         val node =
           create_node
             {goals =
                [goal [holds "shared_p" (boolSyntax.mk_arb ty)] "shared_p",
                 goal [] "shared_q", goal [] "shared_r"],
              store = store, level = 0}
         val before_step = clasetGoal.undetermined_metas node
         val (_, next) =
           first_node_step (clasetStep.inst_step_in (Context.snapshot ()))
             clasetLib.empty_cs node 1
       in
         aconv_list before_step [unknown] andalso
         clasetGoal.goal_count next = 2 andalso
         List.null (clasetGoal.undetermined_metas next) andalso
         aconv_list (clasetGoal.undetermined_metas node) [unknown]
       end)

(* CLARIFY closes one of an implication's two premises itself, reading it
   in the engine's spelling, where an assumption [!v. q v] is [$! q]. *)
val _ =
  let
    val universal = ``!v:num. spelt_q (a:num) v``
    val contracted = mk_comb (rator universal, rator (body (rand universal)))
    val result = ``spelt_r : bool``
    fun proves tactic (fact, antecedent) =
      closes_in_time tactic
        ([boolSyntax.mk_imp (antecedent, result), fact], result)
    fun spellings tactic =
      List.all (proves tactic)
        [(universal, universal), (universal, contracted),
         (contracted, universal), (contracted, contracted)]
  in
    test
      ("CLARIFY_TAC closes a premise in whichever way it spells a universal",
       fn () => spellings (classicalLib.CLARIFY_TAC []))
  end

(* The search does not know the definitions of the test predicates. Give
   it the converse of each safe introduction as an ordinary destruction,
   so that an assumption of the conclusion recovers the premise. *)
fun directions iff =
  let
    val (xs, _) = boolSyntax.strip_forall (concl iff)
    val (forward, backward) = EQ_IMP_RULE (Drule.SPECL xs iff)
  in
    (GENL xs forward, GENL xs backward)
  end

fun reversible_intro (forward, backward) =
  [clasetLib.SIntro forward, clasetLib.Dest backward]

(* A rule that concludes a universal applies to a goal that is one also
   after the safe step has opened it, and only there: the rule about
   [opened_r] and the one about pairs would otherwise meet their own
   premises without end. *)
local
  val definitions =
    map boolLib.new_definition
      [("opened_c_def", ``opened_c = T``),
       ("opened_a_def", ``opened_a (x:num) = T``),
       ("opened_d_def", ``opened_d (x:num) = T``),
       ("opened_p_def", ``opened_p (x:num # num) = T``),
       ("opened_f_def", ``opened_f (x:num -> num) = T``),
       ("opened_r_def", ``opened_r (x:num) (y:num) = T``),
       ("opened_t_def", ``opened_t (x:num) (y:num) (z:num) = T``),
       ("opened_v_def",
        ``opened_v (x:num) (y:num) (z:num) (u:num) (v:num) = T``),
       ("opened_first_def", ``opened_first = T``),
       ("opened_idle_def", ``opened_idle = T``),
       ("opened_need_def", ``opened_need = T``),
       ("opened_middle_def", ``opened_middle = T``),
       ("opened_wrong_def", ``opened_wrong = T``),
       ("opened_loop_def", ``opened_loop (n:num) = T``)]
  fun rule statement =
    Tactical.prove (statement, Rewrite.REWRITE_TAC definitions)
  fun paired statement =
    Tactical.prove
      (statement,
       simpLib.SIMP_TAC boolSimps.bool_ss
         [pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF, pairTheory.FST,
          pairTheory.SND])
  fun views statement = directions (rule statement)
  val of_index = views ``!z. opened_a z <=> !w. opened_r z w``
  val rules =
    [views ``!z. opened_a z <=> !w. opened_d w``,
     views ``!z. opened_a z <=> !w. opened_r w z``,
     of_index,
     views ``!z. opened_a z <=> !w v. opened_t w v z``,
     views ``!z. opened_a z <=> !p. opened_p p``,
     views ``!z. opened_a z <=> !f. opened_f f``]
  val universals =
    [``!w. opened_d w``, ``!w. opened_r w a``, ``!w. opened_r a w``,
     ``!w v. opened_t w v a``, ``!p. opened_p p``, ``!f. opened_f f``]
  val searches =
    [("FAST_TAC", classicalLib.FAST_TAC), ("SLOW_TAC", classicalLib.SLOW_TAC),
     ("BEST_TAC", classicalLib.BEST_TAC),
     ("DEEPEN_TAC", classicalLib.DEEPEN_TAC)]
  val fact = ``opened_a a``
  val holds = ``opened_q : bool``
  val of_constant = reversible_intro (views ``opened_c <=> !w. opened_d w``)
in
val _ =
  test
    ("a contracted or shadowed binder does not disguise a self application",
     fn () =>
       let
         fun guarded th =
           not (Option.isSome (#opened (clasetRules.ext_info
             {kind = clasetRules.Intro, safe = false, prio = NONE} th)))
         val contract = Conv.CONV_RULE
           (Conv.DEPTH_CONV (Conv.RAND_CONV Drule.ETA_CONV))
         val shadowed = rule
           ``!x. (!y. opened_a y ==> !y. opened_r x y) ==> !y. opened_r x y``
         val two = rule
           ``(opened_c ==> !x y. opened_r x y) ==> !x y. opened_r x y``
         val useful = contract (rule ``opened_c ==> !x y. opened_r x y``)
       in
         List.all guarded [shadowed, contract shadowed, two, contract two]
         andalso closes_in_time (classicalLib.FAST_TAC [clasetLib.Intro useful])
           ([``opened_c``], ``!x y. opened_r x y``)
       end)

val _ =
  test
    ("a cited existential premise need not wait for a growing rule",
     fn () =>
       let
         val facts = [rule ``!n. opened_a n ==> opened_a (SUC n)``,
                      rule ``(?n. opened_a n) ==> opened_c``]
       in
         closes_in_time (classicalLib.FAST_TAC facts)
           ([], ``opened_a 5 ==> opened_c``)
       end)

val _ =
  test
    ("a disjunct can be a universal with a pointwise introduction",
     fn () =>
       let val intro = clasetLib.Intro (rule ``opened_a z ==> opened_d w``)
       in
         List.all
           (fn tac => closes_in_time (tac [intro])
              ([``opened_a a``], ``p \/ (!w. opened_d w)``))
           [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
            classicalLib.BEST_TAC, classicalLib.DEEPEN_TAC]
       end)

val _ =
  test
    ("FAST_TAC opens an eta-contracted universal conclusion",
     fn () =>
       let
         val intro = Conv.CONV_RULE
           (Conv.BINDER_CONV (Conv.RAND_CONV (Conv.RAND_CONV Drule.ETA_CONV)))
           (rule ``!z. opened_a z ==> !w. opened_r z w``)
       in
         closes_in_time (classicalLib.FAST_TAC [clasetLib.Intro intro])
           ([fact], ``!w. opened_r a w``)
       end)

val _ =
  List.app
    (fn (name, tactic) =>
      (test
         (name ^ " applies a rule that concludes a universal to one",
          fn () =>
            ListPair.allEq
              (fn (th, universal) =>
                List.all
                  (fn declared =>
                    List.all (closes_in_time (tactic declared))
                      [([fact], universal),
                       ([fact, holds], boolSyntax.mk_conj (holds, universal)),
                       ([fact, holds], boolSyntax.mk_conj (universal, holds))])
                  [[clasetLib.Intro (fst th)], reversible_intro th])
              (rules, universals));
       test
         (name ^ " applies an induction rule given as an introduction",
          fn () =>
            closes_in_time (tactic [clasetLib.Intro numTheory.INDUCTION])
              ([``opened_h 0 : bool``,
                ``!n. opened_h n ==> opened_h (SUC n)``, holds],
               boolSyntax.mk_conj (holds, ``!n. opened_h (n:num) : bool``))
            andalso
            closes_in_time (tactic [clasetLib.Intro numTheory.INDUCTION])
              ([``!m. opened_r m 0``,
                ``!m n. opened_r m n ==> opened_r m (SUC n)``, holds],
               boolSyntax.mk_conj (holds, ``!m n. opened_r m n``))
            andalso
            closes_in_time
              (tactic [clasetLib.SIntro arithmeticTheory.COMPLETE_INDUCTION])
              ([``opened_h 0 : bool``,
                ``!n. opened_h n ==> opened_h (SUC n)``,
                ``!n:num. (!m. m < n ==> opened_h m) ==> opened_h n``, holds],
               boolSyntax.mk_conj (holds, ``!n. opened_h (n:num) : bool``)));
       test
         (name ^ " applies such a rule beside facts that do not help",
          fn () =>
            closes_in_time
              (tactic
                 [clasetLib.Intro
                    (rule ``!z. opened_a z ==> !w. opened_d w``)])
              ([``!x:num y. opened_r x y``, ``!x:num. opened_h x : bool``,
                ``!x:num y z. opened_t x y z``,
                ``!x:num y z u v. opened_v x y z u v``,
                ``!x. opened_a x``],
               ``!w. opened_d w``));
       test
         (name ^ " applies such a rule to what a step introduces or splits",
          fn () =>
            List.all
              (fn fact =>
                closes_in_time
                  (tactic
                     [clasetLib.Intro
                        (rule ``!z. opened_a z ==> !w. opened_d w``)])
                  ([``p ==> q:bool``, fact], ``!w. opened_d w``))
              [``!x:num. ?y. opened_a y``,
               ``!x. opened_a (SUC x) \/ opened_a (x + x)``]);
       test
         (name ^ " gives up on such a rule that asks for its own conclusion",
          fn () =>
            let
              fun gives_up (again, universal) =
                autoTestTimeout.apply (Time.fromSeconds 20)
                  (fn () =>
                    not (isSome (total
                      (test_valid (tactic [clasetLib.Intro again]))
                      ([holds], boolSyntax.mk_conj (holds, universal))))) ()
                handle autoTestTimeout.TIMEOUT _ => false
            in
              List.all gives_up
                [(rule ``!z. (?w. opened_r w z) ==> !v. opened_r z v``,
                  ``!v. opened_r a v``),
                 (rule ``!z. (!w. opened_r w z) ==> !v. opened_r z v``,
                  ``!u v. opened_r u v``),
                 (paired ``(!x y. q (x, y)) ==> !p:num # num. q p``,
                  ``!p. opened_p p``),
                 (rule ``(!x. opened_c ==> q x) ==> !x:num. q x``,
                  ``!w. opened_d w``),
                 (rule ``(!x. q x /\ opened_c) ==> !x:num. q x``,
                  ``!w. opened_d w``),
                 (paired ``(!p. UNCURRY r p) ==> !x:num y:num. r x y``,
                  ``!w v. opened_r w v``),
                 (paired ``(!p. r (FST p) (SND p)) ==> !x:num y:num. r x y``,
                  ``!w v. opened_r w v``)]
            end);
       test
         (name ^ " takes back a safe rule whose premise is out of reach",
          fn () =>
            List.all
              (fn (rules, goal) => closes_in_time (tactic rules) goal)
              [(of_constant @ [clasetLib.Intro (rule ``!x. opened_d x``)],
                ([], ``!w. opened_d w``)),
               (of_constant,
                ([``!x. opened_a x ==> opened_d x``, ``!x. opened_a x``],
                 ``!w. opened_d w``)),
               (reversible_intro of_index,
                ([``!x y. opened_r x y``], ``!w. opened_r a w``)),
               (of_constant @ [clasetLib.SIntro numTheory.INDUCTION],
                ([``opened_d 0``, ``!n. opened_d n ==> opened_d (SUC n)``],
                 ``!w. opened_d w``))])))
    searches

(* The hypothesis of an induction, once used, leaves the goal as it was
   before the induction. *)
val _ =
  test
    ("FAST_TAC gives up on a complete induction that does not help",
     fn () =>
       let
         val step = ``!m n. opened_r m n ==> opened_r m (SUC n)``
         val goal = ([step, ``!m. opened_r m 0``], ``!m n. opened_r m n``)
       in
         autoTestTimeout.apply (Time.fromSeconds 20)
           (fn () =>
             not (isSome (total
               (test_valid
                  (classicalLib.FAST_TAC
                     [clasetLib.SIntro arithmeticTheory.COMPLETE_INDUCTION]))
               goal))) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* The rule was tried at every point in every order of the steps that take
   the assumptions apart, ten times as often with each variable, and the
   call took 500000 inferences.  It takes 140000. *)
val _ =
  test
    ("FAST_TAC does not repeat such a rule in every order of other steps",
     fn () =>
       let
         val goal =
           ([``!y z u. opened_v a y z u 0``,
             ``!y z u v. opened_v a y z u v ==> opened_v a y z u (SUC v)``],
            ``!y z u v. opened_v a y z u v``)
         val _ = Count.counting_thms true
         val _ = Count.reset_thm_count ()
         val failed =
           tactic_fails
             (classicalLib.FAST_TAC
                [clasetLib.Intro arithmeticTheory.COMPLETE_INDUCTION]) goal
         val total = #total (Count.thm_count ())
         val _ = Count.counting_thms false
       in
         failed andalso total < 280000
       end)

(* The step from [opened_first] to what the rule needs comes before or after
   the rule, and before or after an idle step and one that a loop follows.
   A safe rule may ask for something else to prove the rule's premise. *)
local
  fun orders [] = [[]]
    | orders xs =
        List.concat
          (Lib.mapi
             (fn i => fn x =>
                map (Lib.cons x) (orders (List.take (xs, i) @
                                          List.drop (xs, i + 1))))
             xs)
  fun dest statement = clasetLib.Dest (rule statement)
  val idle = dest ``opened_first ==> opened_idle``
  val need = dest ``opened_first ==> opened_need``
  val looping = dest ``opened_first ==> opened_loop 0``
  val loop = dest ``!n. opened_loop n ==> opened_loop (SUC n)``
  fun proves_in_all_orders tactic (steps, others) =
    List.all
      (fn steps =>
        closes_in_time (tactic (steps @ others))
          ([``opened_first``], ``!w. opened_d w``))
      (orders steps)
  fun either_way (steps, others, th) =
    [(steps, others @ [clasetLib.Intro (fst th)]),
     (steps, others @ reversible_intro th)]
  val from_need = views ``opened_need <=> !w. opened_d w``
  val from_middle = views ``opened_middle <=> !w. opened_d w``
  val safe = reversible_intro (views ``opened_wrong <=> opened_middle``)
in
val _ =
  List.app
    (fn (name, tactic) =>
      let
        fun proves cases =
          List.all (proves_in_all_orders tactic)
            (List.concat (map either_way cases))
      in
        test
          (name ^ " applies such a rule after the steps to its premise",
           fn () =>
             proves
               [([idle, need, looping], [loop], from_need),
                ([idle, need, looping],
                 [loop, clasetLib.Intro (rule ``opened_need ==>
                                                opened_middle``)],
                 from_middle),
                ([idle, need, looping],
                 [loop, dest ``opened_need ==> opened_middle``],
                 from_middle)]);
        test
          (name ^ " applies such a rule after an elimination for the goal",
           fn () =>
             List.all (proves_in_all_orders tactic)
               [([clasetLib.Intro (fst from_need), idle,
                  clasetLib.Elim
                    (rule ``opened_first ==> (opened_need ==> opened_d w) ==>
                            opened_d w``)], [])]);
        test
          (name ^ " applies such a rule before a safe one at its premise",
           fn () =>
             proves
               [([idle, need],
                 safe @ [dest ``opened_need ==> opened_middle``], from_middle),
                ([idle, need],
                 safe @ [dest ``opened_need ==> opened_middle``],
                 views ``opened_middle \/ opened_c <=> !w. opened_d w``),
                ([idle, need],
                 reversible_intro (views ``opened_wrong <=> opened_a x``) @
                 [dest ``opened_need ==> !x. opened_a x``],
                 views ``(!x. opened_a x) <=> !w. opened_d w``),
                ([idle, dest ``opened_first ==> !p. opened_p p``],
                 reversible_intro (views ``opened_wrong <=> opened_p (x, y)``),
                 views ``(!p. opened_p p) <=> !w. opened_d w``)])
      end)
    [("FAST_TAC", classicalLib.FAST_TAC), ("SLOW_TAC", classicalLib.SLOW_TAC)]
end

(* Both rules are reversible.  Each round leaves the same open goal,
   with a fresh parameter in place of the previous one. *)
local
  val mutual =
    map rule [``(!w. opened_a w) ==> !v. opened_d v``,
              ``(!w. opened_d w) ==> !v. opened_a v``]
  val universal = ``!v. opened_a v``
  val holds = ``opened_c``
  val safe = classicalLib.SAFE_TAC (map clasetLib.SIntro mutual)
  val depth =
    NTactical.DETERM
      (classicalLib.CS_DEPTH_SOLVE_TAC {dup = false} 2
         (add_sintros (ListPair.zip (["to_d", "to_a"], mutual))
            (clasetLib.the_claset ())))
  fun within check =
    autoTestTimeout.preempt (Time.fromSeconds 3) check ()
    handle autoTestTimeout.TIMEOUT _ => false
in
val _ =
  test
    ("SAFE_TAC stops at the repeated goal and finishes its siblings",
     fn () => within (fn () =>
       let
         fun residues w = #1 (test_valid safe ([holds], w))
       in
         same_goals (residues (boolSyntax.mk_conj (universal, holds)))
                    [([holds], ``$! opened_a``)] andalso
         (case residues universal of
              [(asl, w)] =>
                let val v = rand w
                in
                  is_var v andalso
                  boolSyntax.goal_eq (asl, boolSyntax.mk_forall (v, w))
                                     ([holds], universal)
                end
            | _ => false)
       end))

val _ =
  test
    ("best-first search exhausts repeated universal introductions",
     fn () => within (fn () =>
       tactic_fails (classicalLib.FIRST_BEST_TAC (map clasetLib.SIntro mutual))
         ([], universal)))

val _ =
  test
    ("clarification and safe closing stop at a repeated premise",
     fn () => within (fn () =>
       let
         val cs = add_sintros
           [("to_d", rule ``!x. opened_a x ==> opened_d x``),
            ("to_a", rule ``!x. opened_d x ==> opened_a x``)]
           (clasetLib.the_claset ())
         val close = classicalLib.CS_SAFE_CLOSE_TAC ignore cs Tactical.ALL_TAC
         val clarify = NTactical.DETERM (classicalLib.CS_CLARIFY_TAC cs)
       in
         same_goals (#1 (test_valid clarify ([], ``T ==> opened_a x``)))
                    [([boolSyntax.T], ``opened_a x``)] andalso
         same_goals (#1 (test_valid close ([], ``opened_a x /\ p``)))
                    [([], ``opened_a x``), ([], ``p:bool``)]
       end))

val _ =
  test
    ("bounded depth backtracks at a repeated open goal",
     fn () => within (fn () =>
       tactic_fails depth ([holds], universal) andalso
       List.all (fn tac => null (#1 (test_valid tac
         ([``!x. opened_d x``], universal)))) [safe, depth]))
end

(* What is left of the universal is as safe a goal for the rule. *)
val _ =
  test
    ("SAFE_TAC applies a safe rule that concludes a universal to one",
     fn () =>
       closes_in_time
         (classicalLib.SAFE_TAC (reversible_intro of_index))
         ([fact, holds],
          boolSyntax.mk_conj (holds, ``!w. opened_r a w``)))

val _ =
  test
    ("SAFE_TAC prefers such a rule where assumptions close its premises",
     fn () =>
       closes_in_time
         (classicalLib.SAFE_TAC
            (of_constant @
             reversible_intro (views ``!x. opened_a x <=> opened_d x``)))
         ([``opened_c``, holds],
          boolSyntax.mk_conj (holds, ``!w. opened_d w``)))
end

(* The two atoms are equivalent, so replacing pack_A by pack_Q is
   invertible too. The first inverse split can make a new proof possible. *)
local
  val _ = new_constant ("pack_Q", ``:bool``)
  val _ = new_constant ("pack_X", ``:bool``)
  val def = new_definition ("pack_A_def", ``pack_A = pack_Q``)
  val a = ``pack_A``
  val q = ``pack_Q``
  val p = ``pack_A /\ pack_A``
  val d = ``pack_A \/ pack_A``
  val x = ``pack_X``
  fun rule t = Tactical.prove (t, Rewrite.REWRITE_TAC [def])
  val use_a = rule ``pack_A ==> pack_Q``
  val dup = rule ``pack_A ==> pack_A /\ pack_A``
  val either = rule ``pack_A ==> pack_A \/ pack_A``
  fun add kind n name th = clasetLib.add_rule
    {kind = kind, safe = true, prio = SOME n} (name, th)
  val dest = add clasetRules.Dest
  val elim = add clasetRules.Elim
  fun safe cs = NTactical.DETERM (classicalLib.CS_SAFE_TAC cs)
  val or_cs = clasetLib.empty_cs
    |> dest 1 "pack" either
    |> elim 2 "split" boolTheory.OR_ELIM_THM
in
val _ = test
  ("a second conjunction pack can meet the remaining copy",
   fn () =>
     let
       val local_use = DISCH a (MP use_a (CONJUNCT1 (ASSUME p)))
       val cs = clasetLib.the_claset_of (Context.snapshot ())
         |> dest 0 "pack" dup
         |> elim 1 "joint" local_use
     in closes_in_time (safe cs) ([a], q) end)
val _ = test
  ("inert packing leaves the useful safe elimination available",
   fn () => List.all (fn pack =>
     let val rules = [clasetLib.SDest use_a, clasetLib.SDest pack]
     in
       closes_in_time (classicalLib.SAFE_TAC rules) ([a], q) andalso
       closes_in_time (classicalLib.FAST_TAC rules) ([a], q)
     end) [dup, either])
val _ = test
  ("duplicate disjunction keeps both ordinary residues at the cut",
   fn () =>
     let
       fun both asl expected =
         boolSyntax.goals_eq (#1 (test_valid (safe or_cs) (asl, q)))
           [(expected, q), (expected, q)]
     in both [a] [a] andalso both [x,a] [d,x] end)
end

(* An unknown one goal applies to arguments, [?P od_b |- F], is settled by
   a guess there and by a proof in a sibling, [od_r ?P].  Each goal below
   leaves such a pair, the applied unknown a negated conjunct, under a
   disjunction, an implication, an equation, an argument or a quantifier,
   with one argument or two, and in either order; [od_rule] leaves it as
   two premises. *)
val _ = new_constant ("od_q", ``:num -> bool``)
val _ = new_constant ("od_f", ``:num -> num``)
val _ = new_constant ("od_g", ``:num -> num``)
val _ = new_constant ("od_s", ``:num -> num -> bool``)
val _ = new_constant ("od_r", ``:(num -> bool) -> bool``)
val _ = new_constant ("od_r2", ``:(num -> num -> bool) -> bool``)
val _ = new_constant ("od_r3", ``:(num -> num) -> bool``)
val _ = new_constant ("od_b", ``:num``)
val od_K_def = new_definition ("od_K_def", ``od_K = T``)
val od_rule =
  Tactical.prove
    (``!P. od_r P /\ ~P od_b ==> od_K``, Rewrite.REWRITE_TAC [od_K_def])

val guessed_goals : (string * thm list * Abbrev.goal) list =
  let
    val predicate = ``od_r (\z. od_q (od_f z))``
    val refuted = ``~od_q (od_f od_b)``
    val function = ``od_r3 (\z. od_f (od_g z))``
    val asl = [predicate, refuted]
  in
    [("negated", [], (asl, ``?P. od_r P /\ ~P od_b``)),
     ("negated first", [], (asl, ``?P. ~P od_b /\ od_r P``)),
     ("in a disjunction", [], (asl, ``?P. od_r P /\ (~P od_b \/ od_K)``)),
     ("in an implication", [], (asl, ``?P. od_r P /\ (P od_b ==> od_K)``)),
     ("two arguments", [],
      ([``od_r2 (\y z. od_s (od_f y) z)``, ``~od_s (od_f od_b) od_b``],
       ``?P. od_r2 P /\ ~P od_b od_b``)),
     ("under an equation", [],
      ([function, ``~(od_f (od_g od_b) = od_b)``],
       ``?h. od_r3 h /\ ~(h od_b = od_b)``)),
     ("in an argument", [],
      ([function, ``~od_q (od_f (od_g od_b))``],
       ``?h. od_r3 h /\ ~od_q (h od_b)``)),
     ("under a quantifier", [],
      ([predicate, ``!x. ~od_q (od_f x)``], ``?P. od_r P /\ !x. ~P x``)),
     ("in a cited rule's premise", [od_rule], (asl, ``od_K``))]
  end

val _ =
  List.app
    (fn (name, theorems, goal) =>
       test
         ("the goal that settles an applied unknown comes before the one \
          \that guesses it: " ^ name,
          fn () =>
            List.all (fn tactic => closes_in_time (tactic theorems) goal)
              [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
               classicalLib.DEEPEN_TAC]))
    guessed_goals

val _ =
  test
    ("a pair chosen to match a successor replays as a sum",
     fn () =>
       let
         val positive = Thm.SPEC ``1n`` prim_recTheory.LESS_0
         val goal = ``?p. 0n < UNCURRY $+ p``
         fun closes rules asl =
           closes_in_time (classicalLib.BEST_TAC rules) (asl, goal)
       in
         closes [] [Thm.concl positive] andalso
         closes [clasetLib.Intro positive] []
       end)

val _ =
  test
    ("a membership can expose a pair chosen to match a rule or assumption",
     fn () =>
       let
         val positive = Thm.SPEC ``1n`` prim_recTheory.LESS_0
         val goal = ``?p. p IN UNCURRY (\a b. 0n < a + b)``
         val best = classicalLib.BEST_TAC
         fun from_fact fact target = closes_in_time (best []) ([fact], target)
       in
         closes_in_time (best [clasetLib.Intro positive]) ([], goal) andalso
         from_fact (Thm.concl positive) goal andalso
         from_fact ``R (x:num) (y:num):bool``
           ``?p. p IN UNCURRY (R:num->num->bool)`` andalso
         from_fact ``R 42n 42n T:bool``
           ``?p. p IN UNCURRY (\a b. (R:num->num->bool->bool) a a b)`` andalso
         from_fact ``R T 15n 15n:bool``
           ``?p. p IN UNCURRY (\a b. (R:bool->num->num->bool) b a a)``
       end)

(* The safe step that reduces a pair, [UNCURRY f (a, b)] to [f a b], may
   leave a redex of another kind, and its validation takes the theorems of
   the goals it returns as they stand. *)
val _ =
  List.app
    (fn (name, tactic) =>
      test
        (name ^ " is valid where reducing a pair leaves a redex",
         fn () =>
           List.all (isSome o total (test_valid (tactic [])))
             [([``!x y. (R : 'a -> 'b -> bool) x y``], ``!z. UNCURRY R z``),
              ([], ``UNCURRY (\x y w. (R : 'b -> 'a -> 'a # 'b -> bool) y x w)
                       (a, b) (a, b)``),
              ([``UNCURRY (\x y w. (R : 'b -> 'a -> 'a # 'b -> bool) y x w)
                    (a, b) (a, b)``], ``Q : bool``)]))
    [("SAFE_TAC", classicalLib.SAFE_TAC),
     ("CLARIFY_TAC", classicalLib.CLARIFY_TAC)]

(* A rule stated about [UNCURRY f z] is meant for the goal the user wrote,
   [UNCURRY f (a, b)], though the search reduces that to [f a b] before it
   tries a rule. *)
val unc_A_def = new_definition ("unc_A_def", ``unc_A (x : 'a) = (x = x)``)
val unc_P_def = new_definition ("unc_P_def", ``unc_P (x : 'a) = (x = x)``)
val unc_R_def =
  new_definition ("unc_R_def", ``unc_R (x : 'a) (y : 'b) = (x = x)``)
val unc_holds_def =
  new_definition
    ("unc_holds_def",
     ``unc_holds (r : 'a -> 'b -> bool) z = UNCURRY r z``)
fun unc_rule tm =
  Tactical.prove
    (tm,
     Rewrite.REWRITE_TAC
       [unc_A_def, unc_P_def, unc_R_def, unc_holds_def, pairTheory.UNCURRY])
val (unc_intro, unc_dest) =
  directions
    (unc_rule ``!z. unc_P z <=> unc_A (UNCURRY (f : 'a -> 'b -> 'c) z)``)
val unc_head =
  unc_rule ``!z. unc_P z ==> UNCURRY (unc_R : 'a -> 'b -> bool) z``
val unc_any_head =
  directions
    (unc_rule ``!r z. unc_holds r z <=> UNCURRY (r : 'a -> 'b -> bool) z``)
val unc_exists =
  unc_rule ``!z. unc_P z ==>
                 ?w : 'd. unc_R w (UNCURRY (f : 'a -> 'b -> 'c) z)``
val unc_goals =
  let
    val pair = ``unc_P (a : 'a, b : 'b)``
    val atom = ``unc_A (UNCURRY (f : 'a -> 'b -> 'c) (a, b))``
  in
    [("an introduction", [clasetLib.Intro unc_intro], ([pair], atom)),
     ("a safe introduction", reversible_intro (unc_intro, unc_dest),
      ([pair], atom)),
     ("a destruction", [clasetLib.Dest unc_dest], ([atom], pair)),
     ("a safe destruction",
      [clasetLib.SDest unc_dest, clasetLib.Intro unc_intro], ([atom], pair)),
     ("an introduction, at a pair variable", [clasetLib.Intro unc_intro],
      ([``unc_P (q : 'a # 'b)``],
       ``unc_A (UNCURRY (f : 'a -> 'b -> 'c) q)``)),
     ("an introduction of a relation", [clasetLib.Intro unc_head],
      ([pair], ``UNCURRY (unc_R : 'a -> 'b -> bool) (a, b)``)),
     ("an introduction of any relation", [clasetLib.Intro (fst unc_any_head)],
      ([``unc_holds (r : 'a -> 'b -> bool) (a, b)``],
       ``UNCURRY (r : 'a -> 'b -> bool) (a, b)``)),
     ("a safe introduction of any relation", reversible_intro unc_any_head,
      ([``unc_holds (r : 'a -> 'b -> bool) (a, b)``],
       ``UNCURRY (r : 'a -> 'b -> bool) (a, b)``)),
     ("an introduction, below a quantifier", [clasetLib.Intro unc_exists],
      ([pair],
       ``?w : 'd. unc_R w (UNCURRY (f : 'a -> 'b -> 'c) (a, b))``))]
  end
val _ =
  List.app
    (fn (kind, rules, goal) =>
      test
        ("FAST_TAC meets a reduced pair as it was written: " ^ kind,
         fn () => closes_in_time (classicalLib.FAST_TAC rules) goal))
    unc_goals

(* A rule about a tupled abstraction, which the safe steps would take apart
   once the pair is reduced: the rule meets the goal as it was written. *)
val _ =
  let
    val pair = ``unc_P (a : 'a, b : 'b)``
    val conj =
      ``\(x, y). unc_R (y : 'b) (x : 'a) /\ unc_A x``
    val all = ``\(x, y). !w : 'c. unc_R w (unc_R (x : 'a) (y : 'b))``
    fun intro body = unc_rule ``!z. unc_P z ==> ^body z``
    fun dest body = unc_rule ``!z. ^body z ==> unc_P z``
    fun elim body =
      unc_rule ``!z. ^body z ==> (unc_P z ==> r) ==> r``
    fun at body = mk_comb (body, ``(a : 'a, b : 'b)``)
    val unc_sub =
      let
        val sub =
          new_definition
            ("unc_sub_def",
             ``unc_sub (r : 'a -> 'b -> bool) s =
               !x y. r x y ==> s x y``)
      in
        Tactical.prove
          (``unc_sub (r : 'a -> 'b -> bool) s /\ r x y ==> s x y``,
           Tactical.THEN
             (Rewrite.REWRITE_TAC [sub],
              Tactical.THEN
                (Tactical.REPEAT Tactic.STRIP_TAC, Tactic.RES_TAC)))
      end
    (* Keep the variable head and the undetermined relation, but take
       both cases: the conclusion implies both premises for every r. *)
    val by_cases =
      Tactical.prove
        (``((r : 'a -> 'b -> bool) x y ==> s x y) /\
           (~r x y ==> s x y) ==> s x y``,
         Tactical.THEN
           (Tactic.ASM_CASES_TAC ``(r : 'a -> 'b -> bool) x y``,
            Rewrite.ASM_REWRITE_TAC []))
    (* The rule names no abstraction, but an unknown relation. *)
    fun about_any_relation (kind, relation) =
      let
        val written = ``UNCURRY ^relation (a, b)``
        val held = ``unc_holds ^relation (a, b)``
        fun rules_at (place, pair) =
          let
            val atom = ``UNCURRY (r : 'a -> 'b -> bool) ^pair``
            val holds = ``unc_holds (r : 'a -> 'b -> bool) ^pair``
            val (intro, dest) = directions (unc_rule ``^holds <=> ^atom``)
            val elim =
              Tactical.prove
                (``^atom ==> (^holds ==> q) ==> q``,
                 Tactical.EVERY
                   [Tactical.REPEAT Tactic.STRIP_TAC,
                    Tactical.FIRST_ASSUM Tactic.MATCH_MP_TAC,
                    Rewrite.ASM_REWRITE_TAC [unc_holds_def]])
          in
            map (fn (name, rules, goal) =>
                   (name ^ " of any relation at " ^ place ^ ", " ^ kind,
                    rules, goal))
              [("an introduction", [clasetLib.Intro intro], ([held], written)),
               ("a safe introduction", reversible_intro (intro, dest),
                ([held], written)),
               ("a destruction", [clasetLib.Dest dest], ([written], held)),
               ("an elimination", [clasetLib.Elim elim], ([written], held))]
          end
      in
        List.concat
          (map rules_at
             [("a variable", ``z : 'a # 'b``),
              ("a pair", ``(x : 'a, y : 'b)``)])
      end
    val goals =
      [("an introduction of a conjunction", [clasetLib.Intro (intro conj)],
        ([pair], at conj)),
       ("an introduction of a quantifier", [clasetLib.Intro (intro all)],
        ([pair], at all)),
       ("a safe introduction of a quantifier",
        reversible_intro (intro all, dest all), ([pair], at all)),
       ("a destruction of a conjunction", [clasetLib.Dest (dest conj)],
        ([at conj], pair)),
       ("an elimination of a conjunction", [clasetLib.Elim (elim conj)],
        ([at conj], pair)),
       ("a negation beside a rule for any relation",
        [clasetLib.Intro
           (unc_rule
              ``unc_holds (r : 'a -> 'b -> bool) z ==> UNCURRY r z``)],
        ([at ``\(x, y). ~unc_R (y : 'b) (x : 'a)``],
         ``~unc_R (b : 'b) (a : 'a)``)),
       ("a negation beside a rule headed by a variable",
        [clasetLib.Intro unc_sub],
        ([``~unc_R (b : 'b) (a : 'a)``],
         at ``\(x, y). ~unc_R (y : 'b) (x : 'a)``)),
       ("a negation beside a safe rule headed by a variable",
        [clasetLib.SIntro by_cases],
        ([``~unc_R (b : 'b) (a : 'a)``],
         at ``\(x, y). ~unc_R (y : 'b) (x : 'a)``)),
       ("no rule for it", [],
        ([``unc_R (b : 'b) (a : 'a)``, ``unc_A (a : 'a)``], at conj)),
       ("a rule that does not close it", [clasetLib.Intro (intro conj)],
        ([``unc_R (b : 'b) (a : 'a)``, ``unc_A (a : 'a)``], at conj))] @
      List.concat (map about_any_relation
        [("a conjunction",
          ``\x y. unc_R (y : 'b) (x : 'a) /\ unc_A x``),
         ("a quantifier",
          ``\x y. !w : 'c. unc_R w (unc_R (x : 'a) (y : 'b))``)])
  in
    List.app
      (fn (name, tactic) =>
        List.app
          (fn (kind, rules, goal) =>
            test
              (name ^ " meets a tupled abstraction before it is taken apart: "
                 ^ kind,
               fn () => closes_in_time (tactic rules) goal))
          goals)
      [("FAST_TAC", classicalLib.FAST_TAC),
       ("BEST_TAC", classicalLib.BEST_TAC),
       ("DEEPEN_TAC", classicalLib.DEEPEN_TAC)]
  end

(* A rule whose premise gives the reduced atom back does not meet the
   written one again. *)
val _ =
  test
    ("FAST_TAC ends where a safe rule gives a reduced pair back",
     fn () =>
       let
         val rule =
           unc_rule
             ``!z. unc_A ((f : 'a -> 'b -> 'c) (FST z) (SND z)) ==>
                   unc_A (UNCURRY f z)``
       in
         autoTestTimeout.apply
           (Time.fromSeconds (Int.toLarge closing_budget_seconds))
           (not o can (test_valid
                         (classicalLib.FAST_TAC [clasetLib.SIntro rule])))
           ([], ``unc_A (UNCURRY (f : 'a -> 'b -> 'c) (a, b))``)
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* [UNCURRY ?f ?z] in the goal, with both unknowns the goal's own, meets
   the atom [R a b] as [?P] does, whichever later premise settles them. *)
val unc_Q_def = new_definition ("unc_Q_def", ``unc_Q (x : 'a) = (x = x)``)
val unc_C_def = new_definition ("unc_C_def", ``unc_C (x : 'a) = (x = x)``)
val _ =
  let
    fun rule tm =
      Tactical.prove (tm, Rewrite.REWRITE_TAC [unc_C_def])
    val relation_after =
      rule ``!(f : 'a -> 'b -> bool) z.
               UNCURRY f z ==> unc_Q f ==> unc_C (c : 'c)``
    val pair_after =
      rule ``!(f : 'a -> 'b -> bool) z.
               UNCURRY f z ==> unc_P z ==> unc_Q f ==> unc_C (c : 'c)``
    val known = ``unc_Q (R : 'a -> 'b -> bool)``
    val atom = ``(R : 'a -> 'b -> bool) a b``
    val pair = ``unc_P (a : 'a, b : 'b)``
    val target = ``unc_C (c : 'c)``
  in
    List.app
      (fn (kind, rules, goal) =>
        test
          ("FAST_TAC meets an atom with an unknown relation of an unknown \
           \pair: " ^ kind,
           fn () => closes_in_time (classicalLib.FAST_TAC rules) goal))
      [("the relation is settled after", [clasetLib.Intro relation_after],
        ([known, atom], target)),
       ("the pair is settled after", [clasetLib.Intro pair_after],
        ([pair, known, atom], target)),
       ("both are bound in the goal", [],
        ([known, atom],
         ``?(f : 'a -> 'b -> bool) z. UNCURRY f z /\ unc_Q f``))]
  end

(* An unknown may be left only in an atom kept as it stood, and a rule on
   that atom then needs its value. *)
val _ =
  test
    ("a kept atom and its unknowns belong to the goal",
     fn () =>
       let
         val (unknown, store) =
           clasetMeta.new_meta {allow = [], ty = bool_ty} clasetMeta.empty
         val node =
           clasetGoal.update_written
             (fn _ => [mk_comb (mk_var ("kept_p", bool_ty --> bool_ty),
                                unknown)])
             {pos = 1, count = 1}
             (create_node
                {goals = [{params = [], asl = [], w = boolSyntax.F}],
                 store = store, level = 0})
         fun with_value value =
           clasetGoal.set_store
             (the_store (clasetMeta.bind (unknown, value) store)) node
       in
         aconv_list (clasetGoal.undetermined_metas node) [unknown] andalso
         clasetGoal.equal
           (with_value boolSyntax.T, with_value boolSyntax.T) andalso
         not (clasetGoal.equal
                (with_value boolSyntax.T, with_value boolSyntax.F))
       end)

(* The second reading of these calls has as many ways to a proof as there
   are facts about [met_P], more than its state is large, and a frontier
   search makes the states of all at once. *)
val met_P_def = new_definition ("met_P_def", ``met_P (x : num) = (x = x)``)
val met_Q_def = new_definition ("met_Q_def", ``met_Q (x : num) = (x = x)``)
val met_C_def = new_definition ("met_C_def", ``met_C (x : num) = (x = x)``)
val _ =
  let
    fun fact tm =
      Tactical.prove
        (tm, Rewrite.REWRITE_TAC [met_P_def, met_Q_def, met_C_def])
    fun known predicate =
      List.tabulate
        (20, fn n =>
           clasetLib.Intro
             (fact (mk_comb (predicate, numSyntax.term_of_int n))))
    val cited =
      fact ``(?x. met_P x) /\ (?x. met_Q x) ==> met_C c`` ::
      known ``met_P`` @ known ``met_Q``
  in
    List.app
      (fn (name, tactic) =>
        test
          (name ^ " goes on past the solved states of a second reading",
           fn () => closes_in_time (tactic cited) ([], ``met_C c``)))
      [("BEST_TAC", classicalLib.BEST_TAC),
       ("SLOW_BEST_TAC", classicalLib.SLOW_BEST_TAC),
       ("FIRST_BEST_TAC", classicalLib.FIRST_BEST_TAC),
       ("ASTAR_TAC", classicalLib.ASTAR_TAC),
       ("SLOW_ASTAR_TAC", classicalLib.SLOW_ASTAR_TAC)]
  end

(* The antisymmetry instance leaves [x = y], which rewrites nothing while
   it holds unknowns; the goals beside it settle them. *)
val _ =
  test
    ("FAST_TAC and SLOW_TAC go on beside a goal that has no step yet",
     fn () =>
       let
         val goal =
           ([], ``(!x y. stuck_r x y \/ stuck_r y x) /\
                  (!x y. stuck_s x y /\ stuck_s y x ==> (x = y)) /\
                  (!x y. stuck_r x y ==> stuck_s x y) ==>
                  !x:'a y. stuck_s x y ==> stuck_r x y``)
       in
         closes_in_time (classicalLib.FAST_TAC []) goal andalso
         closes_in_time (classicalLib.SLOW_TAC []) goal
       end)

(* Meeting FST p with FST (k u) can set p to k u, which fails at
   the next argument. The first conjunct will instead choose a pair
   with the required first component. *)
val _ =
  let
    val pick = new_definition ("pick_pair_def",
      ``pick_pair (n:num) (p:num # num) = T``)
    val next = Tactical.prove
      (``!n p. pick_pair n p ==> pick_pair (SUC n) p``,
       Rewrite.REWRITE_TAC [pick])
    val rel = new_definition ("pair_rel_def",
      ``pair_rel (p:num # num) x q = (x = FST p /\ p = q)``)
    val reader = Tactical.prove
      (``!p. pair_rel p (FST p) p``, Rewrite.REWRITE_TAC [rel])
    val index = funpow 32 numSyntax.mk_suc ``0n``
    val first = ``FST (k (u:num):num # num)``
    val pair = ``(^first, b:num)``
    val goal =
      ([``pick_pair 0 ^pair``, ``R ^first ^pair : bool``],
       ``?p. pick_pair ^index p /\ R (FST p) p``)
  in
    test ("a projection waits for a shared pair chosen by another goal",
      fn () => List.all (fn tactic =>
        closes_in_time (tactic [clasetLib.Intro next]) goal)
        [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]);
    test ("a later argument fixes the pair read by a rule",
      fn () => List.all (fn tactic =>
        closes_in_time (tactic (map clasetLib.Intro [next, reader]))
          ([``pick_pair 0 ^pair``],
           ``?p. pick_pair ^index p /\ pair_rel p ^first ^pair``))
        [classicalLib.FAST_TAC, classicalLib.SLOW_TAC])
  end

val _ =
  let
    val graph = new_definition ("pair_graph_def",
      ``pair_graph (x:num) (p:num # num) = (FST p = x)``)
    val rule = Tactical.prove
      (``!p. pair_graph (FST p) p``, Rewrite.REWRITE_TAC [graph])
    val q = ``f 0n:num # num``
    val distractor = ``pair_graph (FST ^q) (FST ^q, 0)``
    val goal = ([``B (f 1n:num # num):bool``, distractor],
                ``?p. pair_graph (FST p) p /\ B p``)
  in
    test ("a projection match leaves the rule that lets a sibling choose",
      fn () => List.all (fn tactic =>
        closes_in_time (tactic [clasetLib.Intro rule]) goal)
        [classicalLib.BEST_TAC, classicalLib.ASTAR_TAC])
  end

val _ =
  let
    val graph = new_definition ("pair_index_def",
      ``pair_index (x:num) (p:num # num) (n:num) = (FST p = x)``)
    val rule = Tactical.prove
      (``!p n. pair_index (FST p) p n``, Rewrite.REWRITE_TAC [graph])
    val q = ``f 0n:num # num``
    val distractor = ``pair_index (FST ^q) (FST ^q, 0) 0``
    val goal = ([``Q 1n:bool``, distractor],
                ``?p n. pair_index (FST p) p n /\ Q n``)
  in
    test ("matching projections can also choose a shared index",
      fn () => List.all (fn tactic =>
        closes_in_time (tactic [clasetLib.Intro rule]) goal)
        [classicalLib.BEST_TAC, classicalLib.ASTAR_TAC])
  end

(* Each copy of the negative assumption gives the same failed step.
   Their work determines whether the loose proof is tried before the
   competing direct one. Distinguish the proofs by their support. *)
val _ =
  let
    val _ = new_constant ("dp_good", ``:num -> bool``)
    val _ = new_constant ("dp_stuck", ``:num -> num -> bool``)
    val _ = new_constant ("dp_aux", bool)
    val defs =
      [new_definition ("dp_ready_def", ``dp_ready = T``),
       new_definition ("dp_start_def", ``dp_start = T``),
       new_definition ("dp_box_def", ``dp_box (x:bool) = T``)]
    fun intro tm =
      clasetLib.Intro (Tactical.prove (tm, Rewrite.REWRITE_TAC defs))
    val rules = map intro
      [``!(P:num->num->bool). P 0 0 ==> P 0 0``,
       ``dp_ready ==> dp_start``,
       ``dp_aux ==> dp_box (dp_good 0)``,
       ``!b. b ==> dp_box b``,
       ``!(P:num->bool). dp_box (P 0) ==> dp_ready``,
       ``dp_stuck 0 0 ==> dp_ready``]
    fun check n expected =
      let
        val asl = List.tabulate (n, fn _ => ``~dp_stuck 0 0``) @
                  [``dp_aux``, ``dp_good 0``]
      in
        case Tactical.VALID (classicalLib.DEEPEN_TAC rules)
               (asl, ``dp_start``) (Context.snapshot ()) of
            ([],v) => (case hyp (v []) of [h] => aconv h expected | _ => false)
          | _ => false
      end
  in
    test ("DEEPEN finishes repeated failed uses of the same major",
      fn () => fails_within 20000
        (classicalLib.DEEPEN_TAC
          [intro ``!(P:num->num->bool) x y. P x y ==> P x y``])
        ([], ``dp_stuck 0 0``));
    test ("DEEPEN counts repeated failures before a loose step",
      fn () => check 16 ``dp_aux`` andalso check 22 ``dp_good 0``)
  end

(* An introduction or destruction can read an unknown pair where the
   goal has already applied the function, or taken both projections. *)
val _ =
  let
    val _ = new_constant ("read_pair", ``:num -> num -> num``)
    val _ = new_constant ("read_value", ``:num -> bool``)
    val _ = new_constant ("read_both", ``:num -> num -> bool``)
    val at_pair = new_definition ("at_pair_def",
      ``at_pair p = read_value (UNCURRY read_pair p)``)
    val at_parts = new_definition ("at_parts_def",
      ``at_parts (p:num # num) = read_both (FST p) (SND p)``)
    val at_two = new_definition ("at_two_def",
      ``at_two p q = read_both (UNCURRY read_pair p) (UNCURRY read_pair q)``)
    fun rule choose th = choose (Thm.EQ_IMP_RULE (Drule.SPEC_ALL th))
    fun solve arg goal = closes_in_time (classicalLib.DEEPEN_TAC [arg]) goal
  in
    test ("DEEPEN finds an introduction stated with UNCURRY",
      fn () => solve (clasetLib.Intro (rule fst at_pair))
        ([``at_pair (a,b)``], ``?x y. read_value (read_pair x y)``));
    test ("DEEPEN finds a destruction stated with two projections",
      fn () => solve (clasetLib.Dest (rule snd at_parts))
        ([``read_both a b``], ``?x y. at_parts (x,y)``));
    test ("only one of two pair readers need be written out",
      fn () => solve (clasetLib.Intro (rule fst at_two))
        ([``at_two (a,b) q``],
         ``read_both (read_pair a b) (UNCURRY read_pair q)``))
  end

(* The first rule is invertible: its conclusion is equivalent to A 0.
   But choosing that pair for the existential witness can lose a proof. *)
val _ =
  let
    val diag = new_definition ("pair_diag_def", ``pair_diag (n:num) = (n,n)``)
    val rel = new_definition ("pair_test_def",
      ``pair_test (A:num -> bool) x (p:num # num) = (x = FST p /\ A (SND p))``)
    fun rule tm = Tactical.prove
      (tm, Rewrite.REWRITE_TAC [rel, diag, pairTheory.FST, pairTheory.SND])
    val zero = rule
      ``!A. A 0 ==> pair_test A (FST (pair_diag 0)) (FST (pair_diag 0),0)``
    val one = rule
      ``!A. A 1 ==> pair_test A (FST (pair_diag 1)) (pair_diag 1)``
    val rules = [clasetLib.SIntro zero, clasetLib.Intro one]
    val goal = ([``A 1n:bool``], ``?p. pair_test A (FST p) p``)
  in
    test ("a dead projection choice leaves another introduction to try",
      fn () => List.all (fn tactic => closes_in_time (tactic rules) goal)
        [classicalLib.BEST_TAC, classicalLib.ASTAR_TAC,
         classicalLib.FIRST_BEST_TAC])
  end

(* The assumption at the projection determines the whole pair. Leaving
   that conjunct until after the walk lets the wrong base case win. *)
val _ =
  let
    val _ = new_constant ("pair_left", ``:num # num -> num # num``)
    val _ = new_constant ("pair_right", ``:num # num -> num # num``)
    val pick = new_definition ("pair_tree_def",
      ``pair_tree (n:num) (p:num # num) = T``)
    fun rule tm =
      clasetLib.Intro (Tactical.prove (tm, Rewrite.REWRITE_TAC [pick]))
    val rules = map rule
      [``pair_tree 0 (0,0)``,
       ``!n p. pair_tree n p ==> pair_tree (SUC n) (pair_left p)``,
       ``!n p. pair_tree n p ==> pair_tree (SUC n) (pair_right p)``]
    val index = funpow 5 numSyntax.mk_suc ``0n``
    val pair = funpow 5 (fn p => ``pair_left ^p``) ``(0n,0n)``
  in
    test ("BEST takes a pair from a projection before enumerating paths",
      fn () => closes_in_time (classicalLib.BEST_TAC rules)
        ([``pair_tree 0 (1,1)``, ``R (FST ^pair):bool``],
         ``?p. pair_tree ^index p /\ R (FST p)``))
  end

(* The projection lets the assumption settle both unknowns. It makes
   the last goal larger than every state of the binary walk, although
   that goal is now a fact. *)
val _ =
  let
    val _ = new_constant ("go_left", ``:num -> num``)
    val _ = new_constant ("go_right", ``:num -> num``)
    val walk = new_definition ("pair_walk_def",
      ``pair_walk (i:num) a (p:num # num) (x:num) = (a = FST p)``)
    val finish = new_definition ("pair_finish_def",
      ``pair_finish (x:num) y z w = (x = y /\ z = w)``)
    val n = funpow 16 numSyntax.mk_suc ``0n``
    val t = funpow 52 numSyntax.mk_suc ``0n``
    fun rule tm = clasetLib.Intro (Tactical.prove (tm,
      Rewrite.REWRITE_TAC [walk,finish]))
    val rules = map rule
      [``!i a p x. pair_walk i a p (go_left x) ==> pair_walk (SUC i) a p x``,
       ``!i a p x. pair_walk i a p (go_right x) ==> pair_walk (SUC i) a p x``,
       ``pair_finish ^t ^t ^t ^t``]
    val goal = ([``pair_walk ^n 0 (0,0) ^t``],
      ``?p x. pair_walk ^n (FST p) p x /\ pair_finish x x x x``)
  in
    test ("a repeated substitution does not bury a settled sibling",
      fn () => List.all (fn tactic => closes_in_time (tactic rules) goal)
        [classicalLib.ASTAR_TAC, classicalLib.FIRST_BEST_TAC])
  end

val _ =
  let
    fun shared tm = List.all (fn tac => closes_in_time (tac []) ([],tm))
                      [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
  in
    test ("a predicate satisfies three separate requirements",
      fn () => shared
        ``?p. (!x:'a. p x ==> A (f x)) /\ (!y. p y ==> B y) /\
              (!w. p w ==> C w) /\ (!z. B z /\ C z /\ A (f z) ==> p z)``);
    test ("a set combines the requirements on its members",
      fn () => shared
        ``?s. (!x:'a. x IN s ==> A x) /\ (!y. y IN s ==> B y) /\
              (!z. A z /\ B z ==> z IN s)``)
  end

(* No value of [x] gives [stuck_n x] a step, and the goal beside it has
   solutions without end: a search that went on there would not end. *)
val stuck_all_def =
  boolSyntax.new_definition ("stuck_all_def", ``stuck_all (n:num) = T``)
val stuck_all_zero =
  Tactical.prove (``stuck_all 0``, Rewrite.REWRITE_TAC [stuck_all_def])
val stuck_all_suc =
  Tactical.prove
    (``!n. stuck_all n ==> stuck_all (SUC n)``,
     Rewrite.REWRITE_TAC [stuck_all_def])

val _ =
  test
    ("FAST_TAC and SLOW_TAC give up a goal no value of its unknown helps",
     fn () =>
       let
         val rules = map clasetLib.Intro [stuck_all_zero, stuck_all_suc]
         fun gives_up tactic =
           autoTestTimeout.apply (Time.fromSeconds 5)
             (fn () =>
                (ignore
                   (tactic rules ([], ``?x. stuck_n x /\ stuck_all x``)
                      (Context.snapshot ()));
                 false)
                handle HOL_ERR _ => true) ()
           handle autoTestTimeout.TIMEOUT _ => false
       in
         gives_up classicalLib.FAST_TAC andalso
         gives_up classicalLib.SLOW_TAC
       end)

(* The first goal has solutions without end, and no value of the unknown
   gives [stuck_n x] a step, whichever solution comes next. *)
val _ =
  test
    ("BEST_TAC gives up a goal beside one with solutions without end",
     fn () =>
       let
         val rules = map clasetLib.Intro [stuck_all_zero, stuck_all_suc]
         fun gives_up tactic =
           autoTestTimeout.apply (Time.fromSeconds 5)
             (fn () =>
                (ignore
                   (tactic rules ([], ``?x. stuck_all x /\ stuck_n x``)
                      (Context.snapshot ()));
                 false)
                handle HOL_ERR _ => true) ()
           handle autoTestTimeout.TIMEOUT _ => false
       in
         gives_up classicalLib.BEST_TAC andalso
         gives_up classicalLib.SLOW_BEST_TAC
       end)

(* The rules make two terms of each, so 2 to the 14th are as many steps from
   0 as the one that the last goal needs. *)
val _ =
  test
    ("BEST_TAC finds the value that only the last goal determines",
     fn () =>
       let
         val double =
           Tactical.prove
             (``!n. stuck_all n ==> stuck_all (n + n)``,
              Rewrite.REWRITE_TAC [stuck_all_def])
         fun value 0 = ``0``
           | value n =
               let val smaller = value (n - 1)
               in
                 if n mod 3 = 0 then ``^smaller + ^smaller``
                 else ``SUC ^smaller``
               end
         val goal =
           ([``(stuck_n : num -> bool) ^(value 14)``],
            ``?x. stuck_all x /\ stuck_n x``)
         val rules =
           map clasetLib.Intro [stuck_all_zero, stuck_all_suc, double]
       in
         closes_in_time (classicalLib.BEST_TAC rules) goal andalso
         closes_in_time (classicalLib.SLOW_BEST_TAC rules) goal
       end)

val _ =
  let
    val rel = new_definition ("reaches_def",
      ``reaches (x:num) y <=> x = y \/ x = 0``)
    fun rule w = clasetLib.Intro
      (Tactical.prove (w, simpLib.SIMP_TAC boolSimps.bool_ss [rel]))
    val refl = rule ``!x. reaches x x``
    val zero = rule ``!y. reaches 0 y``
    fun closes tactic args w =
      case autoTestTimeout.apply
             (Time.fromSeconds (Int.toLarge closing_budget_seconds))
             (test_valid (tactic args)) ([],w) of
          ([],v) => let val th = v []
                    in null (hyp th) andalso aconv (concl th) w end
        | _ => false
    fun check t =
      closes t [refl] ``?f. !y. reaches (f y) y`` andalso
      closes t [refl] ``?f. !y z:num. reaches (f y z) (g y z)`` andalso
      closes t [refl,zero] ``?f x. reaches (f x) x /\ !y. reaches (f x) y``
    fun sibling t =
      closes t [refl] ``?f x. reaches (f x) x /\ !y. reaches 0 (f y)``
  in
    test ("a reflexive rule can determine a function witness",
          fn () => List.all check
            [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
             classicalLib.BEST_TAC, classicalLib.DEEPEN_TAC]);
    test ("a sibling can still choose a different function",
          fn () => List.all sibling
            [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
             classicalLib.FIRST_BEST_TAC])
  end

val _ =
  test ("an introduction fixes the type of a cited premise",
    fn () =>
      let
        val saved = Context.snapshot ()
        fun run () =
          let
            val laws =
              [new_definition ("reached_def", ``reached = T``),
               new_definition ("leads_def", ``leads (x:'a) = T``),
               new_definition ("starts_def", ``starts (x:'a) = T``)]
            fun fact t = Tactical.prove (t, Rewrite.REWRITE_TAC laws)
            val facts =
              [fact ``!x:'a. leads x ==> reached``,
               clasetLib.Intro (fact ``!x:'a. starts [x] ==> leads x``),
               clasetLib.Intro (fact ``!s:num list. starts s``)]
            val both =
              [fact ``!(x:'a) (y:'b). leads x ==> starts y ==> reached``,
               clasetLib.Intro (fact ``!s:num list. leads s``),
               clasetLib.Intro (fact ``!y:bool. starts y``)]
            val g = ([``starts T ==> p:bool``], ``reached``)
            fun check tac =
              closes_in_time (tac facts) ([], ``reached``) andalso
              case test_valid (tac both) g of
                  ([],v) => null (hyp (v []))
                | _ => false
          in
            List.all check
              [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
               classicalLib.BEST_TAC, classicalLib.DEEPEN_TAC]
          end
      in Portable.finally (fn () => Context.restore saved) run () end)

(* Each unknown of the chain is bound to a term that has the next one
   twice, so the first stands for a term exponential in their number.
   Whether that may have the eigenvariable [z] is asked without writing
   the term out.  Nothing proves [P z]. *)
val _ =
  let
    val definitions =
      [new_definition ("chained_def",
         ``chained (n : num) (x : num) = T``),
       new_definition ("doubled_def", ``doubled (x : num) (y : num) = 0n``),
       new_definition ("shown_def", ``shown (x : num) (y : num) = T``),
       new_definition ("shows_def", ``shows (x : num) = x``)]
    fun rule goal =
      clasetLib.Intro
        (Tactical.prove (goal, Rewrite.REWRITE_TAC definitions))
    val rules =
      [rule ``!x. chained 0 x``,
       rule ``!n x. chained n x ==> chained (SUC n) (doubled x x)``,
       rule ``!x. shown (shows x) x``]
    val length = funpow 26 numSyntax.mk_suc ``0n``
    val goal =
      ([], ``?x. chained ^length x /\
                 ?u : num. !z. ?v w. shown w v /\ (z = v) /\ P z``)
    val limit = if Systeml.ML_SYSNAME = "mosml" then 30.0 else 1.0
    fun fails_soon tactic =
      let val timer = Timer.startCPUTimer ()
      in
        not (Lib.can (test_valid (tactic rules)) goal) andalso
        Time.< (#usr (Timer.checkCPUTimer timer), Time.fromReal limit)
      end
  in
    test
      ("a search does not write out a term that its unknowns share",
       fn () =>
         List.all fails_soon [classicalLib.FAST_TAC, classicalLib.BEST_TAC])
  end

(* The search of the first reading spends its normalizations.  That of the
   second makes as many as there are for it and fails, so that nothing is
   refused; the readings were run again and again after that. *)
val _ =
  test
    ("readings end that have just used up what they may spend",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = NONE, applications = NONE, normalization = SOME 2}
         fun spending count (_ : searchTurns.meter) (_ : Abbrev.goal)
               (_ : Context.t) =
           (searchBudget.charge_many budget searchBudget.Normalization count;
            seq.empty)
         fun readings turns goal ctxt =
           searchTurns.search turns (spending 3) goal ctxt
           handle HOL_ERR _ =>
             searchTurns.search turns (spending 2) goal ctxt
         val limit = if Systeml.ML_SYSNAME = "mosml" then 120 else 10
       in
         autoTestTimeout.apply (Time.fromSeconds limit)
           (fn () =>
             (searchTurns.taking_turns
                {charge = fn _ => (), budget = budget} readings ([], ``T``)
                (Context.snapshot ());
              false)
             handle searchBudget.LimitReached _ => true) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* One expansion fits the work budget. A second account for the
   engine's normalizations does not fund another work charge. *)
val _ =
  test
    ("a refused work charge stops the search without switching accounts",
     fn () =>
       let
         val units = clasetSearch.first_bound
         val cost = {work = units, size = units}
         fun run count =
           let
             val budget = searchBudget.create
               {candidates = NONE, applications = NONE,
                normalization = SOME (count * units)}
             val charge = searchBudget.charge_many budget
                            searchBudget.Normalization
             fun engine (meter : searchTurns.meter) g c =
               let
                 val left = ref NONE
                 fun next () =
                   (#expanding meter cost;
                    case !left of
                        NONE => (left := SOME boolTheory.TRUTH; next ())
                      | SOME th => NTactical.LIFT
                          (Tactic.ACCEPT_TAC (CONJ th boolTheory.TRUTH)) g c)
               in seq.delay next end
             val tac = searchTurns.taking_turns
               {charge = charge, budget = budget}
               (fn turns => searchTurns.search turns engine)
             val w = ``T /\ T``
             val (gs, validate) = test_valid tac ([], w)
           in null gs andalso aconv (concl (validate [])) w end
       in
         run 2 andalso
         ((run 1; false) handle searchBudget.LimitReached
                                 (searchBudget.Normalization,used) =>
           #normalization used = units)
       end)
