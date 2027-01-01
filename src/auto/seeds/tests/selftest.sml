open HolKernel testutils autoSeedTheory simpLib

val _ = intLinarith.instance
val _ = realLinarith.instance
val _ = Theory.new_theory "seedCollectionSelftest"

(* The theorems each collection's fragment rewrites with. *)
fun algebra_rewrites () = frag_rewrites (seedCollections.algebra_ss ())
fun field_rewrites () = frag_rewrites (seedCollections.field_ss ())

fun check (name, predicate) =
  (tprint name;
   if predicate () then OK () else die "failed")

val seed_bottom_up_rule = new_definition
  ("seed_decl_g_def", ``seed_decl_g (p:bool) = p``)

val _ =
  check
    ("bottom-up declarations and retractions rewind with the context",
     fn () =>
       let
         val saved = Context.snapshot ()
         fun run () =
           let
             val name = "seed_bottom_up_context"
             val _ = boolLib.save_thm
               (name ^ "[simp_bottom_up]", seed_bottom_up_rule)
             val declared = Context.snapshot ()
             fun reduces () = aconv
               (boolSyntax.rhs (concl
                 (Conv.QCONV (simpLib.SIMP_CONV (BasicProvers.srw_ss ()) [])
                    ``seed_decl_g p``))) ``p:bool``
             val added = reduces ()
             val _ = clasimpLib.remove_simp_bottom_up name
             val removed = not (reduces ())
             val _ = Context.restore declared
             val restored = reduces ()
           in added andalso removed andalso restored andalso reduces () end
       in Portable.finally (fn () => Context.restore saved) run () end)

val _ =
  check
    ("named seed collections are registered",
     fn () =>
       List.all
         (fn name =>
           List.exists (equal name) (ThmSetData.all_set_types ()) andalso
           ThmAttribute.is_attribute name)
         ["algebra_simps", "field_simps"])

val _ =
  check
    ("seed collections expose usable stateful fragments",
     fn () =>
       not (null (algebra_rewrites ())) andalso
       (ignore (seedCollections.algebra_ss ()); true) andalso
       (ignore (seedCollections.field_ss ()); true))

val expected_seeds =
  ["clasetSeed", "pairAutoSeed", "sumAutoSeed", "optionAutoSeed",
   "listAutoSeed", "pred_setAutoSeed", "arithmeticAutoSeed",
   "finite_mapAutoSeed", "integerAutoSeed", "realAutoSeed",
   "stringAutoSeed", "rich_listAutoSeed", "sortingAutoSeed",
   "relationAutoSeed", "set_relationAutoSeed"]

val _ =
  check
    ("autoSeed umbrella contains every per-theory seed",
     fn () =>
       let val ancestry = Theory.ancestry "autoSeed"
       in List.all (fn name => List.exists (equal name) ancestry)
            expected_seeds
       end)

fun starts_with prefix text =
  size text >= size prefix andalso
  String.substring (text, 0, size prefix) = prefix

fun is_seed name =
  String.isSubstring "AutoSeed$" name orelse
  starts_with "clasetSeed$" name

fun is_typebase name = starts_with "__claset_tyinfo_" name

fun same_decl (left_spec : clasetRules.rulespec, (_, left_thm))
      (right_spec : clasetRules.rulespec, (_, right_thm)) =
  #kind left_spec = #kind right_spec andalso
  #safe left_spec = #safe right_spec andalso
  aconv (concl left_thm) (concl right_thm)

val _ =
  check
    ("seed declarations do not duplicate TypeBase contributions",
     fn () =>
       let
         val rules = clasetLib.rules_of (clasetLib.the_claset ())
         val seeds = List.filter (is_seed o #1 o #2) rules
         val typebase = List.filter (is_typebase o #1 o #2) rules
       in
         not
           (List.exists
             (fn seed => List.exists (same_decl seed) typebase)
             seeds)
       end)

fun rule_names () =
  map (#1 o #2) (clasetLib.rules_of (clasetLib.the_claset ()))

val _ =
  check
    ("loading the autoSeed umbrella twice is delta-idempotent",
     fn () =>
       let
         val rules_before = rule_names ()
         val algebra_before = length (algebra_rewrites ())
         val field_before = length (field_rewrites ())
         val split_before = length (splitLib.split_thms ())
         val _ = Theory.load_complete "autoSeed"
         val _ = Theory.load_complete "autoSeed"
       in
         rules_before = rule_names () andalso
         algebra_before = length (algebra_rewrites ()) andalso
         field_before = length (field_rewrites ()) andalso
         split_before = length (splitLib.split_thms ())
       end)

fun solved tactic goal =
  case Tactical.VALID tactic ([], goal) (Context.snapshot()) of
      ([], validation) => (ignore (validation []); true)
    | _ => false

val _ =
  check
    ("representative pair/list/set/map/string seed views are usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``UNCURRY c p <=> !x y. p = (x,y) ==> c x y``,
          ``LIST_REL R [] ys <=> ys = []``,
          ``start <= finish ==>
            GENLIST (\offset. start + offset) (SUC finish - start) =
            GENLIST (\offset. start + offset) (finish - start) ++ [finish]``,
          ``x IN (s UNION t) <=> x IN s \/ x IN t``,
          ``INJ (\x : 'a. x) s UNIV``,
          ``FLOOKUP (FUNION n m) k = NONE <=>
            FLOOKUP n k = NONE /\ FLOOKUP m k = NONE``,
          ``ALL_DISTINCT (MAP FST association) ==>
            MEM (key, value) association ==>
            ALOOKUP association key = SOME value``,
          ``ALL_DISTINCT (MAP FST association) ==>
            (ALOOKUP association key = SOME value <=>
             MEM (key, value) association)``,
          ``STRLEN text = 0 <=> text = ""``])

val _ =
  check
    ("representative arithmetic and sorting seed views are usable",
     fn () =>
       solved (linarithLib.LINARITH_TAC [])
         ``(x : int) < y ==> x - y < 0`` andalso
       solved (clasimpLib.AUTO_TAC [])
         ``PERM ([] : 'a list) xs <=> xs = []``)

val _ =
  check
    ("AESOP keeps existential witnesses across redundant bounds",
     fn () =>
       let
         fun closes set =
           let
             val fact = ``?x:num. x IN ^set /\ x - n = 0``
             val target = ``?x:num. x - n = 0 /\ x IN ^set``
           in
             null (#1 (Tactical.VALID (aesopLib.AESOP_TAC [])
                         ([fact],target) (Context.snapshot ())))
           end
       in
         List.all closes [``s INTER count n``, ``{x + 1 | x < n:num}``]
       end)

(* Other carriers are installed and [arith] supplies an independent
   real fact. Neither proof may depend on a preceding call to AUTO. *)
val _ =
  check
    ("cold FORCE proves dependent complete inductions with seeds",
     fn () =>
       let
         val _ = linarithLib.clear_linarith_caches ()
         val goal =
           ([``!n. (!m. m < n ==> (Q:num->bool) m) ==> Q n``,
             ``!n. (!m. m < n ==> (P:num->bool) m) /\ (Q:num->bool) n
                   ==> P n``],
            ``(P:num->bool) k``)
         val tac = clasimpLib.FORCE_TAC [arithmeticTheory.COMPLETE_INDUCTION]
       in
         case Tactical.VALID tac goal (Context.snapshot ()) of
             ([], validation) => (ignore (validation []); true)
           | _ => false
       end)

val _ =
  check
    ("cold FORCE proves both equalities of an integer ABS recurrence",
     fn () =>
       (linarithLib.clear_linarith_caches ();
        solved (clasimpLib.FORCE_TAC [])
          ``x3 = ABS x2 - x1 ==> x4 = ABS x3 - x2 ==>
            x5 = ABS x4 - x3 ==> x6 = ABS x5 - x4 ==>
            x7 = ABS x6 - x5 ==> x8 = ABS x7 - x6 ==>
            x9 = ABS x8 - x7 ==> x10 = ABS x9 - x8 ==>
            x11 = ABS x10 - x9 ==> x1 = x10 /\ x2 = (x11 : int)``))

(* The component containing the question has a countermodel. The
   independent component does not; its two premises must survive. *)
val _ =
  check
    ("seeded arithmetic still finds an independent contradiction",
     fn () =>
       let
         val _ = linarithLib.clear_linarith_caches ()
         val {solve,...} = linarithLib.linarith_solver_budgeted
           (Context.snapshot ()) (searchBudget.unbounded ())
         val rows = [``x:num < y``, ``y:num < x``]
         val target = ``u:num < v``
         val th = solve {stack = [], context_thms = map Thm.ASSUME rows,
                         recurse = Conv.NO_CONV} target
       in
         aconv (concl th) target andalso
         HOLset.equal (Thm.hypset th, HOLset.addList (Term.empty_tmset, rows))
       end)

val _ =
  check
    ("FORCE compares projected integer sums within its budget",
     fn () =>
       solved (clasimpLib.FORCE_TAC [])
         ``Num (int_max ((i:int) + j) 0) <=
           Num (int_max i 0) + Num (int_max j 0)``)

val _ =
  check
    ("integer multiples use known divisibility and retain witnesses",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``!a b. a int_divides b ==> ?x. b = a * x``,
            ``!a b c d. a int_divides b ==> c int_divides d ==>
                        (?x. a * x = b) /\ (?y. y * c = d)``,
            ``!a b. a int_divides b ==> ?x. b = x * a``,
            ``!a b. a int_divides b <=> ?x. a * x = b``,
            ``!a b. (?x:int. b = a * x) ==> (!z. P (a * z)) ==> P b``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC []])

val _ =
  check
    ("natural multiples use known divisibility in either factor order",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``!a b. $divides a b ==> ?x. b = a * x``,
            ``!a b. $divides a b ==> ?x. a * x = b``,
            ``!a b. $divides a b ==> ?x. b = x * a``,
            ``!a b. $divides a b ==> ?x. x * a = b``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC [],
          clasimpLib.FASTFORCE_TAC [], tableauLib.BLAST_TAC [],
          classicalLib.FAST_TAC [], classicalLib.SLOW_TAC [],
          classicalLib.BEST_TAC []])

val _ =
  check
    ("natural multiple hypotheses retain their witnesses",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``!a b. $divides a b <=> ?x. b = a * x``,
            ``!a b. (?x:num. b = a * x) ==> (!z. P (a * z)) ==> P b``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC [],
          clasimpLib.FASTFORCE_TAC []])

val _ =
  check
    ("divisibility chains use either hypothesis order and shared links",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``!a b c. $divides a b ==> $divides b c ==> $divides a c``,
            ``!a b c. a int_divides b ==> b int_divides c ==>
                      a int_divides c``,
            ``!a b c d. $divides b c ==> $divides b d ==> $divides a b ==>
                        $divides a c /\ $divides a d``,
            ``!a b c d. b int_divides c ==> b int_divides d ==>
                        a int_divides b ==>
                        a int_divides c /\ a int_divides d``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC [],
          clasimpLib.FASTFORCE_TAC []])

val seed_inj_marker_def =
  new_definition
    ("seed_inj_marker_def",
     ``seed_inj_marker (f:'a -> 'b) s t <=> INJ f s t``)
val seed_inj_client_rule =
  Tactical.prove
    (``!f s t. INJ (f:'a -> 'b) s t ==>
               seed_inj_marker f s t``,
     Rewrite.REWRITE_TAC [seed_inj_marker_def])

val _ =
  check
    ("an INJ client marker needs its supplied rule",
     fn () =>
       not (solved (clasimpLib.AUTO_TAC [])
              ``INJ (f:'a -> 'b) s t ==>
                seed_inj_marker f s t``))

val _ =
  check
    ("an INJ client rule survives the seed's definition normal form",
     fn () =>
       null
         (#1
           (Tactical.VALID
             (clasimpLib.AUTO_TAC
                [clasetLib.Dest seed_inj_client_rule])
             ([``INJ (f:'a -> 'b) s t``],
              ``seed_inj_marker f s t``)
             (Context.snapshot ()))))

(* src/HOL/Product_Type.thy:520,524 @ f7e02b7e.  Isabelle decides
   [split_paired_All] and [split_paired_Ex] ambiently: a quantifier over
   a pair is the pair of quantifiers over its components.  Neither goal
   below is a corpus entry and neither is the rule itself; each states a
   consequence about the components, and without the seed both are left
   with the pair quantifier unopened. *)
val _ =
  check
    ("the pair-quantifier seed views are usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``!Q. (!p : 'a # 'b. Q (FST p) (SND p)) <=> (!x y. Q x y)``,
          ``!Q. (?p : 'a # 'b. Q (FST p) (SND p)) <=> (?x y. Q x y)``])

(* src/HOL/Product_Type.thy:600,608 @ f7e02b7e.  Isabelle decides
   [case_prodI2'] and [case_prodE'] ambiently: a paired abstraction
   applied to further arguments is still read at the components of the
   pair.  Neither goal below is a corpus entry and neither is the rule
   itself -- one carries a conjunct across the application and the other
   reads a nested application at the swapped components -- and the pair
   is left free in both, as the corpus leaves what Isabelle binds with a
   meta-quantifier.  That is what the seed is for: a bound pair is taken
   apart by [FORALL_PROD_AUTO] and needs none of this. *)
val _ =
  check
    ("the applied paired-abstraction seed view is usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``(\(a,b). \n. qa a /\ qb b /\ qn n) p k ==>
            (\(a,b). \n. qn n /\ qb b) p k``,
          ``(\(a,b). \n. (\(c,d). \m. qq c d m) (b,a) n) p k ==>
            (\(a,b). \n. qq b a n) p k``])

(* src/HOL/Product_Type.thy:604,608 @ f7e02b7e.  [case_prodE] and
   [case_prodE'] [elim!]: a paired abstraction that holds of a pair
   names the pair's components, so the tableau, which has no simpset,
   finds the witnesses.  Read as a universal over the components, the
   hypothesis asks for witnesses instead, and neither goal closes. *)
val _ =
  check
    ("a paired abstraction names its components",
     fn () =>
       List.all
         (solved (tableauLib.BLAST_TAC []))
         [``UNCURRY (c : 'a -> 'b -> bool) p ==> ?x y. c x y``,
          ``UNCURRY (c : 'a -> 'b -> 'c -> bool) p z ==> ?x y. c x y z``])

(* src/HOL/List.thy:3424 @ f7e02b7e.  Isabelle decides [foldl_append]
   ambiently: a fold across an append is the two folds in sequence.
   Neither goal below is a corpus entry, and neither is [foldl_append]
   itself -- one folds across two appends and the other across a snoc
   -- and excluding the seed leaves both with the fold unsplit. *)
val _ =
  check
    ("the fold-across-append seed view is usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``!f a xs ys zs.
              FOLDL f a (xs ++ ys ++ zs) =
              FOLDL f (FOLDL f (FOLDL f a xs) ys) zs``,
          ``!f a xs item.
              FOLDL f a (xs ++ [item]) = f (FOLDL f a xs) item``])

(* src/HOL/List.thy:1956 @ f7e02b7e.  Isabelle decides [nth_mem]
   ambiently: an index below the length makes the element a member.
   None of the goals below is a corpus entry, and none of them is
   [nth_mem] itself -- each carries the membership on into an append, a
   reverse, a cons or a subset -- and excluding the seed leaves every
   one of them with the residual [MEM (EL index xs) xs]. *)
val _ =
  check
    ("the indexed-membership seed view is usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``!xs ys index.
              index < LENGTH xs ==> MEM (EL index xs) (xs ++ ys)``,
          ``!xs index.
              index < LENGTH xs ==> MEM (EL index xs) (REVERSE xs)``,
          ``!xs item index.
              index < LENGTH xs ==> MEM (EL index xs) (item::xs)``,
          ``!s xs index.
              index < LENGTH xs ==> set xs SUBSET s ==> EL index xs IN s``])

(* src/HOL/List.thy:1381,1222-1228,2826-2827,6208 @ f7e02b7e.  Isabelle
   decides these ambiently: set_upt turns an interval list into the
   interval set, map_fst_zip, map_snd_zip and nth_zip project a zip whose
   sides have equal length, and sorted_upt sorts an interval.  None of
   the goals below is a corpus entry; each is a consequence reached by a
   seed and then arithmetic, and excluding the five seeds leaves every
   one of them with a residual.  The last is the third eta-expanded,
   which meets its rule only because the simpset matches modulo eta. *)
val _ =
  check
    ("interval and zip seed views are usable",
     fn () =>
       List.all
         (solved (clasimpLib.AUTO_TAC []))
         [``!n item. MEM item (GENLIST (\offset. offset) (SUC n)) <=>
                     item <= n``,
          ``!lower upper item.
              lower <= item /\ item < upper ==>
              MEM item (GENLIST ($+ lower) (upper - lower))``,
          ``!start xs item.
              MEM item xs ==>
              MEM item (MAP SND (ZIP (GENLIST ($+ start) (LENGTH xs),
                                      xs)))``,
          ``!start xs index.
              index < LENGTH xs ==>
              MEM (FST (EL index (ZIP (GENLIST ($+ start) (LENGTH xs),
                                       xs))))
                  (GENLIST ($+ start) (LENGTH xs))``,
          ``!start count.
              SORTED $<= (GENLIST ($+ start) count ++ [start + count])``,
          ``!start xs item.
              MEM item xs ==>
              MEM item
                (MAP SND (ZIP (GENLIST (\offset. start + offset)
                                 (LENGTH xs),
                               xs)))``])

val _ =
  check
    ("universal image membership simplifies through an implication",
     fn () =>
       solved
         (simpLib.FULL_SIMP_TAC (clasimpLib.clasimp_ss ()) [])
         ``(!y. y IN IMAGE (f : 'a -> 'b) source ==> property y) ==>
           !x. x IN source ==> property (f x)``)

val _ =
  check
    ("collection local add/remove round-trips update both fragments",
     fn () =>
       let
         val theory = Theory.current_theory ()
         fun roundtrip attribute rewrites remove suffix theorem =
           let
             val prior_count = length (rewrites ())
             val _ =
               ThmAttribute.local_attribute
                 {name = suffix, attrname = attribute, args = [],
                  thm = theorem}
             val added = length (rewrites ()) = prior_count + 1
             val _ = remove (theory ^ "." ^ suffix)
           in
             added andalso length (rewrites ()) = prior_count
           end
       in
         roundtrip "algebra_simps" algebra_rewrites
           seedCollections.remove_algebra_simps
           "ALGEBRA_COLLECTION_ROUNDTRIP" boolTheory.AND_CLAUSES andalso
         roundtrip "field_simps" field_rewrites
           seedCollections.remove_field_simps
           "FIELD_COLLECTION_ROUNDTRIP" boolTheory.OR_CLAUSES
       end)

val _ =
  check
    ("Excl suppresses a named field collection member",
     fn () =>
       let
         val redex = ``inv (x : real)``
         val fragment = simpLib.empty_ss ++ seedCollections.field_ss ()
         fun result controls =
           boolSyntax.rhs
             (concl (Conv.QCONV (SIMP_CONV fragment controls) redex))
         val normal = result []
         val excluded =
           result
             [markerLib.Excl
                "realAutoSeed.REAL_INV_1OVER_FIELD"]
       in
         if not (aconv normal ``1 / (x : real)``) then
           raise Fail
             ("unexpected field rewrite: " ^ Parse.term_to_string normal)
         else if not (aconv excluded redex) then
           raise Fail
             ("Excl left rewrite active: " ^
              Parse.term_to_string excluded)
         else true
       end)

val _ =
  check
    ("collection removal updates both stateful fragments",
     fn () =>
       let
         val algebra_before = length (algebra_rewrites ())
         val field_before = length (field_rewrites ())
         val _ = seedCollections.remove_algebra_simps
           "arithmeticAutoSeed.ADD_ASSOC_ALGEBRA"
         val _ = seedCollections.remove_field_simps
           "realAutoSeed.REAL_INV_1OVER_FIELD"
         val algebra_after = length (algebra_rewrites ())
         val field_after = length (field_rewrites ())
       in
         algebra_after + 1 = algebra_before andalso
         field_after + 1 = field_before andalso
         (ignore (seedCollections.algebra_ss ()); true) andalso
         (ignore (seedCollections.field_ss ()); true)
       end)

(* A set written as an abstraction is a membership only after beta.  This
   is the shape a set-of-keys obligation has when the set former was
   unfolded before the goal reached the engine; the names are this file's
   own.  The bound is here because the failure this pins is a search that
   does not come back, not one that reports no proof. *)
val abstraction_subset_goal : Abbrev.goal =
  ([],
   ``(!seed_dom_key seed_dom_value.
        seed_dom_left seed_dom_key = SOME seed_dom_value ==>
        seed_dom_right seed_dom_key = SOME seed_dom_value) ==>
     (\seed_dom_key. seed_dom_left seed_dom_key <> NONE) SUBSET
     (\seed_dom_key. seed_dom_right seed_dom_key <> NONE)``)

(* A tactic that reports no proof has come back, which is what the bound is
   about; only the timeout distinguishes the two outcomes below. *)
fun within seconds interpret tactic goal =
  interpret
    (autoTestTimeout.apply (Time.fromSeconds seconds)
      (fn () =>
        SOME (Tactical.VALID tactic goal (Context.snapshot()))
          handle HOL_ERR _ => NONE) ())
  handle autoTestTimeout.TIMEOUT _ => false

fun closes_within seconds =
  within seconds
    (fn SOME (remaining, _) => List.null remaining | NONE => false)

fun terminates_within seconds = within seconds (fn _ => true)

val _ =
  check
    ("a supplied converse of the absolute quotient law is respected",
     fn () =>
       let
         val reverse = Conv.GSYM realTheory.REAL_ABS_DIV
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
         val goal = ([``P (abs (x / y:real)):bool``],
                     ``P (abs x / abs y):bool``)
       in
         closes_within 20 (simp [reverse]) goal andalso
         closes_within 20 (simp []) goal
       end)

val _ =
  check
    ("quotient bounds use the dividend without unfolding division",
     fn () =>
       let
         val cases =
           [([``4n <= a``], ``2 <= a DIV 2``),
            ([``a DIV 2 <= 1``, ``4n <= a``], ``F``),
            ([``4i <= a``], ``2i <= a / 2``)]
       in
         List.all (fn tac => List.all (closes_within 20 tac) cases)
           [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [],
            clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC []]
       end)

val _ =
  check
    ("nested min/max contractions reach predicate hypotheses",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``P (int_min x (int_max (int_min x x) y)) ==> P x``,
            ``P (max (max x y) (min y (max y z))) ==> P (max x y : real)``])
         [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [],
          clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC []])

val _ =
  check
    ("real absolute values simplify under a predicate without sign facts",
     fn () =>
       let
         val goals =
           [([``abs x <= (0:real)``, ``(P:real -> bool) x``],
             ``(P:real -> bool) 0``),
            ([``(P:real -> bool) (abs (abs x + abs y))``],
             ``(P:real -> bool) (abs x + abs y)``),
            ([``(P:real -> bool) (abs (x / y))``],
             ``(P:real -> bool) (abs x / abs y)``),
            ([``(P:real -> bool) (abs (inv x))``],
             ``(P:real -> bool) (inv (abs x))``),
            ([``(P:real -> bool) (abs (abs x + abs (inv y)))``],
             ``(P:real -> bool) (abs x + inv (abs y))``)]
       in
         List.all (fn tac => List.all (closes_within 20 tac) goals)
           [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [],
            clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC []]
       end)

val _ =
  check
    ("integer ABS cancels at squares, sums of magnitudes and divisibility",
     fn () =>
       let
         val reduce = Conv.QCONV (SIMP_CONV (BasicProvers.srw_ss ()) [])
         fun normal (t, expected) =
           aconv (boolSyntax.rhs (concl (reduce t))) expected
       in
         List.all normal
           [(``ABS (ABS x + ABS y)``, ``ABS x + ABS y``),
            (``ABS x * ABS x``, ``(x:int) * x``),
            (``ABS (x * x)``, ``(x:int) * x``),
            (``ABS (-x) ** 2``, ``(x:int) ** 2``),
            (``ABS (x ** 2)``, ``(x:int) ** 2``),
            (``ABS x < 1``, ``(x:int) = 0``),
            (``ABS m int_divides ABS k``, ``m int_divides k``),
            (``ABS x * ABS y``, ``ABS x * ABS y``)]
       end)

val _ =
  check
    ("integer ABS normalization feeds substitution and multiple witnesses",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``ABS x < 1 ==> P x ==> P 0``,
            ``ABS m int_divides ABS k ==> ?q. k = m * q``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC []])

val _ =
  check
    ("orders select normal operands in hypotheses under a predicate",
     fn () =>
       let
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) []
       in
         List.all (closes_within 20 simp)
           [([``f x <= (y:int)``, ``P (int_max (f x) y):bool``],
             ``P (y:int):bool``),
            ([``x < y:real``, ``P (abs (x - y:real)):bool``],
             ``P (y - x:real):bool``),
            ([``x <= y:int``, ``y <= z:int``, ``P (int_max x z):bool``],
             ``P (z:int):bool``),
            ([``y < x:int``, ``P (int_min x y):bool``], ``P (y:int):bool``),
            ([``a <= 0:int``, ``P (ABS (a:int)):bool``],
             ``P (-(a:int)):bool``),
            ([``3 <= a:int``, ``P (ABS (ABS a - 2):int):bool``],
             ``P (a - 2:int):bool``),
            ([``x < y:real``, ``P (max x y:real):bool``], ``P (y:real):bool``),
            ([``P (min (x + 1) (x + 2):real):bool``], ``P (x + 1:real):bool``),
            ([``a < 0:real``, ``P (abs (a:real)):bool``],
             ``P (-(a:real)):bool``),
            ([``3 <= a:real``, ``P (abs (a - 2:real)):bool``],
             ``P (a - 2:real):bool``)]
       end)

val _ =
  check
    ("SAFE can keep an image's witness bound in both directions",
     fn () =>
       closes_within 20 (classicalLib.SAFE_TAC [])
         ([], ``y IN IMAGE f s <=> ?x. x IN s /\ y = f x``))

val _ =
  check
    ("a safe preimage step uses the matching pair of rules",
     fn () =>
       let
         val goal = ([``(f:'a -> 'b) x IN s``],
                     ``x IN PREIMAGE (f:'a -> 'b) s``)
         fun check_tactic tactic =
           let
             fun without rule =
               within 20 (not o Option.isSome)
                 (tactic [clasetLib.Del ("pred_setAutoSeed$" ^ rule)]) goal
           in
             closes_within 20 (tactic []) goal andalso
             without "PREIMAGE_I_AUTO" andalso without "PREIMAGE_E_AUTO"
             andalso clasetLib.with_claset clasetLib.empty_cs
               (fn () => within 20 (not o Option.isSome) (tactic []) goal) ()
             andalso closes_within 20 (tactic []) goal
           end
       in
         List.all check_tactic
           [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC]
       end)

val _ =
  check
    ("SAFE keeps the proof of an image beside an open goal",
     fn () =>
       within 20
         (fn SOME ([([], w)], _) => aconv w ``q:bool`` | _ => false)
         (classicalLib.SAFE_TAC [])
         ([], ``(y IN IMAGE f s <=> ?x. x IN s /\ y = f x) /\ q``))

val _ =
  check
    ("SAFE can keep the element of a mapped list bound",
     fn () =>
       closes_within 20 (classicalLib.SAFE_TAC [])
         ([], ``MEM y (MAP f l) <=> ?x. y = f x /\ MEM x l``))

val _ =
  check
    ("safe tactics keep the goal when reading a negated preimage",
     fn () =>
       let
         fun keeps tac =
           within 20
             (fn SOME ([([a], w)], _) =>
                   aconv a ``(f:'a -> 'b) x NOTIN s`` andalso
                   aconv w ``q:bool``
               | _ => false)
             (tac []) ([``x NOTIN PREIMAGE (f:'a -> 'b) s``], ``q:bool``)
       in
         List.all keeps [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC]
       end)

val _ =
  check
    ("the more specific safe elimination gives the witness to expose",
     fn () =>
       closes_within 20 (classicalLib.SAFE_TAC [])
         ([], ``x IN BIGUNION (IMAGE f s) <=> ?i. i IN s /\ x IN f i``))

val _ =
  check
    ("safe tactics leave the existential for an image with no witness",
     fn () =>
       let
         fun leaves tactic =
           case #1 (Tactical.VALID (tactic [])
                      ([], ``y IN IMAGE (f:'a -> 'b) s``)
                      (Context.snapshot ())) of
               [([], w)] => aconv w ``?x. x IN s /\ y = (f:'a -> 'b) x``
             | _ => false
       in
         List.all leaves [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC]
       end)

val _ =
  check
    ("FASTFORCE closes a subset between two abstractions",
     fn () =>
       closes_within 20 (clasimpLib.FASTFORCE_TAC []) abstraction_subset_goal)

(* Both inclusions are open at once.  The image elimination names a member
   of the set in one of them, and in the other the simplifier takes a
   member from the set not being empty.  The simplifier sees that goal
   alone and may choose the same name. *)
val _ =
  check
    ("FASTFORCE proves the image of a constant function",
     fn () =>
       closes_within 20 (clasimpLib.FASTFORCE_TAC [])
         ([], ``IMAGE (\seed_item : 'a. seed_value : 'b) seed_items =
                if seed_items = {} then {} else {seed_value}``))

(* The simplifier takes a member from [seed_family] of a value not yet
   known, and the proof of the other conjunct then says what the value is. *)
val _ =
  check
    ("BESTSIMP takes a member of a set before it knows which set it is",
     fn () =>
       closes_within 20 (clasimpLib.BESTSIMP_TAC [])
         ([], ``seed_start (seed_index : 'c) /\
                (!index. seed_start index ==> seed_reached index ==>
                         seed_goal index) /\
                seed_reached seed_index ==>
                ?index.
                  (if seed_family index = ({} : 'a -> bool) then {}
                   else {seed_value : 'b}) SUBSET
                  IMAGE (\seed_item. seed_value) (seed_family index) /\
                  seed_goal index``))

(* The state the search above reaches once it has a witness: a negated
   equation to prove against a stored implication and a contradicting
   value.  Here the unsafe simp wrapper can rebuild the negation that the
   classical [~] introduction has just taken apart, and a depth-first
   search that let the two alternate would never come back.  Whether
   FAST search closes the goal is a question of strength and is left a
   pass either way; that it terminates and reports what it found is
   not. *)
val negated_equation_goal : Abbrev.goal =
  ([``!seed_neg_key seed_neg_value.
        seed_neg_left seed_neg_key = SOME seed_neg_value ==>
        seed_neg_right seed_neg_key = SOME seed_neg_value``,
    ``seed_neg_right seed_neg_x = NONE``],
   ``seed_neg_left seed_neg_x <> SOME seed_neg_y``)

val _ =
  check
    ("FASTFORCE terminates on a negated equation with a stored implication",
     fn () =>
       terminates_within 20 (clasimpLib.FASTFORCE_TAC [])
         negated_equation_goal)

(* src/HOL/Set.thy:566-569 @ f7e02b7e.  Neither goal is a corpus entry.
   The tableau leg has no simpset, so a membership in the empty set is
   just another literal there; without the safe elimination derived from
   NOT_IN_EMPTY_AUTO the branch carrying it stays open and neither goal
   closes. *)
val _ =
  check
    ("a membership in the empty set closes a tableau branch",
     fn () =>
       List.all
         (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``(seed_emptyE_s : 'a set) SUBSET {} ==>
                 seed_emptyE_s SUBSET seed_emptyE_t``),
          ([], ``(!item. item IN (seed_emptyE_s : 'a set) ==> item IN {}) ==>
                 seed_emptyE_s = {}``)])

(* src/HOL/Set.thy:1192-1195 @ f7e02b7e.  Neither goal is a corpus
   entry.  An emptiness claim reached by unfolding arrives as an equation
   between set formers, and SET_EQ_EMPTY_AUTO is what turns it into
   membership form; withheld, neither goal closes. *)
val _ =
  check
    ("an emptiness claim between set formers is first-order",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``{item | seed_empty_p item} = {} ==>
                 {item | seed_empty_p item /\ seed_empty_q item} = {}``),
          ([], ``{item | seed_empty_p item /\ seed_empty_q item} = {} ==>
                 (!item. seed_empty_r item ==> seed_empty_p item) ==>
                 {item | seed_empty_r item /\ seed_empty_q item} = {}``)])

(* src/HOL/Map.thy:581 @ f7e02b7e, [dom_fun_upd] with [dom] read as the
   former it abbreviates.  Not a corpus entry.  With the lemma among the
   simp rules, CLARSIMP closes the equation: clarify takes the update's
   two cases apart and its simplifier closes each set equation whole.
   AUTO's first safe phase, without a simplifier wrapper as in Isabelle,
   takes the sets apart member by member, where [fun_upd_apply] reads
   the updated map at each member. *)
val _ =
  check
    ("AUTO closes an updated map's domain where CLARSIMP does",
     fn () =>
       let
         val statement =
           ``!x y f.
               {a | (x =+ y) f a <> NONE} =
               if y = NONE then {a | (f : 'a -> 'b option) a <> NONE} DIFF {x}
               else x INSERT {a | f a <> NONE}``
         val lemma = Tactical.prove (statement, clasimpLib.AUTO_TAC [])
         val ss =
           simpLib.++ (clasimpLib.clasimp_ss (), simpLib.rewrites [lemma])
         val cs = clasetLib.the_claset_of (Context.snapshot ())
         val goal = #2 (boolSyntax.strip_forall statement)
       in
         solved (clasimpLib.CS_CLARSIMP_TAC cs ss) goal andalso
         solved (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2} cs ss) goal
       end)

fun clarsimp_leaves_only goal expected =
  case Tactical.VALID (clasimpLib.CLARSIMP_TAC []) goal
         (Context.snapshot ()) of
      ([([], conclusion)], _) => aconv conclusion expected
    | _ => false

(* src/HOL/Set.thy:1640 and src/HOL/List.thy:1362 @ f7e02b7e.  Not a
   corpus entry.  A list membership is a membership in the list's set,
   so [all_not_in_conv] and [set_empty] together read a list no item is
   a member of as the empty list, which is then substituted. *)
val _ =
  check
    ("a list no item is a member of is the empty list",
     fn () =>
       clarsimp_leaves_only
         ([], ``(!item. ~MEM item (seed_empty_l : 'a list)) ==>
                seed_empty_use seed_empty_l``)
         ``seed_empty_use ([] : 'a list) : bool``)

(* src/HOL/HOL.thy:1089,1424 @ f7e02b7e.  Not a corpus entry.
   [imp_disjL] is simp: an implication from a disjunction becomes one
   implication for each disjunct. *)
val _ =
  check
    ("an implication from a disjunction is one per disjunct",
     fn () =>
       case Tactical.VALID (clasimpLib.CLARSIMP_TAC [])
              ([], ``(seed_disj_p \/ seed_disj_q ==> seed_disj_r) ==>
                     seed_disj_s``)
              (Context.snapshot ()) of
           ([(assumptions, conclusion)], _) =>
             aconv conclusion ``seed_disj_s : bool`` andalso
             length assumptions = 2 andalso
             List.all
               (fn expected => List.exists (aconv expected) assumptions)
               [``seed_disj_p ==> seed_disj_r``,
                ``seed_disj_q ==> seed_disj_r``]
         | _ => false)

(* src/HOL/List.thy:1348 in Isabelle2025-2.  Not a corpus entry.
   [set_map] is simp, so the simplifier reads a membership in a mapped
   list as an image's before the claset destructs it, and leaves
   [MEM a l |- ?x. f a = f x /\ MEM x l], which Isabelle's clarsimp
   leaves too.  The assumption names the witness, and CLARSIMP closes
   it. *)
val _ =
  check
    ("a member of a mapped list is the image of a member",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.CLARSIMP_TAC []))
         [([], ``MEM (y:'b) (MAP (f:'a -> 'b) l) ==>
                 ?x. y = f x /\ MEM x l``),
          ([], ``MEM (y:'b) (MAP (f:'a -> 'b) l) ==> (Q:bool) ==>
                 (?x. y = f x /\ MEM x l) /\ Q``),
          ([], ``!y. MEM (y:'b) (MAP (f:'a -> 'b) l) ==>
                     ?x. y = f x /\ MEM x l``)])

(* src/HOL/Finite_Set.thy:158,161,246 @ f7e02b7e.  None is a corpus
   entry.  The numbers below and up to a bound form finite sets, and a
   former whose predicate is a conjunction is finite when either
   conjunct's former is. *)
val _ =
  check
    ("the numbers below or up to a bound form a finite set",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.CLARSIMP_TAC []))
         [([], ``FINITE {item | item < (seed_finite_k : num)}``),
          ([], ``FINITE {item | item <= (seed_finite_k : num)}``)])

val _ =
  check
    ("a conjunctive set former is finite when either conjunct's is",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``FINITE {item | seed_finite_p item} ==>
                 FINITE {item : 'a | seed_finite_p item /\
                                     seed_finite_q item}``),
          ([], ``FINITE {item | seed_finite_q item} ==>
                 FINITE {item : 'a | seed_finite_p item /\
                                     seed_finite_q item}``)])

(* src/HOL/List.thy:968 @ f7e02b7e.  Not a corpus entry.
   [append_eq_append_conv] is simp: two appends are equal part by part
   once one pair of parts has equal lengths, whichever pair it is. *)
val _ =
  check
    ("appends with one pair of equal lengths are equal part by part",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.CLARSIMP_TAC []))
         [([], ``!xs ys us vs : 'a list.
                   LENGTH xs = LENGTH ys ==>
                   (xs ++ us = ys ++ vs <=> xs = ys /\ us = vs)``),
          ([], ``!xs ys us vs : 'a list.
                   LENGTH us = LENGTH vs /\ xs ++ us = ys ++ vs ==>
                   xs = ys``)])

(* src/HOL/List.thy:196 @ f7e02b7e.  Not a corpus entry.  [upt_Suc] is
   simp and unconditional: an interval whose end lies before its start
   is empty. *)
val _ =
  check
    ("an interval that ends before it starts is empty",
     fn () =>
       closes_within 20 (clasimpLib.CLARSIMP_TAC [])
         ([], ``!start finish.
                  ~(start <= finish) ==>
                  GENLIST ($+ start) (SUC finish - start) = []``))

(* src/HOL/Library/Multiset.thy:3066 @ f7e02b7e.  Not a corpus entry.
   [mset_sort] is simp: the sort of a list is a permutation of it. *)
val _ =
  check
    ("a sorted list is a permutation of the list it sorts",
     fn () =>
       closes_within 20 (clasimpLib.CLARSIMP_TAC [])
         ([], ``PERM (seed_sort_list : 'a list)
                     (QSORT seed_sort_order seed_sort_list)``))

val _ =
  check
    ("SAFE refutes incompatible memberships under mutual inclusions",
     fn () => solved (classicalLib.SAFE_TAC [])
       ``A SUBSET B ==> B SUBSET A ==> x IN B ==> x NOTIN A ==> F``)

(* src/HOL/Set.thy:1088 @ f7e02b7e.  Not a corpus entry.  [psubsetE]
   [elim!] reads a proper subset as a subset whose converse fails, so a
   safe step refutes the converse. *)
val _ =
  check
    ("a proper subset refutes its converse in a safe step",
     fn () =>
       closes_within 20 (classicalLib.CLARIFY_TAC [])
         ([], ``(seed_small : 'a set) PSUBSET seed_large ==>
                seed_large SUBSET seed_small ==> F``))

(* Set.thy:1095, Relation.thy:1229,1482,1485 and Map.thy:575 @
   f7e02b7e.  None is a corpus entry.  Isabelle reads a proper subset, a
   composition, a domain, a range and a finite map's domain through its
   claset alone ([psubset_eq], [relcompp_apply], [Domain_iff] and
   [Range_iff] are declared nowhere, [domIff] is [simp del]), so it
   leaves each of them standing under a function the claset cannot take
   apart.  The seeds rewrite them too, and each closes there. *)
fun rewritten_under_a_function goal =
  closes_within 20 (clasimpLib.CLARSIMP_TAC []) ([], goal)

val _ =
  check
    ("a proper subset is rewritten under a function",
     fn () =>
       rewritten_under_a_function
         ``(seed_view : bool -> 'b)
             ((seed_small : 'a set) PSUBSET seed_large) =
           seed_view (seed_small SUBSET seed_large /\
                        seed_small <> seed_large)``)

val _ =
  check
    ("a composition is rewritten under a function",
     fn () =>
       rewritten_under_a_function
         ``(seed_view : bool -> 'b)
             (((seed_outer : 'c -> 'd -> bool) O
               (seed_inner : 'a -> 'c -> bool)) seed_x seed_z) =
           seed_view (?y. seed_inner seed_x y /\ seed_outer y seed_z)``)

val _ =
  check
    ("a domain membership is rewritten under a function",
     fn () =>
       rewritten_under_a_function
         ``(seed_view : bool -> 'b)
             ((seed_x : 'a) IN RDOM (seed_rel : 'a -> 'c -> bool)) =
           seed_view (?y. seed_rel seed_x y)``)

val _ =
  check
    ("a range membership is rewritten under a function",
     fn () =>
       rewritten_under_a_function
         ``(seed_view : bool -> 'b)
             ((seed_x : 'a) IN RRANGE (seed_rel : 'c -> 'a -> bool)) =
           seed_view (?y. seed_rel y seed_x)``)

val _ =
  check
    ("a finite map's domain membership is rewritten under a function",
     fn () =>
       rewritten_under_a_function
         ``(seed_view : bool -> 'b)
             ((seed_key : 'a) IN FDOM (seed_map : 'a |-> 'c)) =
           seed_view (FLOOKUP seed_map seed_key <> NONE)``)

val _ =
  check
    ("successful lookups give entries even with repeated keys",
     fn () =>
       List.all (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!env key value P.
                   EVERY P env /\ ALOOKUP env key = SOME value ==>
                   P (key,value)``),
          ([], ``!env key a b v.
                   SOME v = ALOOKUP (env ++ [(key,a);(key,b)]) key /\
                   v <> a /\ v <> b ==> MEM (key,v) env``),
          ([], ``!left right k v.
                   ALOOKUP left k = SOME v /\ SOME v = ALOOKUP right k ==>
                   (k,v) IN set left INTER set right``)])

(* Map.thy:575 @ f7e02b7e.  The domain rewrite reads a membership as a
   lookup and FLOOKUP_DEF a lookup as a membership, so the rewrite stays
   out of srw_ss ([domIff] is simp del there): a plain simp of a theory
   descending from the seeds, given the definition, closes these at
   once, as AUTO given it does. *)
val seed_lookup_goals : Abbrev.goal list =
  [([], ``FLOOKUP (seed_map : 'a |-> 'c) seed_key = SOME seed_value ==>
          seed_key IN FDOM seed_map``),
   ([], ``(seed_key : 'a) IN FDOM (seed_map : 'a |-> 'c) ==>
          FLOOKUP seed_map seed_key = SOME (seed_map ' seed_key)``)]

val _ =
  check
    ("a plain simp given FLOOKUP_DEF reads a domain membership",
     fn () =>
       List.all
         (fn tactic => List.all (closes_within 20 tactic) seed_lookup_goals)
         [bossLib.simp [finite_mapTheory.FLOOKUP_DEF],
          Tactical.THEN (Tactical.REPEAT Tactic.STRIP_TAC,
                         bossLib.fs [finite_mapTheory.FLOOKUP_DEF]),
          clasimpLib.AUTO_TAC [clasetLib.Simp finite_mapTheory.FLOOKUP_DEF]])

(* src/HOL/String.thy:231 and src/HOL/Finite_Set.thy:730 @ f7e02b7e.
   Not a corpus entry.  Every set of characters is finite, not only
   the universe. *)
val _ =
  check
    ("every set of characters is finite",
     fn () =>
       closes_within 20 (clasimpLib.CLARSIMP_TAC [])
         ([], ``FINITE (seed_characters : char set)``))

(* src/HOL/Set.thy:1192-1195 @ f7e02b7e.  CLARIFY takes an emptiness
   goal to the membership it refutes. *)
fun refutes_membership_in sets goal =
  case #1 (Tactical.VALID (classicalLib.CLARIFY_TAC []) goal
             (Context.snapshot ())) of
      [(assumptions, conclusion)] =>
        aconv conclusion boolSyntax.F andalso
        length assumptions = length sets andalso
        List.all
          (fn set =>
             List.exists
               (fn assumption =>
                  case Lib.total pred_setSyntax.dest_in assumption of
                      SOME (_, member) => aconv member set
                    | NONE => false)
               assumptions)
          sets
    | _ => false
  handle HOL_ERR _ => false

val _ =
  check
    ("CLARIFY reads an emptiness goal as a refuted membership",
     fn () =>
       refutes_membership_in [``seed_empty_s : 'a set``]
         ([], ``(seed_empty_s : 'a set) = {}``) andalso
       refutes_membership_in [``seed_empty_s : 'a set``]
         ([], ``{} = (seed_empty_s : 'a set)``) andalso
       refutes_membership_in
         [``seed_empty_s : 'a set``, ``seed_empty_t : 'a set``]
         ([], ``(seed_empty_s : 'a set) INTER seed_empty_t = {}``))

(* The introductions are [notableau]; the tableau proves an emptiness
   goal through SUBSET_ANTISYM, Isabelle's equalityI. *)
val _ =
  check
    ("the tableau proves an emptiness goal without its introductions",
     fn () =>
       List.all (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``(!x. x NOTIN (seed_empty_s : 'a set)) ==>
                 seed_empty_s = {}``),
          ([], ``(!x. x NOTIN (seed_empty_s : 'a set)) ==>
                 {} = seed_empty_s``),
          ([], ``(!x. x IN (seed_empty_s : 'a set) ==>
                      x NOTIN seed_empty_t) ==>
                 seed_empty_s INTER seed_empty_t = {}``)])

(* src/HOL/Set.thy:1640 @ f7e02b7e.  Isabelle's [all_not_in_conv] keeps
   an emptiness an equation, which then substitutes; SET_EQ_EMPTY_AUTO
   turns it into membership form, and the assumption still rewrites the
   set to [{}]. *)
val _ =
  check
    ("an assumed emptiness substitutes in either orientation",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``(seed_empty_d : 'a set) = {} ==>
                 (seed_empty_p : 'a set -> bool) {} ==>
                 seed_empty_p seed_empty_d``),
          ([], ``{} = (seed_empty_d : 'a set) ==>
                 (seed_empty_p : 'a set -> bool) {} ==>
                 seed_empty_p seed_empty_d``),
          ([], ``(seed_empty_p : 'a set -> bool) {} ==>
                 (!s x. x IN s ==> ~seed_empty_p s) ==>
                 (seed_empty_p seed_empty_d <=> seed_empty_d = {})``)])

(* src/HOL/Set.thy:1192-1195 and Option.thy:296 @ f7e02b7e.  The
   emptiness of a set the invocation unfolds is read after the
   unfolding: Isabelle simplifies [these B = {}] by [these_def] first
   and image_is_empty then, leaving [!x. x IN B --> x = None].  Read
   first, the emptiness of the unfolded image is a membership in an
   image of a filtered set, which the one-point rules take to
   [SOME x NOTIN B], a form only a case split on the option uses.  The
   constant is not a corpus entry. *)
val seed_somes_def =
  new_definition
    ("seed_somes_def",
     ``seed_somes (B : 'a option set) =
       IMAGE THE {x | x IN B /\ x <> NONE}``)

val _ =
  check
    ("the emptiness of an unfolded set is read after the unfolding",
     fn () =>
       aconv
         (boolSyntax.rhs
            (concl
               (SIMP_CONV (clasimpLib.clasimp_ss ()) [seed_somes_def]
                  ``seed_somes (B : 'a option set) = {}``)))
         ``!x. x IN (B : 'a option set) ==> x = NONE``)

(* src/HOL/Set.thy:551 @ f7e02b7e.  Neither goal is a corpus entry.
   Without SET_EQUALITY_CASES_AUTO the claset handles a set equality by
   introduction only, so a search that has to read an equality out of
   the hypotheses cannot use it; withholding the rule leaves both of
   these unproved. *)
val _ =
  check
    ("a set equality among the hypotheses is usable by the search",
     fn () =>
       List.all
         (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``(left : 'a set) UNION right = {} ==> left = {}``),
          ([], ``(left : 'a set) INTER right = left ==> left SUBSET right``)])

(* A subgoal of src/HOL/Set.thy:785 [subset_insert_iff] @ f7e02b7e; not
   a corpus entry.  Isabelle's blast closes it whichever order its
   premises come in, and its first instance of [subsetCE] may take the
   wrong member; a search must not depend on which member comes first. *)
val _ =
  check
    ("a membership subgoal closes in either premise order",
     fn () =>
       let
         val premises =
           [``~((x:'a) IN B)``, ``(x:'a) IN A``,
            ``(A DIFF {y}) SUBSET (B:'a set)``, ``(y:'a) IN A``]
         fun closes premises =
           closes_within 20 (tableauLib.BLAST_TAC [])
             (premises, ``(x:'a) = y``) andalso
           closes_within 20 (clasimpLib.AUTO_TAC [])
             (premises, ``(x:'a) = y``)
       in
         closes premises andalso closes (rev premises)
       end)

(* The forward half of src/HOL/List.thy:8999 [set_Cons_transfer] @
   f7e02b7e, with the hypotheses [rel_set] unfolds to spelt out; not a
   corpus entry.  Isabelle's fast proves it without backtracking, in 19
   steps.  The membership [?x ~: A] that instantiating the first
   hypothesis leaves is closed against [h IN A], the oldest member of [A]
   among the premises, as Isabelle's contr_tac tries them; the newest is
   the witness an earlier instance introduced, and closing it there
   leaves [R x y] about the wrong [x], which the search then pursues
   through the list rules without end.  A member [d] of [A] stated before
   [h] fits first instead, and the search has to close in either order:
   the review of 2026-12-20 found the goals with [d]. *)
val _ =
  check
    ("a search closes a membership whichever member of a set fits first",
     fn () =>
       let
         (* Typed alike, so the separate quotations share their
            variables. *)
         val h1 = ``!x:'a. x IN A ==> ?y:'b. y IN B /\ R x y``
         val h2 = ``!y:'b. y IN B ==> ?x:'a. x IN A /\ R x y``
         val h3 =
           ``!xs:'a list. xs IN XS ==>
                          ?ys:'b list. ys IN YS /\ LIST_REL R xs ys``
         val decoy = ``(d:'a) IN A``
         val forward =
           ``!z:'a list. (?h t. h IN A /\ t IN XS /\ z = h::t) ==>
                         ?w:'b list. (?h t. h IN B /\ t IN YS /\ w = h::t) /\
                                     LIST_REL R z w``
         fun goal hypotheses : goal =
           ([], boolSyntax.mk_imp
                  (boolSyntax.list_mk_conj hypotheses, forward))
         val goals =
           [goal [h1, h2, h3], goal [h1, h3], goal [decoy, h1, h3],
            goal [h1, h3, decoy]]
       in
         List.all
           (fn tactic => List.all (closes_within 20 tactic) goals)
           [classicalLib.FAST_TAC [], clasimpLib.FASTFORCE_TAC []]
       end)

(* A paired abstraction is a set, [UNCURRY f], and the UNCURRY seeds are
   stated applied: a membership in it meets them only once the membership
   is unfolded, which the engines' unifiers do and which blast's rule
   lookup and the classical engine's replay have to follow.  Isabelle's
   blast and fast prove each goal below from case_prodI2 and case_prodE.
   None is a corpus entry. *)
val paired_abstraction_goals : goal list =
  [([], ``(a:'a, b:'b) IN (\(x,y). P x /\ Q y) ==> P a``),
   ([], ``P (a:'a) /\ Q (b:'b) ==> (a,b) IN (\(x,y). P x /\ Q y)``),
   ([], ``(\(x:'a,y:'b). P x /\ Q y) SUBSET (\(x,y). P x)``)]

val _ =
  check
    ("blast and fast meet a membership in a paired abstraction",
     fn () =>
       List.all (closes_within 20 (tableauLib.BLAST_TAC []))
         paired_abstraction_goals andalso
       List.all (closes_within 20 (classicalLib.FAST_TAC []))
         paired_abstraction_goals)

(* src/HOL/Option.thy:62 @ f7e02b7e, which Isabelle proves with
   [intro: classical].  [x <> NONE <=> ?y. x = SOME y] is [iff], and the
   goal [x = NONE] is opened by it as the assumption [x <> NONE] is: the
   [y] is there before an unknown is made that has to be it. *)
val _ =
  check
    ("an [iff] about a negation opens the goal without the negation",
     fn () =>
       List.all
         (fn tactic =>
           closes_within 20 (tactic [])
             ([], ``UNIV = (NONE : 'a option) INSERT IMAGE SOME UNIV``))
         [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
          classicalLib.BEST_TAC, tableauLib.BLAST_TAC])

(* That introduction leaves an unknown in the goal to reflexivity and the
   assumptions, also where another goal shares the unknown. *)
val _ =
  check
    ("an [iff] about a negation leaves an unknown open",
     fn () =>
       List.all
         (fn tactic =>
           List.all (fn w => closes_within 20 (tactic []) ([], w))
             [``seed_iff_m (seed_iff_k : 'a) = (NONE : 'b option) ==>
                ?j. seed_iff_m j = NONE``,
              ``seed_iff_q (NONE : 'a option) (0 : num) ==>
                ?x y. x = NONE /\ y = 0 /\ seed_iff_q x y``,
              ``0 < (seed_iff_n : num) /\ seed_iff_p seed_iff_n ==>
                ?x. 0 < x /\ seed_iff_p x``])
         [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
          classicalLib.BEST_TAC, tableauLib.BLAST_TAC])

(* Where the negation is of a variable, that introduction would open every
   goal, and a goal without a proof would be opened for ever. *)
val _ =
  check
    ("an [iff] about a negated variable leaves a goal without a proof alone",
     fn () =>
       let
         val negated =
           Tactical.prove (``!p. ~p <=> (p = F)``, boolLib.REWRITE_TAC [])
       in
         List.all
           (fn tactic =>
             terminates_within
               (if Systeml.ML_SYSNAME = "mosml" then 180 else 20)
               (tactic [clasetLib.Iff negated])
               ([], ``(seed_iff_p : num -> bool) seed_iff_n``))
           [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC,
            clasimpLib.BESTSIMP_TAC, clasimpLib.AUTO_TAC]
       end)

(* src/HOL/Set.thy:19 @ f7e02b7e.  None is a corpus entry.
   [mem_Collect_eq] is [iff], so every method reads a membership in a
   set former both ways: the plain former, the former of an expression
   (under an image too) and the tupled former.  The tableau and the
   classical engines have no simpset, and without the formers'
   [set_former] readings each membership was an atom to them. *)
val seed_former_goals : Abbrev.goal list =
  [([], ``(seed_former_x : 'a) IN {y | seed_former_p y} ==>
          seed_former_p seed_former_x``),
   ([], ``seed_former_p seed_former_x ==>
          (seed_former_x : 'a) IN {y | seed_former_p y}``),
   ([], ``(seed_former_x : 'b) IN
            IMAGE (seed_former_f : 'a -> 'b) {y | seed_former_p y} ==>
          ?z. seed_former_p z /\ seed_former_x = seed_former_f z``),
   ([], ``(?z. seed_former_p z /\ seed_former_x = seed_former_f z) ==>
          (seed_former_x : 'b) IN
            IMAGE (seed_former_f : 'a -> 'b) {y | seed_former_p y}``),
   ([], ``(seed_former_x : 'b) IN
            {(seed_former_f : 'a -> 'b) y | seed_former_p y} ==>
          ?z. seed_former_p z /\ seed_former_x = seed_former_f z``),
   ([], ``seed_former_p seed_former_z ==>
          (seed_former_f : 'a -> 'b) seed_former_z IN
            {seed_former_f y | seed_former_p y}``),
   ([], ``(a, b) IN {(x, y) | (seed_former_q : 'a -> 'b -> bool) x y} ==>
          seed_former_q a b``),
   ([], ``(seed_former_q : 'a -> 'b -> bool) a b ==>
          (a, b) IN {(x, y) | seed_former_q x y}``),
   ([], ``(seed_former_v : 'c) IN
            {(seed_former_g : 'a -> 'b -> 'c) x y | seed_former_q x y} ==>
          ?a b. seed_former_q a b /\ seed_former_v = seed_former_g a b``),
   ([], ``(?a b. seed_former_q a b /\
                 (seed_former_v : 'c) = seed_former_g a b) ==>
          seed_former_v IN
            {(seed_former_g : 'a -> 'b -> 'c) x y | seed_former_q x y}``)]

val _ =
  check
    ("each classical method reads a set former's membership",
     fn () =>
       List.all
         (fn tactic => List.all (closes_within 20 tactic) seed_former_goals)
         [tableauLib.BLAST_TAC [], classicalLib.FAST_TAC [],
          clasimpLib.AUTO_TAC []])

(* A supplied rule is read as the goal is: its premise below is the
   membership the goal's hypothesis reads as. *)
val seed_former_rule =
  Tactical.prove
    (``!n : num. n IN {m | m < 3} ==> n < 4``,
     Tactical.THEN (bossLib.simp [], bossLib.DECIDE_TAC))

val _ =
  check
    ("a supplied rule's premise in a set former meets the goal",
     fn () =>
       List.all
         (fn tactic =>
            closes_within 20 (tactic [seed_former_rule])
              ([], ``(seed_former_n : num) < 3 ==> seed_former_n < 4``))
         [tableauLib.BLAST_TAC, classicalLib.FAST_TAC])

(* The set itself is the witness. Reducing the conclusion to a formula
   about the pair alone loses the set before the rule meets the goal. *)
local
  open pred_setTheory
  val _ = List.app Theory.new_constant
    [("edge", ``:num -> num -> bool``),
     ("colour", ``:num -> num -> bool``),
     ("triangle", ``:num -> num -> num -> bool``),
     ("shade", ``:num -> num -> num -> bool``)]
  val painted = Definition.new_definition
    ("painted_def", ``painted x y <=> edge x y /\ colour x y``)
  val shaded = Definition.new_definition
    ("shaded_def", ``shaded x y z <=> triangle x y z /\ shade x y z``)
  fun rule def t = Tactical.prove
    (t, simpLib.SIMP_TAC boolSimps.bool_ss
          [GSPECIFICATION, pairTheory.EXISTS_PROD, pairTheory.UNCURRY_DEF,
           pairTheory.PAIR_EQ, def])
  val pair = rule painted
    ``!x y. painted x y ==> (x,y) IN {(a,b) | edge a b /\ painted a b}``
  val diagonal = rule painted
    ``!x. painted x x ==> (x,x) IN {(a,b) | edge a b /\ painted a b}``
  val plain = rule painted
    ``!x. painted x x ==> x IN {a | edge a a /\ painted a a}``
  val denied = Thm.GEN ``x:num``
    (Drule.CONTRAPOS (Thm.SPEC ``x:num`` plain))
  val triple = rule shaded
    ``!x y z. shaded x y z ==>
              (x,y,z) IN {(a,b,c) | triangle a b c /\ shaded a b c}``
in
val _ = check
  ("BLAST takes a pair comprehension from a supplied introduction",
   fn () => closes_within 20
     (tableauLib.BLAST_TAC [clasetLib.Intro pair])
     ([``painted a b``], ``?s. (a:num,b:num) IN s /\
                                !x y. (x,y) IN s ==> edge x y``))
val _ = check
  ("SAFE matches a tuple against a comprehension of known facts",
   fn () => solved (classicalLib.SAFE_TAC [])
     ``edge a b /\ colour a b ==>
       (a,b) IN {(x,y) | edge x y /\ colour x y}``)
val _ = check
  ("BLAST uses an implication's guard at a repeated component",
   fn () => closes_within 20
     (tableauLib.BLAST_TAC [clasetLib.Intro diagonal])
     ([], ``painted a a ==>
            ?s. (a,a) IN s /\ !x y. (x,y) IN s ==> edge x y``))
val _ = check
  ("BLAST uses a denied membership to find a set",
   fn () => closes_within 20
     (tableauLib.BLAST_TAC [clasetLib.Dest denied])
     ([], ``painted a a ==> ?s. a IN s /\ !x. x IN s ==> edge x x``))
val _ = check
  ("AUTO keeps the set named by a guarded membership rule",
   fn () => List.all (fn rule => closes_within 20
     (clasimpLib.AUTO_TAC [rule])
     ([], ``painted a a ==> ?s. a IN s /\ !x. x IN s ==> edge x x``))
     [clasetLib.Intro plain, clasetLib.Dest denied, clasetLib.SIntro plain])
val _ = check
  ("A safe membership rule supplies a set before it is read as a formula",
   fn () => List.all (fn tactic => closes_within 20
     (tactic [clasetLib.SIntro pair])
     ([], ``painted a b ==>
            ?s. (a,b) IN s /\ !x y. (x,y) IN s ==> edge x y``))
     [classicalLib.FAST_TAC, classicalLib.SLOW_TAC, tableauLib.BLAST_TAC])
val _ = check
  ("BLAST takes a triple comprehension from a stored introduction",
   fn () =>
     let val cs = clasetLib.add_rule
           {kind = clasetRules.Intro, safe = false, prio = NONE}
           ("triples", triple) (clasetLib.the_claset ())
     in closes_within 20 (tableauLib.CS_BLAST_TAC cs [])
          ([``shaded a b c``],
           ``?s. (a:num,b:num,c:num) IN s /\
                 !x y z. (x,y,z) IN s ==> triangle x y z``)
     end)
end

(* The safe methods read a membership in a former too: CLARIFY leaves
   the predicate itself as the assumption. *)
val _ =
  check
    ("CLARIFY reads a membership in a plain former",
     fn () =>
       case total
              (fn goal =>
                 Tactical.VALID (classicalLib.CLARIFY_TAC []) goal
                   (Context.snapshot ()))
              ([], ``(seed_former_x : 'a) IN {y | seed_former_p y} ==>
                     seed_former_r seed_former_x``)
       of
           SOME ([(assumptions, _)], _) =>
             List.exists
               (aconv ``seed_former_p (seed_former_x : 'a) : bool``)
               assumptions
         | _ => false)

(* The tactics that return goals keep the formers the user wrote: only a
   membership in a former is read, the step Isabelle's clarify takes
   through [mem_Collect_eq] [iff], so [x IN {y | y < n}] comes back as
   [x < n] while [FINITE {x | x < n}] comes back as it was given, for a
   later step stated about the former to meet.  A membership inside a
   former that is not itself a membership stays as written with it. *)
val seed_former_residues : (Abbrev.goal * Abbrev.goal list) list =
  [(([], ``FINITE {x | x < (seed_former_n : num)} /\ seed_former_b ==>
           seed_former_c``),
    [([``FINITE {x | x < (seed_former_n : num)}``],
      ``seed_former_c : bool``)]),
   (([], ``(seed_former_m : num) IN {y | y < seed_former_n} ==>
           seed_former_s seed_former_m``),
    [([``(seed_former_m : num) < seed_former_n``],
      ``(seed_former_s : num -> bool) seed_former_m``)]),
   (([], ``(seed_former_m : num) IN {y | y < seed_former_n} /\
           FINITE {y | y < seed_former_n} ==>
           seed_former_s seed_former_m``),
    [([``FINITE {y | y < (seed_former_n : num)}``,
       ``(seed_former_m : num) < seed_former_n``],
      ``(seed_former_s : num -> bool) seed_former_m``)]),
   (([], ``(seed_former_u : (num -> bool) -> bool)
             {y | y IN {z | z < seed_former_n}} ==>
           seed_former_c``),
    [([``(seed_former_u : (num -> bool) -> bool)
           {y | y IN {z | z < seed_former_n}}``],
      ``seed_former_c : bool``)])]

fun same_goals left right =
  Lib.list_eq
    (fn (assumptions, conclusion) => fn (assumptions', conclusion') =>
       Lib.list_eq aconv assumptions assumptions' andalso
       aconv conclusion conclusion')
    left right

val _ =
  check
    ("SAFE, CLARIFY and STEP keep a former outside a membership as " ^
     "written",
     fn () =>
       List.all
         (fn tactic =>
            List.all
              (fn (goal, residue) =>
                 case total
                        (fn goal =>
                           Tactical.VALID tactic goal (Context.snapshot ()))
                        goal
                 of
                     SOME (goals, _) => same_goals goals residue
                   | NONE => false)
              seed_former_residues)
         [classicalLib.SAFE_TAC [], classicalLib.CLARIFY_TAC [],
          classicalLib.STEP_TAC []])

(* A set former reached in the middle of a search is read the way the
   goal's own atoms are: [P x] among the hypotheses is the membership
   [x IN P], and so is the [P b] of the former once [x] is put for [b]. *)
val _ =
  check
    ("a set former the search reaches reads as the goal is spelt",
     fn () =>
       closes_within 20 (tableauLib.BLAST_TAC [])
         ([], ``(x : 'a) IN A /\ P x ==>
                x IN ((\b. b IN A /\ P b) INTER (\b. b IN A))``))

(* src/HOL/Complete_Lattices.thy:793,802,871,874 @ f7e02b7e.  Neither
   goal is a corpus entry.  The tableau has no simpset, so without the
   intersections' rules a membership in one is an atom it can only carry
   along. *)
val _ =
  check
    ("an intersection membership is taken apart by the search",
     fn () =>
       List.all
         (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``(item : 'a) IN BIGINTER sos ==> s IN sos ==> item IN s``),
          ([], ``(!index. index IN sos ==> (item : 'a) IN f index) ==>
                 item IN BIGINTER (IMAGE f sos)``)])

(* src/HOL/Set.thy:598-601 @ f7e02b7e.  Neither goal is a corpus entry.
   Isabelle states UNIV_I as [simp] and declares the classical half on a
   line of its own as an unsafe [intro] -- "unsafe makes it less likely
   to cause problems".  Safe, it fires on any [item IN unknown] and
   settles the unknown on the universe before the branch's other goals
   are looked at, which is search the safe layer is not entitled to do;
   so the membership survives SAFE_TAC and the search still closes it. *)
val seed_univ_goal : Abbrev.goal =
  ([], ``(seed_univ_item : 'a) IN univ(:'a)``)

val _ =
  check
    ("the universe membership is a search step and not a safe one",
     fn () =>
       not (closes_within 20 (classicalLib.SAFE_TAC []) seed_univ_goal)
       andalso closes_within 20 (tableauLib.BLAST_TAC []) seed_univ_goal)

(* src/HOL/Set.thy:886,896 @ f7e02b7e.  Neither goal is a corpus entry.
   Isabelle introduces an image membership with [image_eqI], an unsafe
   [intro], and eliminates one with [imageE] [elim!].  The safe step
   before a search must leave the membership alone, so search can choose
   an element. Standalone SAFE and CLARIFY may return the existential
   instead (checked above), but do not choose its witness either. *)
val seed_image_goal : Abbrev.goal =
  ([], ``(seed_image_y : 'b) IN
         IMAGE (seed_image_f : 'a -> 'b) seed_image_s``)

val _ =
  check
    ("safe steps leave an image membership intact for search",
     fn () =>
       let
         val cs = clasetLib.the_claset ()
         fun unchanged tactic =
           within 20
             (fn NONE => true
               | SOME (goals, _) =>
                   boolSyntax.goals_eq goals [seed_image_goal])
             tactic seed_image_goal
       in
         List.all unchanged
           [classicalLib.SAFE_STEP_TAC [], classicalLib.CLARIFY_STEP_TAC [],
            NTactical.DETERM (classicalLib.CS_SAFE_TAC_BEFORE_SEARCH NONE cs),
            NTactical.DETERM
              (classicalLib.CS_CLARIFY_TAC_BEFORE_SEARCH NONE cs)]
       end)

val _ =
  check
    ("an image membership among the assumptions names its element",
     fn () =>
       case Tactical.VALID (classicalLib.SAFE_TAC [])
              ([], ``(seed_image_y : 'b) IN
                       IMAGE (seed_image_f : 'a -> 'b) seed_image_s ==>
                     seed_image_p seed_image_y``)
              (Context.snapshot ()) of
           ([([assumption], conclusion)], _) =>
             is_comb conclusion andalso
             aconv (rator conclusion) ``seed_image_p : 'b -> bool`` andalso
             aconv (rand assumption) ``seed_image_s : 'a -> bool`` andalso
             aconv (rand conclusion)
               (mk_comb (``seed_image_f : 'a -> 'b``,
                         rand (rator assumption)))
         | _ => false)

(* src/HOL/Orderings.thy:620-658 @ f7e02b7e.  Isabelle's order solver
   takes the axioms off the linorder class; the translation states them
   as a premise about the relation instead, and a conditional rewrite
   whose side condition is [transitive R] is then offered a condition it
   cannot discharge from the premise sitting beside it.  What the seed
   reaches is the simplifier's own condition solver, which has the simp
   rules and no classical search, so the check goes through SIMP_CONV: a
   check through AUTO_TAC says nothing, the search proving the
   decomposition outright with the seed withheld.  Neither the rule nor
   the goal is a corpus entry, and the rule is assumed rather than
   proved because its content is irrelevant -- only its side condition
   is under test. *)
val order_side_condition_rule =
  Thm.ASSUME
    ``!R : 'a -> 'a -> bool.
        relation$transitive R ==> (order_seed_p R <=> order_seed_q R)``

val order_side_condition_goal =
  ``!R : 'a -> 'a -> bool.
      relation$WeakLinearOrder R ==> (order_seed_p R <=> order_seed_q R)``

val _ =
  check
    ("an order premise discharges an order side condition",
     fn () =>
       let
         val rewritten =
           simpLib.SIMP_CONV (clasimpLib.clasimp_ss ())
             [order_side_condition_rule] order_side_condition_goal
       in
         Term.aconv (boolSyntax.rhs (Thm.concl rewritten)) boolSyntax.T
       end
       handle Conv.UNCHANGED => false)

(* src/HOL/Orderings.thy:620-658 @ f7e02b7e.  The check above is the
   rewrite route, where the simplifier's own condition solver discharges
   a side condition.  This is the other route the components' [dest]
   declaration is for: a rule the search applies asks for the component
   as a premise of its own, and a premise is not a subterm of the goal,
   so no rewrite of the assumptions reaches it.  With the components
   declared to the simpset alone the goal below stays open.  Neither the
   rule nor the goal is a corpus entry, and as above the rule's content
   is irrelevant -- only its order premise is under test -- so the two
   predicates it is stated over are defined here and declared nowhere. *)
val order_seed_carried_def =
  Definition.new_definition
    ("order_seed_carried_def",
     ``order_seed_carried (R : 'a -> 'a -> bool) (x : 'a) = T``)

val order_seed_targeted_def =
  Definition.new_definition
    ("order_seed_targeted_def",
     ``order_seed_targeted (R : 'a -> 'a -> bool) (x : 'a) = T``)

val order_premise_rule =
  Tactical.prove
    (``!R : 'a -> 'a -> bool. !x : 'a.
         relation$transitive R ==>
         order_seed_carried R x ==> order_seed_targeted R x``,
     Rewrite.REWRITE_TAC [order_seed_targeted_def])

val order_premise_goal : Abbrev.goal =
  ([``relation$WeakLinearOrder (order_seed_le : 'a -> 'a -> bool)``,
    ``order_seed_carried (order_seed_le : 'a -> 'a -> bool)
        order_seed_a``],
   ``order_seed_targeted (order_seed_le : 'a -> 'a -> bool)
       order_seed_a``)

val _ =
  check
    ("an order premise reaches a rule's own premise",
     fn () =>
       let
         val spec =
           {kind = clasetRules.Dest, safe = false, prio = NONE}
         val () =
           clasetLib.temp_add_rule spec
             ("order_seed_premise_rule", order_premise_rule)
         val closed =
           closes_within 20 (clasimpLib.FASTFORCE_TAC [])
             order_premise_goal
         val () = clasetLib.temp_delrule "order_seed_premise_rule"
       in
         closed
       end)

(* A datatype and relation defined by a client.  The definition stays
   opaque to search; only a temporary dest rule exposes its consequence,
   and deleting the rule makes it opaque again. *)
val _ = Datatype.Datatype `extension_node =
  ExtensionStart | ExtensionEnd`

val extension_edge_def =
  Definition.new_definition
    ("extension_edge_def",
     ``extension_edge (x : extension_node) y <=>
         x = ExtensionStart /\ y = ExtensionEnd``)

val extension_edge_dest =
  Tactical.prove
    (``!x y : extension_node.
         extension_edge x y ==> y = ExtensionEnd``,
     simpLib.SIMP_TAC boolSimps.bool_ss [extension_edge_def])

val extension_edge_goal : Abbrev.goal =
  ([``extension_edge (a : extension_node) b``],
   ``(b : extension_node) = ExtensionEnd``)

val _ =
  check
    ("a client datatype and relation use temporary search declarations",
     fn () =>
       let
         val tactic = clasimpLib.FASTFORCE_TAC []
         val opaque = not (closes_within 20 tactic extension_edge_goal)
         val spec =
           {kind = clasetRules.Dest, safe = false, prio = NONE}
         val () =
           clasetLib.temp_add_rule spec
             ("extension_edge_dest", extension_edge_dest)
         val declared = closes_within 20 tactic extension_edge_goal
         val () = clasetLib.temp_delrule "extension_edge_dest"
       in
         opaque andalso declared andalso
         not (closes_within 20 tactic extension_edge_goal)
       end)

(* src/HOL/List.thy:1879,2015-2018,2377,2386,1873 @ f7e02b7e.  None
   of the goals below is a corpus entry, and none is one of the rules:
   each indexes a list built by a constructor the seeds push an
   index through, and then asks something the arithmetic settles.
   Excluding the seeds leaves every one of them with the index and the
   constructor side by side. *)
val _ =
  check
    ("the indexing seed views are usable",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!f xs index. index < LENGTH xs ==>
                  EL index (MAP f (MAP f xs)) = f (f (EL index xs))``),
          ([], ``!xs item index.
                  index < LENGTH xs ==>
                  EL index (LUPDATE item index xs) = item``),
          ([], ``!xs count index.
                  index < count ==> count <= LENGTH xs ==>
                  EL index (TAKE count xs) = EL index xs``),
          ([], ``!xs count index.
                  index + count < LENGTH xs ==>
                  EL index (DROP count xs) = EL (index + count) xs``),
          ([], ``!xs item ys.
                  EL (LENGTH xs) (xs ++ item::ys) = item``)])

(* src/HOL/List.thy @ f7e02b7e, [take_append] and [drop_append].
   Neither goal is a corpus entry and neither is one of the rules: each
   cuts an append at exactly the left list's length and maps over what
   is left, and pushing the cut through the append is what the two do.
   The halves the push leaves are already ambient -- TAKE_LENGTH_ID and
   DROP_LENGTH_NIL are simp -- so these two goals pin these two rules
   and nothing else. *)
val _ =
  check
    ("take and drop reach through an append",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!f xs ys. MAP f (TAKE (LENGTH xs) (xs ++ ys)) = MAP f xs``),
          ([], ``!f xs ys. MAP f (DROP (LENGTH xs) (xs ++ ys)) = MAP f ys``)])

(* src/HOL/List.thy @ f7e02b7e, the takeWhile primrec.  Neither goal is
   a corpus entry and neither is the rule: each walks a list past a
   prefix its predicate accepts.  The second states both halves of the
   decomposition, and only the takeWhile half is missing without the
   seed -- dropWhile_def is ambient either way. *)
val _ =
  check
    ("the prefix a predicate accepts reduces like the suffix",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!P x y zs. P x /\ ~P y ==>
                  takeWhile P (x::y::zs) = [x]``),
          ([], ``!P x ys. P x ==>
                  takeWhile P (x::ys) ++ dropWhile P (x::ys) =
                  x::(takeWhile P ys ++ dropWhile P ys)``)])

(* src/HOL/List.thy @ f7e02b7e, [take_all] and [drop_all]: the same cut
   where the bound is a length comparison rather than the length
   itself, which is where the ambient unconditional forms stop.  Both
   goals put the cut under a function, so the reduction has to happen
   as a rewrite: DROP_EQ_NIL is ambient and would settle [DROP n xs =
   []] posed as a goal, but it cannot rewrite the drop under a fold. *)
val _ =
  check
    ("a length bound cuts a take and a drop short",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!f xs n. LENGTH xs <= n ==> MAP f (TAKE n xs) = MAP f xs``),
          ([], ``!f a xs n. LENGTH xs <= n ==> FOLDL f a (DROP n xs) = a``)])

(* src/HOL/List.thy @ f7e02b7e, the declared results about the two
   walks: a dropWhile crosses an append by which half stops it, a
   takeWhile and a dropWhile put the list back together, and each walk
   reaching its own end reads as a statement about every element.  None
   of the five goals is a corpus entry, and each is stated over one of
   the five rules. *)
val _ =
  check
    ("a walk down a list survives an append and reads back",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!P xs ys. EVERY P xs ==>
                  LENGTH (dropWhile P (xs ++ ys)) =
                  LENGTH (dropWhile P ys)``),
          ([], ``!P xs (f:'a list -> 'b).
                  f (takeWhile P xs ++ dropWhile P xs) = f xs``),
          ([], ``!P xs ys. EXISTS ($~ o P) xs ==>
                  LENGTH (dropWhile P (xs ++ ys)) =
                  LENGTH (dropWhile P xs) + LENGTH ys``),
          ([], ``!P x xs. takeWhile P (x::xs) = x::xs ==> P x``),
          ([], ``!P xs. dropWhile P xs <> [] ==>
                  ?e. MEM e xs /\ ~P e``)])

(* src/HOL/List.thy @ f7e02b7e, [hd_in_set].  Neither goal is a corpus
   entry and neither is the rule: each carries a fact about every
   element of a list and has to read it off at the head, which is the
   step the declaration supplies -- the simplifier's condition solver
   discharges [MEM (HD l) l] from the list being non-empty and the
   element fact then applies.  The second goal reaches the same place
   through a disjunction, where the non-emptiness is what the other
   disjunct denies. *)
val _ =
  check
    ("a fact about every element reaches the head",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!P xs. (!e. MEM e (xs:'a list) ==> ~P e) ==> xs <> [] ==>
                   ~P (HD xs)``),
          ([], ``!P xs. (!e. MEM e (xs:'a list) ==> ~P e) ==>
                   xs = [] \/ ~P (HD xs)``),
          ([], ``!P xs. EVERY P (xs:'a list) /\ xs <> [] ==> P (HD xs)``)])

(* src/HOL/List.thy @ f7e02b7e, [hd_replicate].  The goal is not a corpus
   entry and is not the rule: the walk stops at the first element its
   predicate rejects, which the given characterisation reads as the list
   being empty or its head being rejected.  The count is a variable, so
   no REPLICATE clause reduces and only the declaration says what that
   head is. *)
val _ =
  check
    ("the head of a replicate is the element it repeats",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [listTheory.takeWhile_eq_nil])
         ([], ``!P n x. n <> 0 /\ ~P x ==>
                  takeWhile P (REPLICATE n (x:'a)) = []``))

(* src/HOL/List.thy:2559 @ f7e02b7e, [set_takeWhileD]'s second half.
   Neither goal is the rule: the first carries the predicate across a
   monotone implication, the second meets it with a FILTER against the
   negation, and both stop at [MEM y (takeWhile P xs)] with the
   predicate out of reach.  The rule's companion, membership in the
   list, is not needed by either. *)
val _ =
  check
    ("what a walk kept satisfies the predicate it walked by",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!P Q xs y.
                   (!z. P z ==> Q z) /\ MEM y (takeWhile P (xs:'a list)) ==>
                   Q y``),
          ([], ``!P xs y.
                   MEM y (takeWhile P (xs:'a list)) /\
                   MEM y (FILTER ($~ o P) xs) ==> F``)])

(* src/HOL/List.thy:1665,1684,1687 @ f7e02b7e, [filter_append] with
   [filter_False] and [filter_True].  Neither goal is a corpus entry and
   neither is a rule: each splits a filter at an append and then has to
   settle one half from what the context says about its elements, which
   is the step the collapse rules supply.  The first reads the left half
   away, the second keeps the right half whole. *)
val _ =
  check
    ("a filter splits at an append and each half is settled",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!P xs ys. (!e. MEM e (xs:'a list) ==> ~P e) ==>
                   FILTER P (xs ++ ys) = FILTER P ys``),
          ([], ``!P xs ys. (!e. MEM e (ys:'a list) ==> P e) ==>
                   FILTER P (xs ++ ys) = FILTER P xs ++ ys``),
          ([], ``!P xs ys. EVERY P (ys:'a list) ==>
                   FILTER P (xs ++ ys) = FILTER P xs ++ ys``)])

(* src/HOL/List.thy:2296 @ f7e02b7e, [take_take], with the [min]
   absorptions of src/HOL/Lattices.thy:556.  The goal is not a corpus
   entry and is not a rule: two takes in a row have to become one, and
   the length that decides which one needs the comparison between them
   settled. *)
val _ =
  check
    ("a take of a take is the shorter take",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!n m l. TAKE n (TAKE (n + m) (l : 'a list)) = TAKE n l``))

(* src/HOL/Nat.thy:2635 @ f7e02b7e, [diff_diff_left].  The goal is not
   a corpus entry and is not the rule: the same two subtrahends are
   taken off in the two orders, under a list operation that no
   arithmetic decision procedure sees into, so the subtractions have to
   be combined before the AC rule the source method names can reach
   them. *)
val _ =
  check
    ("two subtractions are one and their order stops mattering",
     fn () =>
       closes_within 20
         (clasimpLib.AUTO_TAC [arithmeticTheory.ADD_COMM])
         ([], ``!n l. TAKE (LENGTH (l : 'a list) - n - 1) l =
                        TAKE (LENGTH l - 1 - n) l``))

(* src/HOL/Nat.thy:758 @ f7e02b7e, [Suc_diff_1].  The goal is not a
   corpus entry and is not the rule: the successor of the predecessor
   sits under a predicate no arithmetic decision procedure sees into,
   so only a rewrite whose condition the context settles meets the
   conclusion. *)
val _ =
  check
    ("a positive number's predecessor has the number as successor",
     fn () =>
       closes_within 20 (clasimpLib.CLARSIMP_TAC [])
         ([], ``!(predicate : num -> bool) n.
                  0 < n ==> predicate (SUC (n - 1)) ==> predicate n``))

val _ =
  check
    ("a natural difference vanishes under a known bound",
     fn () =>
       List.all
         (fn tac => List.all (solved tac)
           [``(x:num) < y /\ P (x - y) ==> P 0``,
            ``(a:num) < b /\ c < d ==> a - b = c - d``,
            ``(x:num) <= y ==> y <= z ==> f (x - z) = (f 0:num)``])
         [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC [],
          clasimpLib.FASTFORCE_TAC [],
          clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) []])

(* src/HOL/List.thy:2258 @ f7e02b7e, [length_take], with
   [min_less_iff_conj] of src/HOL/Lattices.thy:573.  The goal is not a
   corpus entry and is not a rule: an index known only to be inside a
   take has to be read as inside both the list and the take's length
   before the rule that pushes the index through the take can fire. *)
val _ =
  check
    ("an index inside a take reaches the list it was taken from",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!n index l.
                  index < LENGTH (TAKE n (l : 'a list)) ==>
                  EL index (TAKE n l) = EL index l``))

(* src/HOL/List.thy:2305 @ f7e02b7e, [drop_drop].  The goal is not a
   corpus entry and is not the rule: two drops in a row are one drop of
   the sum, and only then does the order they were taken in stop
   mattering. *)
val _ =
  check
    ("a drop of a drop does not depend on the order",
     fn () =>
       closes_within 20
         (clasimpLib.AUTO_TAC [arithmeticTheory.ADD_COMM])
         ([], ``!n m l. DROP n (DROP m (l : 'a list)) =
                          DROP m (DROP n l)``))

(* src/HOL/List.thy:1375 @ f7e02b7e, [set_map].  The goal is not a
   corpus entry and is not the rule: what is known about the mapped
   list's elements is a property of the image, which is reached only
   once the element the image came from has been named. *)
val _ =
  check
    ("an element of a mapped list is the image of one of its own",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : num list) y. MEM y (MAP SUC xs) ==> y <> 0``))

(* src/HOL/List.thy:1548 @ f7e02b7e, [set_concat].  The goal is not a
   corpus entry and is not the rule: a claim about every inner list is
   read off one about the flattened one, which needs the inner list an
   element sits in to be named. *)
val _ =
  check
    ("what the flattened list omits every inner list omits",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xss : num list list).
                  ~MEM 0 (FLAT xss) ==>
                  !ys. MEM ys xss ==> ~MEM 0 ys``) andalso
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xss : num list list).
                  ~MEM 0 (FLAT xss) ==> EVERY (\ys. ~MEM 0 ys) xss``))

(* src/HOL/List.thy:1548 @ f7e02b7e, [set_concat] where what it reads is
   a set rather than a membership.  The goal is not a corpus entry and
   is not the rule: the flattened list stands under a function of sets,
   with no membership around it, so the two sides meet only once the
   flattened list is read as the union it is.  The tactic is
   simplification alone, the rule being a rewrite. *)
val _ =
  check
    ("a flattened list standing as a set is read as a union",
     fn () =>
       closes_within 20
         (clasimpLib.asm_full_simp (BasicProvers.srw_ss ()) [])
         ([], ``!(xss : 'a list list) (measure : 'a set -> num).
                  measure (set (FLAT xss)) =
                  measure (BIGUNION (IMAGE set (set xss)))``))

(* src/HOL/List.thy:2786 @ f7e02b7e, [zip_append].  The goal is not a
   corpus entry and is not the rule: two lists sharing a prefix are
   zipped and the pairs read off, and a pair is one of the shared
   prefix's or one of the tails' only once the zip comes apart there.
   The tactic is simplification alone, the rule being a rewrite.  It is
   read at the pairs rather than at the length: a length reduces
   through MIN without the zip ever coming apart. *)
val _ =
  check
    ("a zip of two appends with equal prefixes comes apart",
     fn () =>
       closes_within 20
         (clasimpLib.asm_full_simp (BasicProvers.srw_ss ()) [])
         ([], ``!(xs : 'a list) ys zs pair.
                  MEM pair (ZIP (xs ++ ys, xs ++ zs)) <=>
                  MEM pair (ZIP (xs, xs)) \/ MEM pair (ZIP (ys, zs))``))

(* src/HOL/List.thy:1375,1548 @ f7e02b7e, the two together.  The goal is
   not a corpus entry and is not either rule: the pair has to be placed
   in the inner list its first component builds, and that list in the
   flattened one. *)
val _ =
  check
    ("a pair of elements sits in the list of their pairings",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : 'a list) (ys : 'b list) a b.
                  MEM a xs /\ MEM b ys ==>
                  MEM (a, b) (FLAT (MAP (\x. MAP (\y. (x, y)) ys) xs))``))

(* src/HOL/List.thy:1378 @ f7e02b7e, [set_filter].  The goal is not a
   corpus entry and is not the rule: what the context states about the
   list's own elements is stated the source's way round, and only a
   filtered membership read the same way round meets it.  The tactic is
   simplification alone, a search being free to reorder the conjunction
   the check is about. *)
val _ =
  check
    ("a filtered membership is read the way the source states it",
     fn () =>
       closes_within 20
         (clasimpLib.asm_full_simp (BasicProvers.srw_ss ()) [])
         ([], ``!(xs : num list) P Q.
                  (!x. MEM x xs /\ P x <=> Q x) ==>
                  !y. MEM y (FILTER P xs) ==> Q y``))

(* src/HOL/List.thy:1107,1116 @ f7e02b7e, [map_map] and [map_eq_conv].
   The goal is not a corpus entry and is not either rule: the two sides
   walk the list a different number of times, so the fusion has to
   happen before the mapped functions can be compared, and comparing
   them is a step of its own -- as whole functions they are two
   different lambdas.  The pair is there because the elements the
   functions are compared on have to be taken apart before either
   lambda evaluates. *)
val _ =
  check
    ("a map of a map meets a single map through its elements",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : ('a # 'b) list) (f : 'c -> 'd) (g : 'a -> 'c).
                  MAP (\(a, b). f a) (MAP (\(a, b). (g a, b)) xs) =
                  MAP (\(a, b). f (g a)) xs``))

(* The predecessor's two spellings.  The goal is not a corpus entry and
   is not the rule: it is the split of a list at one index, written
   [PRE n] on the side a HOL4 rule would write it and [n - 1] on the
   side a translated goal would, and the rule that puts the halves back
   together needs the two indices to be one term. *)
val _ =
  check
    ("a list splits at an index written both ways",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : 'a list) n.
                  TAKE (PRE n) xs ++ DROP (n - 1) xs = xs``))

(* src/HOL/List.thy:1856 @ f7e02b7e, [nth_Cons_pos].  The goal is not a
   corpus entry and is not the rule: the list is a singleton appended
   to the rest, so the append has to be walked into a cons before the
   rule can reach the index at all, and the index is then read on the
   source's side in the spelling the rule does not use. *)
val _ =
  check
    ("an index reaches past a singleton appended to a list",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : 'a list) x n.
                  0 < n ==> EL n ([x] ++ xs) = EL (n - 1) xs``))

(* src/HOL/List.thy:1249 @ f7e02b7e, [rev_append].  Neither goal is a
   corpus entry and neither is the rule: the first needs the reversal
   moved past the append before the supplied fold law reaches the
   append underneath it, the second before the ambient involution
   reaches the reversal.  The tactic is the simplifier alone, which is
   what the source declares the rule to. *)
val _ =
  let
    val simplify =
      clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
        [rich_listTheory.FOLDL_APPEND]
  in
    check
      ("a reversal is moved past an append",
       fn () =>
         List.all
           (closes_within 20 simplify)
           [([], ``!(xs : 'a list) ys f e.
                     FOLDL f e (REVERSE (xs ++ ys)) =
                     FOLDL f (FOLDL f e (REVERSE ys)) (REVERSE xs)``),
            ([], ``!(xs : 'a list) ys.
                     REVERSE (REVERSE xs ++ ys) = REVERSE ys ++ xs``)])
  end

(* src/HOL/List.thy:2094,2134 @ f7e02b7e, [butlast_snoc] and
   [append_butlast_last_id].  Neither goal is a corpus entry and
   neither is a rule: the first reads a front off under a REVERSE, the
   second puts a list back together under a further append.  HOL4
   states the pair on SNOC and keeps [SNOC_APPEND] out of the simpset,
   so a front of an append reduces only once the append spelling is
   declared. *)
val _ =
  check
    ("a front and a last are read off an append",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!(xs : 'a list) x. REVERSE (FRONT (xs ++ [x])) = REVERSE xs``),
          ([], ``!(ys : 'a list) x.
                   ys <> [] ==> FRONT ys ++ [LAST ys] ++ [x] = ys ++ [x]``)])

(* src/HOL/List.thy:5938 @ f7e02b7e, [sorted_wrt_take] and
   [sorted_wrt_drop].  Neither goal is a corpus entry and neither is a
   rule: the first takes a segment of a segment, so it needs both rules
   composed, and the second has to strip a head off the sorted list
   before either rule reaches it. *)
val _ =
  check
    ("a segment of a sorted list is sorted",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!le (xs : 'a list) count.
                   SORTED le xs ==> SORTED le (TAKE count (DROP count xs))``),
          ([], ``!le (xs : 'a list) x count.
                   SORTED le (x::xs) ==> SORTED le (DROP count xs)``)])

(* [adjacent_thm] settles a pair that is the head of the list, and
   [adjacent_iff] is what walks one further in.  The goal below asks for
   a pair one place beyond the head of a list with an arbitrary tail, so
   it needs the walk and not the head equation. *)
val _ =
  check
    ("an adjacent pair one place past the head of a list is found",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : 'a list) x y z. adjacent (x::y::z::xs) y z``))

(* A null and an empty list are one thing to Isabelle's simpset and
   two to HOL4's ambient one.  The goal below states a hypothesis with one
   spelling and its conclusion with the other, so it closes only if the
   step between them is declared. *)
val _ =
  check
    ("a null list meets a list stated empty",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!(xs : 'a list) (ys : 'a list).
                  NULL xs /\ LENGTH ys = LENGTH xs ==> ys = []``))

(* src/HOL/List.thy:1375,1548 and src/HOL/Set.thy:896 @ f7e02b7e.
   Neither goal is a corpus entry.  A membership in a flattened map is
   two decompositions deep, and MEM_MAP_CASES_AUTO is declared safe
   there, as Isabelle declares [imageE] [elim!]: the decompositions are
   taken in the safe cascade and spend no stage of the classical leg,
   so AUTO_TAC's two stages are still there for the implication beyond
   them.  Declared an ordinary dest rule, each decomposition would spend
   a stage, the bound would run out before the implication is reached,
   and the second goal would be left open.  The first goal asks for
   nothing past the decompositions and closes under either class; it
   marks the boundary. *)
val _ =
  check
    ("a flattened mapped membership decomposes without spending a stage",
     fn () =>
       List.all
         (closes_within 20 (clasimpLib.AUTO_TAC []))
         [([], ``!(seed_flat_lists : 'a list list)
                   (seed_flat_f : 'a -> 'b) seed_flat_p seed_flat_y.
                   (!xs x. MEM xs seed_flat_lists /\ MEM x xs ==>
                           seed_flat_p (seed_flat_f x)) /\
                   MEM seed_flat_y
                     (FLAT (MAP (MAP seed_flat_f) seed_flat_lists)) ==>
                   seed_flat_p seed_flat_y``),
          ([], ``!(seed_flat_lists : 'a list list)
                   (seed_flat_f : 'a -> 'b) seed_flat_p seed_flat_q
                   seed_flat_y.
                   (!b. seed_flat_p b ==> seed_flat_q b) /\
                   (!xs x. MEM xs seed_flat_lists /\ MEM x xs ==>
                           seed_flat_p (seed_flat_f x)) /\
                   MEM seed_flat_y
                     (FLAT (MAP (MAP seed_flat_f) seed_flat_lists)) ==>
                   seed_flat_q seed_flat_y``)])

(* src/HOL/Complete_Lattices.thy:1052 and src/HOL/Set.thy:1666
   @ f7e02b7e.  Neither goal is a corpus entry.  [UN_iff] and the image
   clause of [bex_simps] are simp there, and what they buy is applying
   the function: a membership in a union of an image names the element
   the outer list holds and puts the inner list in its place, where
   reading IN_BIGUNION and IN_IMAGE separately leaves a set standing
   that only an equation under a further existential fixes -- and
   neither simplifier eliminates a quantifier so fixed.  One flatten
   deep that costs nothing, which is what the second goal here records;
   two deep the layer beneath is never exposed at all, and the first
   goal is left open with the list it names unguessed. *)
val _ =
  check
    ("a pair is placed two flattened maps deep",
     fn () =>
       closes_within 25 (clasimpLib.AUTO_TAC [])
         ([], ``!(seed_image_rows : ('a # 'b) list)
                  (seed_image_cols : ('b # 'c) list) seed_image_test
                  (seed_image_a : 'a) (seed_image_b : 'b)
                  (seed_image_c : 'c).
                  MEM (seed_image_a,seed_image_b) seed_image_rows /\
                  MEM (seed_image_b,seed_image_c) seed_image_cols /\
                  seed_image_test (seed_image_a,seed_image_b)
                    (seed_image_b,seed_image_c) ==>
                  MEM (seed_image_a,seed_image_c)
                    (FLAT
                       (MAP
                          (\seed_row.
                             FLAT
                               (MAP
                                  (\seed_col.
                                     if seed_image_test seed_row seed_col
                                     then [(FST seed_row,SND seed_col)]
                                     else []) seed_image_cols))
                          seed_image_rows))``))

val _ =
  check
    ("a pair is placed one flattened map deep",
     fn () =>
       closes_within 25 (clasimpLib.AUTO_TAC [])
         ([], ``!(seed_image_cols : ('b # 'c) list) seed_image_test
                  (seed_image_a : 'a) (seed_image_b : 'b)
                  (seed_image_c : 'c).
                  MEM (seed_image_b,seed_image_c) seed_image_cols /\
                  seed_image_test (seed_image_b,seed_image_c) ==>
                  MEM (seed_image_a,seed_image_c)
                    (FLAT
                       (MAP
                          (\seed_col.
                             if seed_image_test seed_col then
                               [(seed_image_a,SND seed_col)]
                             else []) seed_image_cols))``))

(* src/HOL/Set.thy:883-884 @ f7e02b7e.  Isabelle's [image_def] states
   the bounded-domain premise before the value equality, and pred_set's
   IN_IMAGE states it after.  The simplifier carries a conjunct's left
   siblings into it as context, so only the source's order has the
   membership in hand when the equality's right-hand side is rewritten,
   which is what an equation conditional on that membership needs.
   Neither the rule nor the goal is a corpus entry, and the rule is
   assumed because only the shape of its condition is under test.  The
   check goes through SIMP_CONV for the reason the order side condition
   above does: what the order decides is the rewriter's reach, and a
   check through AUTO_TAC says nothing, the search stripping the
   existential into assumptions where both conjuncts stand side by side
   and the order cannot matter. *)
val image_domain_rule =
  Thm.ASSUME
    ``!seed_cong_x : 'a.
        seed_cong_x IN seed_cong_set ==>
        (seed_cong_f seed_cong_x : 'b) = seed_cong_g seed_cong_x``

val image_domain_goal =
  ``!seed_cong_value : 'b.
      seed_cong_value IN IMAGE seed_cong_f seed_cong_set <=>
      seed_cong_value IN IMAGE seed_cong_g (seed_cong_set : 'a -> bool)``

val _ =
  check
    ("an image membership rewrites under its domain premise",
     fn () =>
       let
         val rewritten =
           simpLib.SIMP_CONV (clasimpLib.clasimp_ss ())
             [image_domain_rule] image_domain_goal
       in
         Term.aconv (boolSyntax.rhs (Thm.concl rewritten)) boolSyntax.T
       end
       handle Conv.UNCHANGED => false)

(* src/HOL/Set.thy:1653,1664 @ f7e02b7e.  Neither goal is a corpus
   entry, and neither is the clause: each asks for it twice over, at a
   list of two whose tail is still a variable, so the head splits off
   and the clause must meet what it left behind.  The insert clauses of
   [ball_simps] and [bex_simps] are simp in the source, and a bounded
   quantifier over a cons meets them because Isabelle reads
   [set (x # xs)] as an insert.  HOL4 states list membership as MEM,
   and outermost-first a quantified membership descends into MEM's own
   cons equation instead, leaving a disjunctive bound that no rule
   about the quantifier matches again -- and what that leaves is not
   closed by the ambient simpset. *)
val _ =
  check
    ("a bounded quantifier over a cons splits off the head",
     fn () =>
       List.all
         (fn goal =>
            Term.aconv
              (boolSyntax.rhs
                 (Thm.concl
                    (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [] goal)))
              boolSyntax.T
            handle Conv.UNCHANGED => false)
         [``(!e. MEM e (seed_cons_a::seed_cons_b::seed_cons_xs) ==>
                 seed_cons_p e) <=>
             seed_cons_p seed_cons_a /\ seed_cons_p seed_cons_b /\
             !e. MEM e seed_cons_xs ==> seed_cons_p e``,
          ``(?e. MEM e (seed_cons_a::seed_cons_b::seed_cons_xs) /\
                 seed_cons_p e) <=>
             seed_cons_p seed_cons_a \/ seed_cons_p seed_cons_b \/
             ?e. MEM e seed_cons_xs /\ seed_cons_p e``])

(* src/HOL/Set.thy:827 @ f7e02b7e.  Not a corpus entry.  The
   witness is a singleton and nothing in the goal names it.  The safe
   introduction the iff derives, [x = y ==> x IN {y}], settles the set
   on a singleton and leaves the equation that names the element
   standing; the branch denying the other membership is then offered a
   set the equation has not fixed, and the arithmetic that would decide
   the denial is handed a literal carrying an unsolved variable.  Where
   the denial is an assumption rather than a consequence the branch
   closes either way, which is why the premise here is an
   order and not a disequality.  [singletonI] closes its branch where
   it settles the set, so the denial meets a determined one; that is
   what Isabelle's own comment on the rule says it is for. *)
val _ =
  check
    ("a singleton witness is settled by the membership alone",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!seed_sing_a seed_sing_b : int.
                  seed_sing_a < seed_sing_b ==>
                  ?seed_sing_set.
                    seed_sing_a NOTIN seed_sing_set /\
                    seed_sing_b IN seed_sing_set``))

(* src/HOL/Nat.thy:1470-1472 @ f7e02b7e.  Not a corpus entry, and not
   the rule: what the successor clause buys is the outermost
   application, exposed so that a fact about the iterated function
   reaches it.  Here that fact is the assumption, and without the
   clause the iteration at a successor is one inert term the
   assumption does not match. *)
val _ =
  check
    ("a fact about the iterated function reaches the step a successor adds",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!seed_funpow_step seed_funpow_xs seed_funpow_times.
                  (!ys. NULL (seed_funpow_step ys) <=> NULL ys) ==>
                  (NULL
                     (FUNPOW seed_funpow_step (SUC seed_funpow_times)
                        (seed_funpow_xs : 'a list)) <=>
                   NULL
                     (FUNPOW seed_funpow_step seed_funpow_times
                        seed_funpow_xs))``))

(* src/HOL/Fun.thy:143,155-156 @ f7e02b7e.  Not a corpus entry, and
   not the rule: what the bridge buys is that a surjectivity reaches
   the ambient image membership, on the goal side and on the
   assumption side alike.  Without it SURJ is an atom the search
   carries along whole. *)
val _ =
  check
    ("a surjectivity is read through the image membership",
     fn () =>
       closes_within 20 (clasimpLib.AUTO_TAC [])
         ([], ``!seed_surj_f seed_surj_s seed_surj_t.
                  SURJ seed_surj_f (seed_surj_s : 'a set)
                       (seed_surj_t : 'b set) ==>
                  SURJ seed_surj_f seed_surj_s
                       (IMAGE seed_surj_f seed_surj_s) /\
                  !y. y IN seed_surj_t ==>
                      ?x. x IN seed_surj_s /\ seed_surj_f x = y``))

(* src/HOL/Set.thy:484,493,501 @ f7e02b7e.  Neither goal is a corpus
   entry.  Isabelle settles a relation inclusion with the same three
   rules it settles a set inclusion with, a relation being a set of
   pairs there; HOL4's curried inclusion is a separate constant, and
   without the three declared on RSUBSET the search has nothing to take
   one apart with and neither goal closes. *)
val _ =
  check
    ("a curried relation inclusion is settled classically",
     fn () =>
       List.all
         (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``(!x y. seed_rsub_left x y ==> seed_rsub_right x y) ==>
                 seed_rsub_left RSUBSET seed_rsub_right``),
          ([], ``seed_rsub_left RSUBSET seed_rsub_middle ==>
                 seed_rsub_middle RSUBSET seed_rsub_right ==>
                 seed_rsub_left RSUBSET seed_rsub_right``)])

(* src/HOL/HOL.thy:1396-1414,1442-1443 @ f7e02b7e.  The twelve
   miniscoping laws.  Neither the readings below nor the two goals are
   corpus entries: the readings ask for each law outright, and the
   goals ask for what declaring them buys -- a rule stated of the
   narrower scope meets a body the goal quantifies over whole. *)
val miniscoping_readings =
  [(``!b. seed_mini_p (b:'a) /\ seed_mini_q``,
    ``(!b. seed_mini_p (b:'a)) /\ seed_mini_q``),
   (``!b. seed_mini_q /\ seed_mini_p (b:'a)``,
    ``seed_mini_q /\ !b. seed_mini_p (b:'a)``),
   (``!b. seed_mini_p (b:'a) \/ seed_mini_q``,
    ``(!b. seed_mini_p (b:'a)) \/ seed_mini_q``),
   (``!b. seed_mini_q \/ seed_mini_p (b:'a)``,
    ``seed_mini_q \/ !b. seed_mini_p (b:'a)``),
   (``!b. seed_mini_p (b:'a) ==> seed_mini_q``,
    ``(?b. seed_mini_p (b:'a)) ==> seed_mini_q``),
   (``!b. seed_mini_q ==> seed_mini_p (b:'a)``,
    ``seed_mini_q ==> !b. seed_mini_p (b:'a)``),
   (``?b. seed_mini_p (b:'a) /\ seed_mini_q``,
    ``(?b. seed_mini_p (b:'a)) /\ seed_mini_q``),
   (``?b. seed_mini_q /\ seed_mini_p (b:'a)``,
    ``seed_mini_q /\ ?b. seed_mini_p (b:'a)``),
   (``?b. seed_mini_p (b:'a) \/ seed_mini_q``,
    ``(?b. seed_mini_p (b:'a)) \/ seed_mini_q``),
   (``?b. seed_mini_q \/ seed_mini_p (b:'a)``,
    ``seed_mini_q \/ ?b. seed_mini_p (b:'a)``),
   (``?b. seed_mini_p (b:'a) ==> seed_mini_q``,
    ``(!b. seed_mini_p (b:'a)) ==> seed_mini_q``),
   (``?b. seed_mini_q ==> seed_mini_p (b:'a)``,
    ``seed_mini_q ==> ?b. seed_mini_p (b:'a)``)]

val _ =
  check
    ("the miniscoping laws are ambient",
     fn () =>
       List.all
         (fn (redex, reduct) =>
            Term.aconv
              (boolSyntax.rhs
                 (Thm.concl
                    (Conv.QCONV
                       (simpLib.SIMP_CONV (BasicProvers.srw_ss ()) [])
                       redex)))
              reduct)
         miniscoping_readings)

val miniscoping_rule =
  Thm.ASSUME ``(?b. seed_mini_r (b:'a)) <=> seed_mini_s``

val _ =
  check
    ("a rule stated of the narrower scope meets a quantified body",
     fn () =>
       List.all
         (fn goal =>
            (Term.aconv
               (boolSyntax.rhs
                  (Thm.concl
                     (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ())
                        [miniscoping_rule] goal)))
               boolSyntax.T
             handle Conv.UNCHANGED => false))
         [``(!b. seed_mini_r (b:'a) ==> seed_mini_q) <=>
              (seed_mini_s ==> seed_mini_q)``,
          ``(?b. seed_mini_r (b:'a) /\ seed_mini_q) <=>
              (seed_mini_s /\ seed_mini_q)``])

(* The W5e audit of Set.thy, Fun.thy, Product_Type.thy and Option.thy
   @ f7e02b7e: a declaration each seed above carries.  A classical one
   reaches all three methods, a simp one AUTO's simplifier. *)
val seed_audit_classical_goals : Abbrev.goal list =
  [([], ``SING {seed_audit_x : 'a}``),
   ([], ``INJ (seed_audit_f : 'a -> 'b) {} seed_audit_t``),
   ([], ``(seed_audit_x =+ seed_audit_f seed_audit_x) seed_audit_f =
          (seed_audit_f : 'a -> 'b)``),
   ([], ``BIJ I (seed_audit_s : 'a set) seed_audit_s``),
   ([], ``(seed_audit_f : 'a -> 'b) seed_audit_x = seed_audit_y ==>
          BIJ seed_audit_f {seed_audit_x} {seed_audit_y}``),
   ([], ``((seed_audit_a : 'a), (seed_audit_b : 'b)) IN seed_audit_r ==>
          (seed_audit_g : 'a -> 'b -> 'c) seed_audit_a seed_audit_b IN
            IMAGE (UNCURRY seed_audit_g) seed_audit_r``),
   ([], ``((seed_audit_a : 'a), (seed_audit_b : 'b)) IN seed_audit_r ==>
          ((seed_audit_f : 'a -> 'c) seed_audit_a,
           (seed_audit_g : 'b -> 'd) seed_audit_b) IN
            IMAGE (seed_audit_f ## seed_audit_g) seed_audit_r``),
   ([], ``(seed_audit_c : 'c # 'd) IN
            IMAGE ((seed_audit_f : 'a -> 'c) ## (seed_audit_g : 'b -> 'd))
              seed_audit_r ==>
          ?x y. seed_audit_c = (seed_audit_f x, seed_audit_g y) /\
                (x, y) IN seed_audit_r``),
   ([], ``OPTION_ALL seed_audit_p seed_audit_o ==>
          seed_audit_o = SOME (seed_audit_x : 'a) ==>
          seed_audit_p seed_audit_x``)]

val seed_audit_simp_goals : Abbrev.goal list =
  [([], ``POW (seed_audit_s : 'a set) = {seed_audit_t} <=>
          seed_audit_s = {} /\ seed_audit_t = {}``),
   ([], ``DISJOINT (seed_audit_c : 'a set) (seed_audit_a UNION seed_audit_b)
          <=> DISJOINT seed_audit_c seed_audit_a /\
              DISJOINT seed_audit_c seed_audit_b``),
   ([], ``BIJ (seed_audit_f : 'a -> 'b) {seed_audit_x} {seed_audit_y} <=>
          seed_audit_f seed_audit_x = seed_audit_y``),
   ([], ``SWAP ((seed_audit_x : 'a), (seed_audit_y : 'b)) =
          (seed_audit_y, seed_audit_x)``),
   ([], ``((seed_audit_y : 'b), (seed_audit_x : 'a)) IN
            IMAGE SWAP seed_audit_r <=> (seed_audit_x, seed_audit_y) IN
            seed_audit_r``),
   ([], ``INJ (SWAP : 'a # 'b -> 'b # 'a) seed_audit_s UNIV``),
   ([], ``BIJ (SWAP : 'a # 'b -> 'b # 'a) UNIV UNIV``),
   ([], ``DISJOINT ((seed_audit_c : 'a set) CROSS (seed_audit_a : 'b set))
            (seed_audit_c CROSS seed_audit_b) <=>
          seed_audit_c = {} \/ DISJOINT seed_audit_a seed_audit_b``),
   ([], ``DISJOINT ((seed_audit_a : 'a set) CROSS (seed_audit_c : 'b set))
            (seed_audit_b CROSS seed_audit_c) <=>
          seed_audit_c = {} \/ DISJOINT seed_audit_a seed_audit_b``),
   ([], ``OPTION_BIND (seed_audit_o : 'a option) SOME = seed_audit_o``),
   ([], ``OPTION_BIND (OPTION_BIND (seed_audit_o : 'a option)
            (seed_audit_f : 'a -> 'b option)) (seed_audit_g : 'b -> 'c option)
          = OPTION_BIND seed_audit_o
              (\y. OPTION_BIND (seed_audit_f y) seed_audit_g)``),
   ([], ``FINITE univ(:'a option) <=> FINITE univ(:'a)``)]

val _ =
  check
    ("each classical method uses the audited Set, Fun, Product_Type and \
     \Option rules",
     fn () =>
       List.all
         (fn tactic =>
            List.all (closes_within 20 tactic) seed_audit_classical_goals)
         [tableauLib.BLAST_TAC [], classicalLib.FAST_TAC [],
          clasimpLib.AUTO_TAC []])

val _ =
  check
    ("AUTO rewrites with the audited Set, Fun, Product_Type and Option \
     \simp rules",
     fn () =>
       List.all (closes_within 20 (clasimpLib.AUTO_TAC []))
         seed_audit_simp_goals)

(* The same audit of List.thy's declarations about sets of lists.  The
   last five are set_empty, set_empty2, lists.Cons, append_in_lists_conv
   and append_in_listsp_conv (src/HOL/List.thy:1362,1365,6918,6951,6954
   @ f7e02b7e), the last with its predicate an application. *)
val seed_audit_list_classical_goals : Abbrev.goal list =
  [([], ``INJ (REVERSE : 'a list -> 'a list) seed_audit_s UNIV``),
   ([], ``FINITE (set (seed_audit_l : 'a list))``),
   ([], ``EVERY (\y. y IN seed_audit_s) ([] : 'a list)``),
   ([], ``EVERY (seed_audit_p : 'a -> bool) (seed_audit_x :: seed_audit_l) ==>
          (seed_audit_p seed_audit_x ==> EVERY seed_audit_p seed_audit_l ==>
           seed_audit_q) ==> seed_audit_q``),
   ([], ``WF (seed_audit_r : 'a -> 'a -> bool) ==>
          WF (SHORTLEX seed_audit_r)``),
   ([], ``LIST_REL (RTC (seed_audit_r : 'a -> 'a -> bool)) seed_audit_l
            seed_audit_l``),
   ([], ``set (seed_audit_l : 'a list) = {} <=> seed_audit_l = []``),
   ([], ``{} = set (seed_audit_l : 'a list) <=> seed_audit_l = []``),
   ([], ``(seed_audit_x : 'a) IN seed_audit_s /\
          EVERY (\y. y IN seed_audit_s) seed_audit_l ==>
          EVERY (\y. y IN seed_audit_s) (seed_audit_x :: seed_audit_l)``),
   ([], ``EVERY (\y. (y : 'a) IN seed_audit_s)
            (seed_audit_l ++ seed_audit_m) <=>
          EVERY (\y. y IN seed_audit_s) seed_audit_l /\
          EVERY (\y. y IN seed_audit_s) seed_audit_m``),
   ([], ``EVERY (\y. (seed_audit_q : 'a -> 'b -> bool) y seed_audit_z)
            (seed_audit_l ++ seed_audit_m) <=>
          EVERY (\y. seed_audit_q y seed_audit_z) seed_audit_l /\
          EVERY (\y. seed_audit_q y seed_audit_z) seed_audit_m``)]

val seed_audit_list_simp_goals : Abbrev.goal list =
  [([], ``~MEM (seed_audit_x : 'a) seed_audit_l ==>
          MAP ((seed_audit_x =+ (seed_audit_y : 'b)) seed_audit_f)
            seed_audit_l = MAP seed_audit_f seed_audit_l``),
   ([], ``(FLAT (seed_audit_ls : 'a list list) = []) <=>
          !l. MEM l seed_audit_ls ==> l = []``),
   ([], ``([] = FLAT (seed_audit_ls : 'a list list)) <=>
          !l. MEM l seed_audit_ls ==> l = []``),
   ([], ``(seed_audit_l : 'a list) <> [] ==>
          MEM (LAST seed_audit_l) seed_audit_l``),
   ([], ``MEM (seed_audit_x : 'a) seed_audit_l /\ ~seed_audit_p seed_audit_x
          ==> takeWhile seed_audit_p (seed_audit_l ++ seed_audit_m) =
              takeWhile seed_audit_p seed_audit_l``),
   ([], ``(!x. MEM x seed_audit_l ==> (seed_audit_p : 'a -> bool) x) ==>
          takeWhile seed_audit_p (seed_audit_l ++ seed_audit_m) =
          seed_audit_l ++ takeWhile seed_audit_p seed_audit_m``),
   ([], ``MEM (seed_audit_x : 'a) seed_audit_l /\ ~seed_audit_p seed_audit_x
          ==> dropWhile seed_audit_p (seed_audit_l ++ seed_audit_m) =
              dropWhile seed_audit_p seed_audit_l ++ seed_audit_m``),
   ([], ``(!x. MEM x seed_audit_l ==> ~(seed_audit_p : 'a -> bool) x) ==>
          dropWhile seed_audit_p seed_audit_l = seed_audit_l``),
   ([], ``ALL_DISTINCT ((seed_audit_l : 'a list) ++ seed_audit_m) <=>
          ALL_DISTINCT seed_audit_l /\ ALL_DISTINCT seed_audit_m /\
          set seed_audit_l INTER set seed_audit_m = {}``),
   ([], ``seed_audit_i < LENGTH (seed_audit_l : 'a list) /\
          seed_audit_j < LENGTH seed_audit_l ==>
          set (LUPDATE (EL seed_audit_i seed_audit_l) seed_audit_j
                 (LUPDATE (EL seed_audit_j seed_audit_l) seed_audit_i
                    seed_audit_l)) = set seed_audit_l``),
   ([], ``~MEM (seed_audit_x : 'a) seed_audit_l ==>
          LIST_ELEM_COUNT seed_audit_x seed_audit_l = 0``),
   ([], ``set (DELETE_ELEMENT (seed_audit_x : 'a) seed_audit_l) =
          set seed_audit_l DIFF {seed_audit_x}``),
   ([], ``~MEM (seed_audit_x : 'a) seed_audit_l ==>
          DELETE_ELEMENT seed_audit_x seed_audit_l = seed_audit_l``),
   ([], ``set (QSORT (seed_audit_r : 'a -> 'a -> bool) seed_audit_l) =
          set seed_audit_l``),
   ([], ``SHORTLEX (seed_audit_r : 'a -> 'a -> bool) [] seed_audit_l <=>
          seed_audit_l <> []``),
   ([], ``LLEX (seed_audit_r : 'a -> 'a -> bool) [] seed_audit_l <=>
          ?y rest. seed_audit_l = y :: rest``),
   ([], ``irreflexive (seed_audit_r : 'a -> 'a -> bool) ==>
          (LLEX seed_audit_r (seed_audit_l ++ seed_audit_m)
             (seed_audit_l ++ seed_audit_n) <=>
           LLEX seed_audit_r seed_audit_m seed_audit_n)``),
   ([], ``irreflexive (seed_audit_r : 'a -> 'a -> bool) ==>
          (SHORTLEX seed_audit_r (seed_audit_l ++ seed_audit_m)
             (seed_audit_l ++ seed_audit_n) <=>
           SHORTLEX seed_audit_r seed_audit_m seed_audit_n)``)]

val _ =
  check
    ("each classical method uses the audited List rules",
     fn () =>
       List.all
         (fn tactic =>
            List.all (closes_within 20 tactic) seed_audit_list_classical_goals)
         [tableauLib.BLAST_TAC [], classicalLib.FAST_TAC [],
          clasimpLib.AUTO_TAC []])

(* EVERY_MEM's introduction is safe, so the safe methods read an EVERY
   goal through its members where no structural view applies. *)
val _ =
  check
    ("SAFE and CLARIFY read an EVERY goal through its members",
     fn () =>
       let
         val goal = ([], ``EVERY (seed_audit_p : 'a -> bool) seed_audit_l``)
         fun member_residue tactic =
           case total (Tactical.VALID tactic goal) (Context.snapshot ()) of
               SOME ([([assumption], conclusion)], _) =>
                 is_comb conclusion andalso
                 aconv (rator conclusion) ``seed_audit_p : 'a -> bool`` andalso
                 aconv assumption
                   ``MEM ^(rand conclusion) (seed_audit_l : 'a list)``
             | _ => false
       in
         member_residue (classicalLib.SAFE_TAC []) andalso
         member_residue (classicalLib.CLARIFY_TAC [])
       end)

val _ =
  check
    ("AUTO rewrites with the audited List simp rules",
     fn () =>
       List.all (closes_within 20 (clasimpLib.AUTO_TAC []))
         seed_audit_list_simp_goals)

(* The same audit of Map.thy's declarations, read as finite maps. *)
val seed_audit_map_classical_goals : Abbrev.goal list =
  [([], ``INJ (FLOOKUP (FUNION (seed_audit_n : 'a |-> 'b) seed_audit_m))
            (FDOM seed_audit_n) UNIV <=>
          INJ (FLOOKUP seed_audit_n) (FDOM seed_audit_n) UNIV``)]

val seed_audit_map_simp_goals : Abbrev.goal list =
  [([], ``(seed_audit_x : 'a) NOTIN seed_audit_s ==>
          IMAGE ((seed_audit_x =+ SOME (seed_audit_y : 'b)) seed_audit_f)
            seed_audit_s = IMAGE seed_audit_f seed_audit_s``),
   ([], ``(alist_to_fmap (seed_audit_l : ('a # 'b) list) = FEMPTY) <=>
          (seed_audit_l = [])``),
   ([], ``(FEMPTY = alist_to_fmap (seed_audit_l : ('a # 'b) list)) <=>
          (seed_audit_l = [])``),
   ([], ``LENGTH (seed_audit_l : 'a list) = LENGTH (seed_audit_r : 'b list)
          ==> (ALOOKUP (ZIP (seed_audit_l, seed_audit_r)) seed_audit_x = NONE
               <=> ~MEM seed_audit_x seed_audit_l)``),
   ([], ``FLOOKUP (seed_audit_n : 'a |-> 'b) seed_audit_x = NONE ==>
          FLOOKUP ((seed_audit_m : 'b |-> 'c) f_o_f seed_audit_n)
            seed_audit_x = NONE``),
   ([], ``FLOOKUP (seed_audit_n : 'a |-> 'b) seed_audit_x =
            SOME seed_audit_y ==>
          FLOOKUP ((seed_audit_m : 'b |-> 'c) f_o_f seed_audit_n)
            seed_audit_x = FLOOKUP seed_audit_m seed_audit_y``),
   ([], ``FUNION (FUNION (seed_audit_m : 'a |-> 'b) seed_audit_n) seed_audit_p
          = FUNION seed_audit_m (FUNION seed_audit_n seed_audit_p)``),
   ([], ``FUNION ((seed_audit_n : 'a |-> 'b) |+ (seed_audit_x, seed_audit_y))
            seed_audit_m =
          FUNION seed_audit_n seed_audit_m |+ (seed_audit_x, seed_audit_y)``),
   ([], ``FUNION ((seed_audit_n : 'a |-> 'b) |++ seed_audit_l) seed_audit_m =
          FUNION seed_audit_n seed_audit_m |++ seed_audit_l``),
   ([], ``DRESTRICT (seed_audit_m : 'a |-> 'b) {} = FEMPTY``),
   ([], ``(seed_audit_x : 'a) IN seed_audit_s ==>
          FLOOKUP (DRESTRICT (seed_audit_m : 'a |-> 'b) seed_audit_s)
            seed_audit_x = FLOOKUP seed_audit_m seed_audit_x``),
   ([], ``(seed_audit_x : 'a) NOTIN seed_audit_s ==>
          FLOOKUP (DRESTRICT (seed_audit_m : 'a |-> 'b) seed_audit_s)
            seed_audit_x = NONE``),
   ([], ``FDOM (DRESTRICT (seed_audit_m : 'a |-> 'b) seed_audit_s) =
          FDOM seed_audit_m INTER seed_audit_s``),
   ([], ``DRESTRICT (seed_audit_m : 'a |-> 'b) seed_audit_s \\ seed_audit_x =
          if seed_audit_x IN seed_audit_s
          then DRESTRICT seed_audit_m (seed_audit_s DIFF {seed_audit_x})
          else DRESTRICT seed_audit_m seed_audit_s``),
   ([], ``(seed_audit_m : 'a |-> 'b) |++ ZIP ([], seed_audit_r) =
          seed_audit_m``),
   ([], ``(seed_audit_m : 'a |-> 'b) |++ ZIP (seed_audit_l, []) =
          seed_audit_m``),
   ([], ``(seed_audit_m : 'a |-> 'b) |++
            ZIP (seed_audit_x :: seed_audit_l, seed_audit_y :: seed_audit_r) =
          (seed_audit_m |+ (seed_audit_x, seed_audit_y)) |++
            ZIP (seed_audit_l, seed_audit_r)``),
   ([], ``LENGTH (seed_audit_l : 'a list) < LENGTH (seed_audit_r : 'b list)
          ==> seed_audit_m |++ ZIP (seed_audit_l ++ [seed_audit_x],
                                     seed_audit_r) =
              (seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)) |+
                (seed_audit_x, EL (LENGTH seed_audit_l) seed_audit_r)``),
   ([], ``LENGTH (seed_audit_l : 'a list) <= seed_audit_i ==>
          (seed_audit_m : 'a |-> 'b) |++
            ZIP (seed_audit_l, LUPDATE seed_audit_y seed_audit_i
                                 seed_audit_r) =
          seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)``),
   ([], ``~MEM (seed_audit_x : 'a) seed_audit_l ==>
          ((seed_audit_m : 'a |-> 'b) |+ (seed_audit_x, seed_audit_y)) |++
            ZIP (seed_audit_l, seed_audit_r) =
          (seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)) |+
            (seed_audit_x, seed_audit_y)``),
   ([], ``~MEM (seed_audit_x : 'a) seed_audit_l ==>
          FLOOKUP ((seed_audit_m : 'a |-> 'b) |++
                     ZIP (seed_audit_l, seed_audit_r)) seed_audit_x =
          FLOOKUP seed_audit_m seed_audit_x``),
   ([], ``LENGTH (seed_audit_l : 'a list) = LENGTH (seed_audit_r : 'b list)
          ==> seed_audit_m |++ ZIP (seed_audit_l ++ seed_audit_k,
                                     seed_audit_r) =
              seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)``),
   ([], ``LENGTH (seed_audit_l : 'a list) = LENGTH (seed_audit_r : 'b list)
          ==> seed_audit_m |++ ZIP (seed_audit_l,
                                     seed_audit_r ++ seed_audit_q) =
              seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)``),
   ([], ``LENGTH (seed_audit_l : 'a list) = LENGTH (seed_audit_r : 'b list) /\
          set seed_audit_l SUBSET seed_audit_s ==>
          DRESTRICT (seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r))
            seed_audit_s =
          DRESTRICT seed_audit_m (seed_audit_s DIFF set seed_audit_l) |++
            ZIP (seed_audit_l, seed_audit_r)``),
   ([], ``FDOM ((seed_audit_m : 'a |-> 'b) |++
                  ZIP (seed_audit_l, seed_audit_r)) =
          set (TAKE (LENGTH seed_audit_r) seed_audit_l) UNION
            FDOM seed_audit_m``),
   ([], ``FLOOKUP (seed_audit_m : 'a |-> 'b) seed_audit_x = NONE ==>
          FRANGE (seed_audit_m |+ (seed_audit_x, seed_audit_y)) =
          seed_audit_y INSERT FRANGE seed_audit_m``),
   ([], ``(seed_audit_x : 'a) NOTIN FDOM (seed_audit_m : 'a |-> 'b) ==>
          seed_audit_m \\ seed_audit_x = seed_audit_m``),
   ([], ``(seed_audit_m : 'a |-> 'b) SUBMAP seed_audit_n ==>
          (seed_audit_m \\ seed_audit_x) SUBMAP
            (seed_audit_n |+ (seed_audit_x, seed_audit_y))``),
   ([], ``(seed_audit_m : 'a |-> 'b) SUBMAP seed_audit_n ==>
          (seed_audit_m |++ ZIP (seed_audit_l, seed_audit_r)) SUBMAP
            (seed_audit_n |++ ZIP (seed_audit_l, seed_audit_r))``),
   ([], ``(seed_audit_m : 'a |-> 'b) SUBMAP FUNION seed_audit_m seed_audit_n``),
   ([], ``(FUNION (seed_audit_n : 'a |-> 'b) seed_audit_m = FEMPTY) <=>
          seed_audit_m = FEMPTY /\ seed_audit_n = FEMPTY``),
   ([], ``(FEMPTY = FUNION (seed_audit_n : 'a |-> 'b) seed_audit_m) <=>
          seed_audit_m = FEMPTY /\ seed_audit_n = FEMPTY``)]

val _ =
  check
    ("each classical method uses the audited Map rules",
     fn () =>
       List.all
         (fn tactic =>
            List.all (closes_within 20 tactic) seed_audit_map_classical_goals)
         [tableauLib.BLAST_TAC [], classicalLib.FAST_TAC [],
          clasimpLib.AUTO_TAC []])

val _ =
  check
    ("AUTO rewrites with the audited Map simp rules",
     fn () =>
       List.all (closes_within 20 (clasimpLib.AUTO_TAC []))
         seed_audit_map_simp_goals)

(* Map.thy:581's [dom_fun_upd], with dom inlined as the option function's
   former.  AUTO does not reach it yet (W5e AUDIT.md, engine gaps). *)
val _ =
  check
    ("CLARSIMP rewrites the domain of an updated option function",
     fn () =>
       closes_within 20 (clasimpLib.CLARSIMP_TAC [])
         ([], ``{a | (seed_audit_x =+ seed_audit_y) seed_audit_f a <> NONE} =
                if seed_audit_y = NONE
                then {a | (seed_audit_f : 'a -> 'b option) a <> NONE} DIFF
                       {seed_audit_x}
                else seed_audit_x INSERT {a | seed_audit_f a <> NONE}``))

(* The same audit's remaining Fun.thy and Product_Type.thy declarations:
   the group_add facts for num, int and real, inj_on_insert, fun_upd_apply,
   the_inv_into_onto and The_split_eq. *)
val seed_audit_fun_classical_goals : Abbrev.goal list =
  [([], ``INJ (int_neg) seed_audit_s UNIV``),
   ([], ``INJ (real_neg) seed_audit_s UNIV``),
   ([], ``INJ (seed_audit_f : 'a -> 'b) (seed_audit_x INSERT seed_audit_s)
            seed_audit_t <=>
          INJ seed_audit_f seed_audit_s seed_audit_t /\
          seed_audit_f seed_audit_x IN seed_audit_t /\
          seed_audit_f seed_audit_x NOTIN
            IMAGE seed_audit_f (seed_audit_s DIFF {seed_audit_x})``)]

val seed_audit_fun_simp_goals : Abbrev.goal list =
  [([], ``BIJ ($+ (seed_audit_n : num)) seed_audit_s seed_audit_t <=>
          IMAGE ($+ seed_audit_n) seed_audit_s = seed_audit_t``),
   ([], ``BIJ ($+ (seed_audit_i : int)) seed_audit_s seed_audit_t <=>
          IMAGE ($+ seed_audit_i) seed_audit_s = seed_audit_t``),
   ([], ``BIJ ($+ (seed_audit_r : real)) seed_audit_s seed_audit_t <=>
          IMAGE ($+ seed_audit_r) seed_audit_s = seed_audit_t``),
   ([], ``SURJ int_neg UNIV UNIV``),
   ([], ``SURJ real_neg UNIV UNIV``),
   ([], ``SURJ ($+ (seed_audit_i : int)) UNIV UNIV``),
   ([], ``SURJ ($+ (seed_audit_r : real)) UNIV UNIV``),
   ([], ``SURJ (\b : int. b + seed_audit_i) UNIV UNIV``),
   ([], ``SURJ (\b : real. b + seed_audit_r) UNIV UNIV``),
   ([], ``INJ ($- (seed_audit_i : int)) seed_audit_s UNIV``),
   ([], ``INJ ($- (seed_audit_r : real)) seed_audit_s UNIV``),
   ([], ``INJ (\b : int. b - seed_audit_i) seed_audit_s UNIV``),
   ([], ``INJ (\b : real. b - seed_audit_r) seed_audit_s UNIV``),
   ([], ``SURJ ($- (seed_audit_i : int)) UNIV UNIV``),
   ([], ``SURJ ($- (seed_audit_r : real)) UNIV UNIV``),
   ([], ``SURJ (\b : int. b - seed_audit_i) UNIV UNIV``),
   ([], ``SURJ (\b : real. b - seed_audit_r) UNIV UNIV``),
   ([], ``(seed_audit_x =+ seed_audit_y) seed_audit_f seed_audit_z =
          if seed_audit_z = seed_audit_x then (seed_audit_y : 'b)
          else seed_audit_f (seed_audit_z : 'a)``),
   ([], ``INJ (seed_audit_f : 'a -> 'b) seed_audit_s UNIV ==>
          IMAGE (LINV seed_audit_f seed_audit_s)
            (IMAGE seed_audit_f seed_audit_s) = seed_audit_s``),
   ([], ``(@(x', y'). (seed_audit_x : 'a) = x' /\ (seed_audit_y : 'b) = y')
          = (seed_audit_x, seed_audit_y)``)]

val _ =
  check
    ("each classical method uses the audited Fun rules",
     fn () =>
       List.all
         (fn tactic =>
            List.all (closes_within 20 tactic) seed_audit_fun_classical_goals)
         [tableauLib.BLAST_TAC [], classicalLib.FAST_TAC [],
          clasimpLib.AUTO_TAC []])

val _ =
  check
    ("AUTO rewrites with the audited Fun and Product_Type simp rules",
     fn () =>
       List.all (closes_within 20 (clasimpLib.AUTO_TAC []))
         seed_audit_fun_simp_goals)

(* src/HOL/Option.thy:36 @ f7e02b7e.  Isabelle's blast proves [kA] from
   the introductions [(!x. Q x) ==> kA] and [kB c0] through [not_Some_eq]
   alone: the goal [!x. ?Q x] meets its introduction
   [x = NONE ==> !y. x <> SOME y], and reflexivity closes [?x = NONE]. *)
val _ =
  check
    ("BLAST proves a predicate's universal through the option seed",
     fn () =>
       let
         val premise =
           ``!(Q : num -> bool). (!x. Q x) ==> seed_option_r``
       in
         closes_within 20
           (tableauLib.BLAST_TAC [clasetLib.Intro (ASSUME premise)])
           ([premise], ``seed_option_r : bool``)
       end)

(* src/HOL/List.thy:1132,1138 @ f7e02b7e.  Not a corpus entry.  The
   tableau leg reads no simpset, so a cons equal to a mapped list is
   inert there unless a rule takes it apart: [Cons_eq_map_D] [dest!]
   names the mapped list's head and tail, after which the list is a cons
   and cannot be empty. *)
val _ =
  check
    ("BLAST takes apart a cons equal to a mapped list",
     fn () =>
       closes_within 20 (tableauLib.BLAST_TAC [])
         ([], ``(seed_map_h : 'b) :: seed_map_t =
                MAP (seed_map_f : 'a -> 'b) seed_map_l ==>
                seed_map_l <> []``))

(* src/HOL/Transitive_Closure.thy:32,38,172 @ f7e02b7e.  Not corpus
   entries.  Isabelle's claset carries [rtrancl_refl] [intro!],
   [r_into_rtranclp] [intro] and the curried [r_into_trancl] [intro];
   without them the tableau has no step at an RTC or TC literal. *)
val _ =
  check
    ("BLAST builds a curried closure from reflexivity or an edge",
     fn () =>
       List.all (closes_within 20 (tableauLib.BLAST_TAC []))
         [([], ``RTC (seed_rtc_r : 'a -> 'a -> bool) seed_rtc_x seed_rtc_x``),
          ([], ``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_x seed_rtc_y ==>
                 RTC seed_rtc_r seed_rtc_x seed_rtc_y``),
          ([], ``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_x seed_rtc_y ==>
                 TC seed_rtc_r seed_rtc_x seed_rtc_y``)])

(* src/HOL/Transitive_Closure.thy:32 @ f7e02b7e.  [rtrancl_refl] is
   [intro!], so Isabelle's safe and clarify close a reflexive closure
   goal, also under a universal. *)
val _ =
  check
    ("SAFE and CLARIFY close a reflexive curried closure",
     fn () =>
       List.all
         (fn tactic =>
            List.all (closes_within 20 tactic)
              [([], ``RTC (seed_rtc_r : 'a -> 'a -> bool) seed_rtc_x
                         seed_rtc_x``),
               ([], ``!seed_rtc_y.
                        RTC (seed_rtc_r : 'a -> 'a -> bool) seed_rtc_y
                          seed_rtc_y``)])
         [classicalLib.SAFE_TAC [], classicalLib.CLARIFY_TAC []])

(* Not corpus entries.  [rtrancl_refl] is safe, and closing [RTC R ?y b]
   with it binds the unknown to [b] where the edge [r_into_rtranclp]
   takes binds it to [a].  Isabelle2025-2's fast proves none of these and
   its fastforce only the second; here the unsafe steps stay an
   alternative to the safe rule's binding. *)
val _ =
  check
    ("FAST and FASTFORCE take an edge where reflexivity binds wrongly",
     fn () =>
       let
         val goals =
           [([``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_a seed_rtc_c``,
              ``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_c seed_rtc_b``,
              ``~(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_a seed_rtc_b``],
             ``?y. RTC (seed_rtc_r : 'a -> 'a -> bool) seed_rtc_a y /\
                   seed_rtc_r y seed_rtc_b``),
            ([``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_a seed_rtc_b``],
             ``?y. RTC (seed_rtc_r : 'a -> 'a -> bool) y seed_rtc_b /\
                   y = seed_rtc_a``),
            ([``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_a seed_rtc_b``,
              ``(seed_rtc_r : 'a -> 'a -> bool) seed_rtc_b seed_rtc_c``],
             ``?y z. RTC (seed_rtc_r : 'a -> 'a -> bool) y z /\
                     seed_rtc_r z seed_rtc_c /\ y = seed_rtc_a``)]
       in
         List.all
           (fn tactic => List.all (closes_within 20 tactic) goals)
           [classicalLib.FAST_TAC [], clasimpLib.FASTFORCE_TAC []]
       end)

(* src/HOL/Set.thy:896,907 @ f7e02b7e.  Not corpus entries.  A goal that
   states the existential a membership in a mapped list gives closes
   against MEM_MAP_CASES_AUTO's destruction in the safe steps alone;
   past an elimination that substitutes the element first, it is an
   existential no safe step instantiates. *)
val _ =
  check
    ("a mapped membership's existential closes in the safe steps",
     fn () =>
       let
         val stated =
           ``MEM (seed_mem_y : 'b) (MAP (seed_mem_f : 'a -> 'b) seed_mem_xs)
             ==> ?x. seed_mem_y = seed_mem_f x /\ MEM x seed_mem_xs``
         val quantified =
           ``!y. MEM (y : 'b) (MAP (seed_mem_f : 'a -> 'b) seed_mem_xs)
                 ==> ?x. y = seed_mem_f x /\ MEM x seed_mem_xs``
       in
         List.all
           (fn tactic =>
              List.all (fn goal => closes_within 20 tactic ([], goal))
                [stated, quantified])
           [classicalLib.SAFE_TAC [], classicalLib.CLARIFY_TAC []]
       end)

(* src/HOL/Set.thy:1676 @ f7e02b7e.  As an introduction the subset rule
   applies to its own premise [a IN ?A] for ever, each time binding the
   unknown to a term with a new one.  The proof is by another choice,
   which the fair search takes once that line has spent the first work
   bound: soon only if a step costs no more the longer the line. *)
val _ =
  check
    ("FAST soon leaves a line that binds unknowns without end",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!a. (a:'a) IN A ==> A SUBSET B ==> a IN B``,
              Tactical.EVERY
                [Rewrite.REWRITE_TAC [pred_setTheory.SUBSET_DEF],
                 Tactical.REPEAT Tactic.STRIP_TAC,
                 Tactical.FIRST_ASSUM Tactic.MATCH_MP_TAC,
                 Tactical.FIRST_ASSUM Tactic.ACCEPT_TAC])
       in
         closes_within (if Systeml.ML_SYSNAME = "mosml" then 120 else 10)
           (classicalLib.FAST_TAC [clasetLib.Intro rule])
           ([], ``A SUBSET B ==>
                  IMAGE (f:'a -> 'b) A SUBSET IMAGE f B``)
       end)

val seed_turns_def = new_definition
  ("seed_turns_def", ``seed_turns (y:num) (w:num) = T``)

(* The first two readings of this call give the unknown set finite values
   from the seeded rules for ever, and none of them is a proof.  The third
   has the cited rule about a set builder at an unknown set. *)
val _ =
  check
    ("FASTFORCE comes to a set builder rule read at an unknown set",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x z. p x z ==> (x,z) IN {(y,w) | seed_turns y w /\ p y w}``,
              simpLib.SIMP_TAC (BasicProvers.srw_ss ()) [seed_turns_def])
       in
         closes_within (if Systeml.ML_SYSNAME = "mosml" then 300 else 30)
           (clasimpLib.FASTFORCE_TAC [clasetLib.Intro rule])
           ([], ``p a b ==>
                  ?s. (a,b) IN s /\ !y w. (y,w) IN s ==> seed_turns y w``)
       end)

val seed_below_def = new_definition
  ("seed_below_def", ``seed_below (y:num) (w:num) = (y < w)``)
val seed_upto_def = new_definition
  ("seed_upto_def", ``seed_upto (y:num) (w:num) = (y <= w)``)

(* FORCE's best-first search gives the unknown set such values too, each at
   the cost of a simplification, and spends the budget of the call in its
   first turn.  The classical depth search proves the goal in a few steps,
   but its turn comes after. *)
val _ =
  check
    ("FORCE's depth search comes to a cited rule about a set builder",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x z. (x,z) IN {(y,w) | seed_below y w /\ seed_turns y w} ==>
                      seed_upto x z``,
              simpLib.SIMP_TAC (BasicProvers.srw_ss () ++ numSimps.ARITH_ss)
                [seed_below_def, seed_upto_def])
       in
         closes_within (if Systeml.ML_SYSNAME = "mosml" then 300 else 30)
           (clasimpLib.FORCE_TAC [clasetLib.Dest rule])
           ([], ``seed_below a b /\ seed_turns a b ==>
                  ?s. (a,b) IN s /\ !y w. (y,w) IN s ==> seed_upto y w``)
       end)

(* Not a corpus entry.  The goal is about the first of the assumptions
   alone; each of the others defines a variable by the two before it, and
   splitting them all is more work than a tactic is given. *)
val _ =
  check
    ("definitions a goal does not reach leave its arithmetic as it was",
     fn () =>
       let
         fun x n = mk_var ("x" ^ Int.toString n, realSyntax.real_ty)
         fun step n =
           Term.subst
             [``x1:real`` |-> x n, ``x2:real`` |-> x (n + 1),
              ``x3:real`` |-> x (n + 2)]
             ``(x3:real) = abs x2 - x1``
       in
         closes_within (if Systeml.ML_SYSNAME = "mosml" then 180 else 20)
           (clasimpLib.AUTO_TAC [])
           (List.tabulate (11, fn n => step (n + 1)),
            ``0 <= x3 + (x1:real)``)
       end)

val _ =
  check
    ("FORCE proves a cited premise after rewriting another conjunct",
     fn () =>
       let
         val saved = Context.snapshot ()
         fun run () =
           let
             val _ = new_constant ("starts", ``:num -> bool``)
             val _ = new_constant ("ends", ``:num -> bool``)
             val _ = new_constant ("stage", ``:num -> num``)
             val defs = map Definition.new_definition
               [("valid_def", ``valid (x:'a) = T``),
                ("ready_def", ``ready (x:'a) = T``),
                ("complete_def", ``complete = (($? starts) /\ ($? ends))``),
                ("same_def", ``stage_eq x y = (stage x = stage y)``),
                ("copy_def", ``stage_copy x = stage x``)]
             fun law t = Tactical.prove (t, SIMP_TAC boolSimps.bool_ss defs)
             val eq = law
               ``!x y. stage_eq x y ==> (stage x = stage_copy y)``
             val both = law ``($? starts) /\ ($? ends) ==> complete``
             val all = law ``!x:'a. valid x ==> ready x``
             val instances = clasetLib.Intro (law ``!s:num set. valid s``)
             fun ask facts w = solved (clasimpLib.FORCE_TAC (facts @ [eq]))
               ``stage_eq a b ==> starts 3 /\ ends 4 ==>
                 starts (stage_copy b) ==> starts (stage a) /\ ^w``
           in
             ask [both] ``complete`` andalso
             ask [all,instances] ``ready {3n}``
           end
       in Portable.finally (fn () => Context.restore saved) run () end)
