open HolKernel testutils

fun test_valid tactic goal =
  Tactical.VALID tactic goal (Context.snapshot())
open listTheory optionTheory pred_setTheory

(* check, residual, valid_closes and tactic_fails come from
   linarithCorpus, which states the assertion helpers once for the
   suites that reach linear arithmetic; with_arith_fact below is from
   there too. *)
open linarithCorpus

(* Rule additions under one spec, as the tests below build clasets. *)
val add_intros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = false, prio = NONE}
val add_dests =
  clasetLib.add_rules {kind = clasetRules.Dest, safe = false, prio = NONE}
val add_sintros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = true, prio = NONE}
val add_sdests =
  clasetLib.add_rules {kind = clasetRules.Dest, safe = true, prio = NONE}

(* Give search both directions of an equivalence without also turning it
   into a rewrite.  Only the direction under test runs in the safe steps. *)
fun directions iff =
  let
    val (xs, _) = boolSyntax.strip_forall (concl iff)
    val (forward, backward) = Thm.EQ_IMP_RULE (Drule.SPECL xs iff)
  in (Thm.GENL xs forward, Thm.GENL xs backward) end

fun reversible_intro (forward, backward) =
  [clasetLib.SIntro forward, clasetLib.Dest backward]
fun reversible_dest (forward, backward) =
  [clasetLib.SDest forward, clasetLib.Intro backward]

(* What a public tactic does to a goal, as the fixtures on LHS views,
   supplied rules and budgets compare it: the goals it leaves, validated
   as residual validates them, the error it raises, or the budget limit
   it reaches with the usage at that point. *)
datatype outcome =
    Leaves of goal list
  | Fails of string * string * string
  | Cutoff of searchBudget.kind * searchBudget.usage

fun outcome tactic goal =
  Leaves (residual tactic goal)
  handle HOL_ERR error =>
           Fails (Feedback.top_structure_of error,
                  Feedback.top_function_of error,
                  Feedback.message_of error)
       | searchBudget.LimitReached cutoff => Cutoff cutoff

fun same_goal ((assumptions, target), (assumptions', target')) =
  aconv target target' andalso
  ListPair.allEq (fn (a, b) => aconv a b) (assumptions, assumptions')

fun same_outcome (Leaves goals, Leaves goals') =
      ListPair.allEq same_goal (goals, goals')
  | same_outcome (Fails error, Fails error') = error = error'
  | same_outcome (Cutoff cutoff, Cutoff cutoff') = cutoff = cutoff'
  | same_outcome _ = false

fun leaves goals tactic goal =
  same_outcome (outcome tactic goal, Leaves goals)

(* The one goal a tactic leaves of a goal without assumptions. *)
fun leaves_term target tactic goal = leaves [([], target)] tactic goal

fun closes tactic goal = leaves [] tactic goal

(* A normalization budget with that limit (NONE: unbounded), and what
   [tactic budget] does to the goal and the normalization it charges. *)
fun charged tactic limit goal =
  let
    val budget =
      searchBudget.create
        {candidates = NONE, applications = NONE, normalization = limit}
  in
    (outcome (tactic budget) goal,
     #normalization (searchBudget.usage budget))
  end

(* What an invocation is charged does not depend on what earlier ones
   left behind: a repeated invocation has the outcome and the charge of
   the first, and each limit below that charge cuts it off where the
   limit is reached.  [tactic] is a budgeted public tactic with its
   arguments; the charge is returned. *)
fun replayed_charge tactic goal =
  let
    val (first, units) = charged tactic NONE goal
    val (again, repeated) = charged tactic NONE goal
    fun cut limit =
      case charged tactic (SOME limit) goal of
          (Cutoff (searchBudget.Normalization, usage), used) =>
            #normalization usage = limit andalso used = limit
        | _ => false
    val (bounded, at_limit) = charged tactic (SOME units) goal
  in
    if units > 1 andalso same_outcome (first, again) andalso
       repeated = units andalso
       List.all cut [0, 1, units div 2, units - 1] andalso
       same_outcome (first, bounded) andalso at_limit = units
    then SOME (first, units)
    else NONE
  end

(* [tactic] charges a repeated invocation as it charged the first, and
   [twin] -- the same invocation with rules and goal that differ in
   their constants' names only, never invoked before -- is cut off just
   below that charge exactly as a repeated invocation is, and charges it
   all when invoked again: a cutoff leaves nothing behind. *)
fun replays_with_twin (tactic, goal, expected)
                      (twin, twin_goal, twin_expected) =
  case replayed_charge tactic goal of
      NONE => false
    | SOME (result, units) =>
        let
          val (cold_cut, _) = charged twin (SOME (units - 1)) twin_goal
          val (warm_cut, _) = charged tactic (SOME (units - 1)) goal
          val (result', units') = charged twin NONE twin_goal
        in
          same_outcome (result, expected) andalso
          same_outcome (cold_cut, warm_cut) andalso
          same_outcome (result', twin_expected) andalso units' = units
        end

(* A supplied rule keeps its direction against the ambient rewrites that
   are its converses: they are suspended for the invocation.  The
   ambient simpset here holds identity and rigid rules over large right
   sides and an abstraction rule; fifty citations of a large tree are
   checked against it within the invocation's own budget, and each
   converse keeps the supplied rule from looping. *)
local
  open boolLib boolSyntax
in
fun converse_index_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "converseIndexFixture"
        val _ = new_constant ("ci_support",bool)
        val _ = new_constant ("ci_pred",(bool --> bool) --> bool)
        val _ = new_constant ("ci_bp",bool --> bool)
        val support = ``ci_support``
        val _ = Datatype.Datatype `ci_one = CiOne`
        val _ = new_constant ("ci_op",``:ci_one -> bool``)
        val singleton = Tactical.prove
          (``!v:ci_one. v = CiOne``,Tactical.EVERY
            [Tactic.GEN_TAC,bossLib.Cases_on `v`,Rewrite.REWRITE_TAC []])
        val x = mk_var ("x",bool)
        fun unary prefix n result = new_definition
          (prefix ^ Int.toString n ^ "_def",
           mk_eq (mk_comb (mk_var (prefix ^ Int.toString n,
                                   bool --> bool),x),result))
        val identity = List.tabulate (8,fn n => unary "ci_i" n x)
        val junk = unary "ci_j" 0 x
        val k = new_definition ("ci_k_def",``ci_k (x:bool) (y:bool) = T``)
        val junk_head = fst (dest_comb (lhs (concl (SPEC x junk))))
        fun chain 0 = x
          | chain n = mk_comb (junk_head,chain (n-1))
        val leaves = map (fn th =>
          let val head = fst (dest_comb (lhs (concl (SPEC x th))))
          in mk_comb (head,chain 80) end) identity
        fun pair [] = []
          | pair [item] = [item]
          | pair (left::right::rest) =
              list_mk_comb (``ci_k``,[left,right])::pair rest
        fun tree [item] = item
          | tree items = tree (pair items)
        val rhs = tree leaves
        val definitions = List.tabulate (50,fn n => unary "ci_g" n T)
        val citations = map (fn th =>
          Tactical.prove (mk_forall (x,mk_eq
            (lhs (concl (SPEC x th)),rhs)),
            Rewrite.REWRITE_TAC (k::definitions))) definitions
        val rigid_arguments = List.tabulate (20,fn n => new_definition
          ("ci_arg" ^ Int.toString n ^ "_def",mk_eq
            (mk_var ("ci_arg" ^ Int.toString n,bool),T)))
        val rigid_rhs = new_definition
          ("ci_rigid_rhs_def",``ci_rigid_rhs = T``)
        val rigid = map (fn argument => Tactical.prove
          (mk_eq (mk_comb (junk_head,lhs (concl argument)),
                  lhs (concl rigid_rhs)),
           Rewrite.REWRITE_TAC [junk,argument,rigid_rhs])) rigid_arguments
        val ambient = simpLib.++
          (pureSimps.pure_ss,simpLib.rewrites
            (singleton::identity @ rigid))
        (* Detection walks each citation's right side once per distinct
           subterm, so all fifty fit in the invocation's budget. *)
        val citations_fit = closes
          (clasimpLib.asm_full_simp ambient citations)
          ([support],``ci_i0 ci_support``)
        (* Against the context's simpset too, with room for 30000
           units: detection charges a few hundred per citation. *)
        val budgeted_fit = closes
          (clasimpLib.CLARSIMP_TAC_BUDGETED
             (searchBudget.create
                {candidates = NONE, applications = NONE,
                 normalization = SOME 30000})
             (map clasetLib.Simp citations))
          ([support,``ci_bp T``],``ci_bp ci_support``)
        val abs_rule = Tactical.prove
          (``(\x:bool. ci_g0 (ci_i0 x)) = (\x:bool. ci_k x x)``,
           Rewrite.REWRITE_TAC (k::definitions @ identity))
        val abs_ss = simpLib.++ (simpLib.empty_ss,simpLib.rewrites [abs_rule])
        val reverse = GSYM abs_rule
        val applied = AP_THM reverse ``ci_support``
        val singleton_ss =
          simpLib.++ (simpLib.empty_ss,simpLib.rewrites [singleton])
        fun simp ss arguments = clasimpLib.asm_full_simp ss arguments
        val checks =
          [citations_fit,budgeted_fit,
           (* An abstraction on the left and its application. *)
           leaves_term ``ci_pred (\x. ci_g0 (ci_i0 x))``
             (simp abs_ss [reverse]) ([],``ci_pred (\x. ci_k x x)``),
           leaves_term ``ci_bp ((\x. ci_g0 (ci_i0 x)) ci_support)``
             (simp abs_ss [applied])
             ([],``ci_bp ((\x. ci_k x x) ci_support)``),
           (* A rigid left side among twenty. *)
           leaves_term ``ci_bp (ci_j0 ci_arg0)``
             (simp ambient [GSYM (hd rigid)]) ([],``ci_bp ci_rigid_rhs``),
           leaves_term ``ci_bp ci_rigid_rhs``
             (simp ambient []) ([],``ci_bp (ci_j0 ci_arg0)``),
           (* A variable on the left: the suspended rule no longer
              rewrites every term of its type. *)
           leaves_term ``ci_op CiOne`` (simp singleton_ss [])
             ([],``ci_op y``),
           leaves_term ``ci_op y`` (simp singleton_ss [GSYM singleton])
             ([],``ci_op y``)]
        val _ = print ("CONVERSE_INDEX_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "native converse detection reuses RHS subtree inventories";
         if converse_index_fixture () then OK ()
         else die "converse detection exhausted an invocation budget");

(* A supplied rule rewrites [(a ++ b) ++ c] to [a ++ (b ++ c)] whether
   or not the simpset holds its converse, APPEND_ASSOC: held, it is
   suspended, and the rule does not loop.  The simpsets are a history of
   changes around the rewrites the last invocation indexed: a fragment
   holding the converse is added, filtered out again, and kept while an
   older fragment is filtered out instead.  Each gives what the same
   simpset built afresh gives. *)
val converse_goal = ([],``(P:num list -> bool) ((a ++ b) ++ c)``)
val converse_result = ``(P:num list -> bool) (a ++ (b ++ c))``

fun follows_converse rule history =
  List.all
    (fn (ss,fresh) =>
       let val result = outcome (clasimpLib.asm_full_simp ss [rule])
                          converse_goal
       in
         same_outcome (result,Leaves [([],converse_result)]) andalso
         same_outcome
           (result,outcome (clasimpLib.asm_full_simp (fresh ()) [rule])
                     converse_goal)
       end)
    history

val _ =
  check
    ("converse detection follows a rebuilt simpset",
     fn () =>
       let
         val converse = listTheory.APPEND_ASSOC
         fun is_converse theorem =
           aconv (concl (SPEC_ALL theorem)) (concl (SPEC_ALL converse))
         val older = boolTheory.AND_CLAUSES
         fun base () =
           simpLib.++ (pureSimps.pure_ss, simpLib.rewrites [older])
         fun build theorems =
           simpLib.++ (pureSimps.pure_ss, simpLib.rewrites theorems)
         val base_ss = base ()
         val added = simpLib.++ (base_ss, simpLib.rewrites [converse])
         val dropped =
           simpLib.filter_rewrites (not o is_converse o #2) added
         val older_dropped =
           simpLib.filter_rewrites
             (fn (_, theorem) =>
               not (aconv (concl theorem) (concl older)))
             added
       in
         follows_converse (GSYM converse)
           [(base_ss, base),
            (added, fn () => build [older, converse]),
            (dropped, base),
            (older_dropped, fn () => build [converse]),
            (added, fn () => build [older, converse])]
       end)

(* The same, removing from the middle of six rewrites while the ones
   after it stay shared: the converse itself, then another rewrite
   with the converse kept, each time from and back to all six. *)
val _ =
  check
    ("converse detection follows a removal from the middle",
     fn () =>
       let
         val converse = listTheory.APPEND_ASSOC
         val other = listTheory.LENGTH_APPEND
         fun same theorem theorem' =
           aconv (concl (SPEC_ALL theorem)) (concl (SPEC_ALL theorem'))
         val six =
           [listTheory.APPEND_NIL, listTheory.MAP_APPEND, other,
            converse, listTheory.REVERSE_APPEND, listTheory.FLAT_APPEND]
         fun build theorems () =
           simpLib.++ (pureSimps.pure_ss, simpLib.rewrites theorems)
         val all = build six ()
         fun without theorem =
           (simpLib.filter_rewrites (not o same theorem o #2) all,
            build (List.filter (not o same theorem) six))
       in
         follows_converse (GSYM converse)
           [(all, build six), without converse, (all, build six),
            without other, (all, build six)]
       end)

end

(* Tactic controls among the arguments stay controls, never rules. *)
fun input_controls_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
  let
    val _ = new_theory "inputControlsFixture"
    val _ = new_constant ("input_control_p",bool)
    val _ = new_constant ("input_control_q",bool)
    val f = new_definition
      ("input_control_f_def", ``input_control_f (x:bool) = T``)
    val g = new_definition
      ("input_control_g_def", ``input_control_g (x:bool) (y:bool) = T``)
    val i = new_definition
      ("input_control_i_def", ``input_control_i (x:bool) = T``)
    val o_def = new_definition
      ("input_control_o_def", ``input_control_o (x:bool) = T``)
    val proposition = Parse.Term [QUOTE "input_control_p"]
    val target = ``input_control_f input_control_p``
    val rewritten = ``input_control_f T``
    val goal = ([proposition],target)
    val ss = pureSimps.pure_ss
    fun checked tactic (original as (assumptions,target)) =
      let
        val (goals,validate) = Tactical.VALID tactic original
          (Context.snapshot ())
        val theorem = validate (map (fn residual =>
          Tactical.prove_goal
            (residual,Rewrite.REWRITE_TAC [f,g,i,o_def])) goals)
        val _ = if aconv (concl theorem) target andalso
                   List.all (fn tm => boolSyntax.tmem tm assumptions)
                     (hyp theorem) then ()
                else raise Fail "input control validation"
      in goals end
    fun retained tactic = case checked tactic goal of
        [(assumptions,result)] => aconv result target andalso
          boolSyntax.tmem proposition assumptions
      | _ => false
    val ordinary = case checked (clasimpLib.asm_full_simp ss []) goal of
        [(_,result)] => aconv result rewritten
      | _ => false
    val ignored = markerLib.IgnAsm [QUOTE "input_control_p"]
    val unsafe = retained
      (clasimpLib.asm_full_simp ss [markerLib.NoAsms])
    val safe = retained
      (clasimpLib.safe_asm_full_simp ss [markerLib.NoAsms])
    val selected = retained (clasimpLib.asm_full_simp ss [ignored])
    val selective_goal = ([proposition,``input_control_q``],
      ``input_control_g input_control_p input_control_q``)
    val selective = case checked
      (clasimpLib.asm_full_simp ss [ignored]) selective_goal of
        [(_,result)] => aconv result ``input_control_g input_control_p T``
      | _ => false
    val mutual_goal = ([proposition,
      ``input_control_g input_control_p input_control_q``],
      ``input_control_f input_control_q``)
    val mutual = case checked
      (clasimpLib.asm_full_simp ss [markerLib.NoAsms]) mutual_goal of
        [(asms,result)] => aconv result (#2 mutual_goal) andalso
          boolSyntax.tmem (hd (tl (#1 mutual_goal))) asms
      | _ => false
    val conditional = DISCH proposition
      (SPEC ``input_control_q`` f)
    val conditional_goal = ([proposition],``input_control_f input_control_q``)
    val supplied = case checked (clasimpLib.asm_full_simp ss
      [markerLib.NoAsms,conditional]) conditional_goal of
        [(_,result)] => aconv result (#2 conditional_goal)
      | _ => false
    val conditional_control = null
      (checked (clasimpLib.asm_full_simp ss [conditional]) conditional_goal)
    val name = "input_control_abbreviated"
    val abbreviation = markerSyntax.mk_abbrev (name,proposition)
    val abbr_goal = ([abbreviation],
      mk_comb (``input_control_f``,mk_var (name,bool)))
    val abbreviated = case checked (clasimpLib.asm_full_simp ss
      [markerLib.Abbr [QUOTE name],markerLib.NoAsms]) abbr_goal of
        [(_,result)] => aconv result target
      | _ => false
    val forward = Tactical.prove
      (``!x. input_control_i x = input_control_o x``,
       Rewrite.REWRITE_TAC [i,o_def])
    val labelled = markerLib.MK_LABEL ("input-control",forward)
    val labelled_goal = ([concl labelled],
      ``input_control_f (input_control_i input_control_p)``)
    val label_ss = simpLib.++ (ss,simpLib.rewrites [boolLib.GSYM forward])
    val label = (case checked (clasimpLib.asm_full_simp label_ss
      [markerLib.L "input-control",markerLib.NoAsms]) labelled_goal of
        [(_,result)] => aconv result
          ``input_control_f (input_control_o input_control_p)``
      | _ => false) handle searchBudget.LimitReached _ => false
    val safe_label = (case checked (clasimpLib.safe_asm_full_simp label_ss
      [markerLib.L "input-control",markerLib.NoAsms]) labelled_goal of
        [(_,result)] => aconv result
          ``input_control_f (input_control_o input_control_p)``
      | _ => false) handle searchBudget.LimitReached _ => false
    val checks = [ordinary,unsafe,safe,selected,selective,mutual,supplied,
                  conditional_control,abbreviated,label,safe_label]
    val _ = print ("INPUT_CONTROL_RESULTS " ^
      String.concatWith " " (map Bool.toString checks) ^ "\n")
  in List.all I checks end;

  in Portable.finally (fn () => Context.restore saved) run () end;

val _ =
  (tprint "public simplification retains tactic directives";
   if input_controls_fixture () then OK ()
   else die "a tactic directive was lost");

(* Public citations retain their direction against an ambient converse. *)
fun public_binding_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "publicBindingFixture"
        val g = new_definition ("pb_g_def", ``pb_g (x:bool) = T``)
        val h = new_definition ("pb_h_def", ``pb_h (x:bool) = T``)
        val p = new_definition ("pb_p_def", ``pb_p (x:bool) = T``)
        val _ = new_constant ("pb_support",bool)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC [g,h,p])
        val forward = proof ``!x. pb_g x = pb_h x``
        val backward = proof ``!x. pb_h x = pb_g x``
        val fact = Drule.ADD_ASSUM ``pb_support:bool``
          (proof ``!x. pb_p (pb_h x)``)
        val goal = ([``pb_support:bool``],``pb_p (pb_g x)``)
        val compiles = ref 0
        fun record (item as (theorem,_)) =
          let
            val (_,equation) = boolSyntax.strip_imp_only
              (concl (Drule.SPEC_ALL theorem))
            val (left,right) = boolSyntax.dest_eq equation
            val _ = if null (hyp theorem) andalso
                       aconv (fst (strip_comb left)) ``pb_g`` andalso
                       aconv (fst (strip_comb right)) ``pb_h``
                    then compiles := !compiles + 1 else ()
          in [item] end handle HOL_ERR _ => [item]
        val _ = BasicProvers.augment_srw_ss
          [simpLib.named_rewrites "public_binding_converse" [backward],
           simpLib.SSFRAG
             {name=SOME "public_binding_compile",convs=[],rewrs=[],
              ac=[],dprocs=[],congs=[],filter=SOME record}]
        val checked_valid = ref false
        fun checked tactic (original as (assumptions,target)) =
          let
            val _ = checked_valid := false
            val (remaining,validate) = test_valid tactic original
            val proofs = map
              (fn residual => Tactical.prove_goal
                (residual,Rewrite.REWRITE_TAC [g,h,p])) remaining
            val theorem = validate proofs
            val _ = if aconv (concl theorem) target andalso
                       List.all (fn tm => boolSyntax.tmem tm assumptions)
                         (hyp theorem) then ()
                    else raise Fail "public binding validation"
            val _ = checked_valid := true
          in null remaining end
          handle HOL_ERR _ => false | searchBudget.LimitReached _ => false
        fun budget () = searchBudget.create
          {candidates=SOME 10000,applications=SOME 1000,
           normalization=SOME 10000}
        fun exercise (make_tactic,wrap) =
          let val prefix = !compiles
              val closed = checked (make_tactic (budget ())
                [wrap forward,fact]) goal
          in [closed,!compiles = prefix + 1] end
        val budgeted = List.concat (map exercise
          [(clasimpLib.FORCE_TAC_BUDGETED,I),
           (clasimpLib.CLARSIMP_TAC_BUDGETED,I),
           (clasimpLib.FORCE_TAC_BUDGETED,clasetLib.Simp),
           (clasimpLib.CLARSIMP_TAC_BUDGETED,clasetLib.Simp)])
        fun public make_tactic =
          let val prefix = !compiles
              val closed = checked
                (make_tactic [clasetLib.Simp forward,fact]) goal
          in [closed,!compiles = prefix + 1] end
        val defaults = List.concat (map public
          [clasimpLib.AUTO_TAC,clasimpLib.FORCE_TAC,
           clasimpLib.FASTFORCE_TAC,clasimpLib.SLOWSIMP_TAC,
           clasimpLib.BESTSIMP_TAC,clasimpLib.CLARSIMP_TAC])
        fun observed ss = simpLib.++ (ss,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME record})
        val converse = observed (simpLib.++
          (boolSimps.bool_ss,simpLib.rewrites [backward]))
        fun direct make_tactic =
          let val prefix = !compiles
              val closed = checked (make_tactic converse [forward,fact]) goal
          in [closed,!compiles = prefix + 1] end
        val standalone = List.concat (map direct
          [clasimpLib.asm_full_simp,clasimpLib.safe_asm_full_simp])
        fun explicit make_tactic =
          let
            val ss = simpLib.++ (observed boolSimps.bool_ss,
              simpLib.rewrites [BoundedRewrites.Once forward,fact])
            val closed = checked (make_tactic clasetLib.empty_cs ss) goal
            val exhausted = not (checked (simpLib.SIMP_TAC ss [])
              ([``pb_support:bool``],``pb_g x = pb_h x``))
          in [closed,exhausted] end
        val contextual = List.concat (map explicit
          [clasimpLib.CS_AUTO_TAC {blast=0,depth=0},clasimpLib.CS_FORCE_TAC,
           clasimpLib.CS_FASTFORCE_TAC,clasimpLib.CS_SLOWSIMP_TAC,
           clasimpLib.CS_BESTSIMP_TAC,clasimpLib.CS_CLARSIMP_TAC])
        fun quota make_tactic =
          let
            val prefix = !compiles
            val closed = checked (make_tactic
              [clasetLib.Simp (BoundedRewrites.Once forward),fact])
              ([``pb_support:bool``],``pb_p (pb_g x) /\ pb_p (pb_g y)``)
          in [!checked_valid andalso not closed,!compiles = prefix + 1] end
        val limited = List.concat (map quota
          [clasimpLib.AUTO_TAC,clasimpLib.CLARSIMP_TAC])
        fun adapter make_tactic arguments =
          clasimpLib.process_clasimp_args
            (fn cs => fn ss => fn _ => make_tactic cs ss)
            clasetLib.empty_cs converse arguments
        fun bridge make_tactic =
          let val prefix = !compiles
              val closed = checked (adapter make_tactic
                [clasetLib.Simp forward,fact]) goal
          in [closed,!compiles = prefix + 1] end
        val adapters = List.concat (map bridge
          [clasimpLib.CS_AUTO_TAC {blast=0,depth=0},clasimpLib.CS_FORCE_TAC,
           clasimpLib.CS_FASTFORCE_TAC,clasimpLib.CS_SLOWSIMP_TAC,
           clasimpLib.CS_BESTSIMP_TAC,clasimpLib.CS_CLARSIMP_TAC])
        fun bridge_quota make_tactic =
          let val prefix = !compiles
              val closed = checked (adapter make_tactic
                [clasetLib.Simp (BoundedRewrites.Once forward),fact])
                ([``pb_support:bool``],``pb_p (pb_g x) /\ pb_p (pb_g y)``)
          in [!checked_valid andalso not closed,!compiles = prefix + 1] end
        val adapter_limits = List.concat (map bridge_quota
          [clasimpLib.CS_AUTO_TAC {blast=0,depth=0},
           clasimpLib.CS_CLARSIMP_TAC])
        fun control_bridge arguments target =
          let val prefix = !compiles
              val closed = checked (adapter clasimpLib.CS_CLARSIMP_TAC
                arguments) target
          in [!checked_valid,closed,!compiles = prefix + 1] end
        val control_use = control_bridge
          [BoundedRewrites.Once forward,fact] goal
        val control_limit = control_bridge
          [BoundedRewrites.Once forward,fact]
          ([``pb_support:bool``],``pb_p (pb_g x) /\ pb_p (pb_g y)``)
        val replay_prefix = !compiles
        val replay_closed = checked
          (adapter (fn cs => fn ss => Tactical.THEN
            (Tactical.TRY (clasimpLib.CS_CLARSIMP_TAC cs ss),
             Tactical.TRY (clasimpLib.CS_CLARSIMP_TAC cs ss)))
            [BoundedRewrites.Once forward,fact])
          ([``pb_support:bool``],``pb_p (pb_g x) /\ pb_p (pb_g y)``)
        val replay = [!checked_valid andalso not replay_closed,
                      !compiles = replay_prefix + 1]
        fun nested exception_case =
          clasimpLib.process_clasimp_args
            (fn cs => fn ss => fn _ => fn inner => fn ctxt =>
              let
                val child = clasimpLib.process_clasimp_args
                  (fn _ => fn _ => fn _ =>
                    if exception_case then
                      (fn _ => fn _ => raise Fail "adapter child")
                    else Tactical.ALL_TAC)
                  clasetLib.empty_cs boolSimps.bool_ss []
                val _ = (ignore (child inner ctxt)
                         handle Fail "adapter child" => ())
              in clasimpLib.CS_CLARSIMP_TAC cs ss inner ctxt end)
            clasetLib.empty_cs converse [clasetLib.Simp forward,fact]
        fun escaped exception_case =
          let
            val captured = ref converse
            val packaging = clasimpLib.process_clasimp_args
              (fn _ => fn ss => fn _ =>
                (captured := ss;
                 if exception_case then
                   (fn _ => fn _ => raise Fail "adapter escape")
                 else Tactical.ALL_TAC))
              clasetLib.empty_cs converse [clasetLib.Simp forward,fact]
            val _ = (ignore (residual packaging goal)
                     handle Fail "adapter escape" => ())
          in not (checked
               (clasimpLib.CS_CLARSIMP_TAC clasetLib.empty_cs (!captured))
               goal) end
        val scopes = [checked (nested false) goal,checked (nested true) goal,
                      escaped false,escaped true]
        val bridge_checks = adapters @ adapter_limits @
          control_use @ [hd control_limit,not (hd (tl control_limit)),
                         List.last control_limit] @ replay @ scopes
        val _ = print ("ADAPTER_BINDING_RESULTS " ^
          String.concatWith " " (map Bool.toString bridge_checks) ^ "\n")
        val checks = budgeted @ defaults @ standalone @ contextual @ limited
        val _ = print ("PUBLIC_BINDING_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I (checks @ bridge_checks) end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "public tactics bind citations before converse reduction";
         if public_binding_fixture () then OK ()
         else die "public citation loses direction or compiles again");

(* Each explicit entry, given the claset and simpset the context would
   have after a rule declaration and a simpset extension, does what its
   context entry does once the context has them, theorem arguments
   included. *)
fun explicit_entry_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "explicitEntryFixture"
        val p = new_definition ("ee_p_def", ``ee_p (x:bool) = T``)
        val q = new_definition ("ee_q_def", ``ee_q (x:bool) = T``)
        val r = new_definition ("ee_r_def", ``ee_r (x:bool) = T``)
        val s = new_definition ("ee_s_def", ``ee_s (x:bool) = T``)
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC [p,q,r,s])
        val (introduction,converse) =
          directions (proof ``!x. ee_q x = ee_p x``)
        val rewrite = proof ``!x. ee_r x = ee_q x``
        val argument = proof ``!x. ee_s x = ee_r x``
        val goal = ([],``ee_s a ==> ee_p a``)
        val spec = {kind=clasetRules.Intro,safe=true,prio=NONE}
        val name = "explicit_entry_introduction"
        val back = {kind=clasetRules.Dest,safe=false,prio=NONE}
        val inverse = ("explicit_entry_converse",converse)
        val entries =
          [(clasimpLib.AUTO_TAC,
            clasimpLib.CS_AUTO_USING_TAC {blast=4,depth=2}),
           (clasimpLib.FORCE_TAC,clasimpLib.CS_FORCE_USING_TAC),
           (clasimpLib.FASTFORCE_TAC,clasimpLib.CS_FASTFORCE_USING_TAC),
           (clasimpLib.SLOWSIMP_TAC,clasimpLib.CS_SLOWSIMP_USING_TAC),
           (clasimpLib.BESTSIMP_TAC,clasimpLib.CS_BESTSIMP_USING_TAC),
           (clasimpLib.CLARSIMP_TAC,clasimpLib.CS_CLARSIMP_USING_TAC)]
        fun contextual () =
          map (fn (entry,_) => outcome (entry [argument]) goal) entries
        val unchanged = contextual ()
        val claset =
          clasetLib.add_rule spec (name,introduction)
            (clasetLib.add_rule back inverse (clasetLib.the_claset ()))
        val simpset =
          simpLib.++ (clasimpLib.clasimp_ss (),simpLib.rewrites [rewrite])
        val explicit =
          map (fn (_,entry) => outcome (entry claset simpset [argument]) goal)
            entries
        val _ = clasetLib.temp_add_rule back inverse
        val _ = clasetLib.temp_add_rule spec (name,introduction)
        val _ = BasicProvers.augment_srw_ss [simpLib.rewrites [rewrite]]
        val changed = contextual ()
        val _ = clasetLib.temp_delrule name
        val _ = clasetLib.temp_delrule (#1 inverse)
      in
        List.all (fn result => not (same_outcome (result,Leaves [])))
          unchanged andalso
        List.all (fn result => same_outcome (result,Leaves [])) changed andalso
        ListPair.allEq same_outcome (changed,explicit)
      end
  in Portable.finally (fn () => Context.restore saved) run () end

val _ = (tprint "explicit clasimp entries act as the context entries do";
         if explicit_entry_fixture () then OK ()
         else die "an explicit entry differs from its context entry");


(* A selftest binary starts with no theory segment open, so a datatype
   has nowhere to be declared until one is. *)
val _ = Theory.new_theory "clasimpHookSelftest"

val budget_cycle_left_def =
  new_definition
    ("budget_cycle_left_def", ``budget_cycle_left = T``)
val budget_cycle_right_def =
  new_definition
    ("budget_cycle_right_def", ``budget_cycle_right = T``)
val budget_cycle_lr =
  Tactical.prove
    (``budget_cycle_left <=> budget_cycle_right``,
     Rewrite.REWRITE_TAC
       [budget_cycle_left_def, budget_cycle_right_def])
val budget_cycle_rl =
  Tactical.prove
    (``budget_cycle_right <=> budget_cycle_left``,
     Rewrite.REWRITE_TAC
       [budget_cycle_left_def, budget_cycle_right_def])

(* clasimpLib is loaded before this selftest unit, so this datatype exercises
   the live TypeBase hook rather than the registration catch-up sweep. *)
val _ = Datatype.Datatype
  `clasimp_hook_after_load = ClasimpHookAfter bool bool`

fun same_goals left right =
  ListPair.allEq
    (fn (goal1, goal2) => boolSyntax.goal_eq goal1 goal2)
    (left, right)

val solver_ss = simpLib.clear_rules (clasimpLib.clasimp_ss ())
val safe_simp = clasimpLib.safe_asm_full_simp solver_ss []

val _ =
  check
    ("CLARSIMP reports a zero normalization budget before traversal",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = NONE, applications = NONE,
              normalization = SOME 0}
       in
         ((ignore
             (test_valid
                (clasimpLib.CLARSIMP_TAC_BUDGETED budget [])
                ([], ``T ∧ T``));
           false)
          handle searchBudget.LimitReached
                   (searchBudget.Normalization, used) =>
                   #normalization used = 0
               | _ => false)
       end)

val _ =
  check
    ("CLARSIMP charges its invocation normalization budget",
     fn () =>
       let
         val budget = searchBudget.unbounded ()
         val _ =
           test_valid
             (clasimpLib.CLARSIMP_TAC_BUDGETED budget [])
             ([], ``T ∧ T``)
       in
         #normalization (searchBudget.usage budget) > 0
       end)

val nested_arith_budget_goal : Abbrev.goal =
  ([``(budget_a:num) <= budget_b``,
    ``budget_b <= budget_c``],
   ``budget_a <= budget_c``)

val _ =
  check
    ("CLARSIMP charges nested arithmetic to its invocation",
     fn () =>
       let
         val funded = searchBudget.unbounded ()
         val closed =
           valid_closes
             (clasimpLib.CLARSIMP_TAC_BUDGETED funded [])
             nested_arith_budget_goal
         val used = searchBudget.usage funded
         val zero =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         (* An answer the funded run left behind would cost nothing;
            the question is asked afresh. *)
         val _ = linarithLib.clear_linarith_caches ()
         val cutoff =
           ((ignore
               (test_valid
                 (clasimpLib.CLARSIMP_TAC_BUDGETED zero [])
                 nested_arith_budget_goal);
             false)
            handle searchBudget.LimitReached
                     (searchBudget.Candidate, usage) =>
                     #candidates usage = 0
                 | _ => false)
       in
         closed andalso #candidates used > 0 andalso cutoff
       end)

(* A simpset derived through derive_simpset is the simpset the
   derivation makes, and an invocation over it decides with the
   procedures and the rows it carries: the order of a chain, the
   arithmetic of its rows. *)
val _ =
  check
    ("an invocation over a derived simpset decides as over the derivation",
     fn () =>
       let
         val base =
           simpLib.++
             (simpLib.++ (boolSimps.bool_ss,
                          orderLib.ORDER_ss_leaving
                            linarithLib.decides_relation),
              linarithLib.LINARITH_ss)
         fun derive ss =
           simpLib.++ (ss, simpLib.rewrites [arithmeticTheory.SUC_SUB1])
         (* The second simpset derived from base is the one that finds
            its decision base by derivation. *)
         val _ = clasimpLib.derive_simpset derive base
         val derived = clasimpLib.derive_simpset derive base
         val arithmetic =
           ([] : term list,
            ``(m:num) < n /\ n < p ==> m + 1 < SUC p - 1``)
         val order =
           ([] : term list,
            ``relation$WeakLinearOrder le ==> le a b /\ le b c ==>
              le (a:'a) c``)
       in
         List.all
           (valid_closes (clasimpLib.asm_full_simp derived []))
           [arithmetic, order] andalso
         List.all
           (valid_closes (clasimpLib.asm_full_simp (derive base) []))
           [arithmetic, order]
       end)

(* derive_simpset applies its derivation to the stripped simpset only
   when an invocation first asks for the decision base, long after the
   call.  A derivation that cannot be applied there leaves the invocation
   the base it would have had without derive_simpset. *)
val _ =
  check
    ("a derivation that fails on the stripped simpset decides as before",
     fn () =>
       let
         val base = simpLib.++ (boolSimps.bool_ss, linarithLib.LINARITH_ss)
         fun derive ss =
           if Lib.mem linarithLib.linarith_fragment_name
                (simpLib.ssfrag_names_of ss)
           then simpLib.++ (ss, simpLib.rewrites [arithmeticTheory.SUC_SUB1])
           else raise mk_HOL_ERR "selftest" "derive" "no arithmetic"
         val _ = clasimpLib.derive_simpset derive base
         val derived = clasimpLib.derive_simpset derive base
       in
         valid_closes (clasimpLib.asm_full_simp derived [])
           ([], ``(m:num) < n /\ n < p ==> m + 1 < SUC p - 1``)
       end)

(* An invocation's directives build its simpset from the ambient one,
   and from the second such simpset on its decision procedures are found
   by the same derivation from the ambient simpset without them.  Each
   invocation below has a split of its own, and each still decides the
   arithmetic and the order of a chain. *)
val _ =
  check
    ("invocations with their own Split arguments decide as the ambient set",
     fn () =>
       let
         val splits =
           map (markerLib.Split o TypeBase.case_pred_disj_of)
             [``:bool``, ``:num``, ``:'a option``, ``:'a list``]
         val goals =
           [([] : term list, ``(m:num) < n /\ n < p ==> m + 1 < p``),
            ([] : term list,
             ``relation$WeakLinearOrder le ==> le a b /\ le b c ==>
               le (a:'a) c``)]
       in
         List.all
           (fn split =>
              List.all (valid_closes (clasimpLib.AUTO_TAC [split])) goals)
           splits
       end)

(* The rules an invocation is given reach the arithmetic solver's
   context as well as its simpset.  A rule is no fact the solver can
   search, so one that never fires costs the same whether or not it is
   about arithmetic: [K x y = x] at num and at bool list differ only
   there.  The side condition clasimp_q a of the assumption stays open,
   and the solver is asked about it under each. *)
val _ =
  check
    ("an arithmetic rule that never fires costs the solver nothing",
     fn () =>
       let
         val goal =
           ([], ``(!x:'a. clasimp_q x ==> (clasimp_g x = x)) ==>
                  (clasimp_g (clasimp_a:'a) = clasimp_a)``)
         fun at ty =
           Thm.INST_TYPE [alpha |-> ty, beta |-> ty] combinTheory.K_THM
         fun run rule =
           let
             val budget = searchBudget.unbounded ()
             val residues =
               #1 (test_valid
                     (clasimpLib.CLARSIMP_TAC_BUDGETED budget [rule]) goal)
           in
             (residues, searchBudget.usage budget)
           end
         val (other, other_used) = run (at ``:bool list``)
         val (arithmetic, arithmetic_used) = run (at ``:num``)
       in
         same_goals other arithmetic andalso other_used = arithmetic_used
       end)

(* A universal over a conjunction is split where a conjunct is an
   implication from an equation fixing the variable, and the one-point
   rule reads that conjunct off; the other conjunct stays quantified. *)
val _ =
  check
    ("a quantified one-point conjunct is read off",
     fn () =>
       case residual (clasimpLib.CLARSIMP_TAC [])
              ([], ``(!x:'a. (x = one_point_a ==> one_point_p x) /\
                             one_point_q x) ==> one_point_r``) of
           [(assumptions, conclusion)] =>
             aconv conclusion ``one_point_r : bool`` andalso
             length assumptions = 2 andalso
             List.all
               (fn expected => List.exists (aconv expected) assumptions)
               [``one_point_p (one_point_a:'a) : bool``,
                ``!x:'a. one_point_q x``]
         | _ => false)

(* The simplifier proves a rewrite's side condition by simplifying it,
   and that asks about the conditions of the rewrites inside it, a level
   deeper each time, as deep as the simpset's condition depth.  Below,
   two rules rewrite each level's atom and both have the next level's
   atom as their condition, so every level asks about the next one
   twice; and none of the conditions is provable, so each is answered in
   full.  Answered afresh each time the chain costs twice as much per
   level; a condition already answered under the same assumptions and
   side conditions is answered once, and the chain costs its depth.  In
   the second goal the two rules state their condition the two ways
   round, which is one question.  Both goals stay open, and CLARSIMP
   comes back, failing on a goal it leaves as it was, within a
   normalization budget that answering afresh exceeds more than twice
   over. *)
fun comes_back_unproved rules goal =
  let
    val budget =
      searchBudget.create
        {candidates = NONE, applications = NONE,
         normalization = SOME 1000000}
  in
    case test_valid (clasimpLib.CLARSIMP_TAC_BUDGETED budget rules) goal
     of ([], _) => false
      | _ => true
  end
  handle searchBudget.LimitReached _ => false
       | Feedback.HOL_ERR error =>
           Feedback.top_function_of error = "CHANGED_TAC"

(* A fact's hypotheses fix its free variables, as a fact proved from a
   context assumption fixes them in Isabelle, so the parameter AUTO_TAC
   makes of a bound [x] is not the fact's [x], and [Rh x] says nothing
   about it: the search leaves that goal open, where a proof of it from
   the fact would generalise a variable the fact's hypothesis mentions. *)
val _ =
  check
    ("a fact's fixed variable is not the goal's bound one",
     fn () =>
       case total
              (fn () =>
                 clasimpLib.AUTO_TAC [Thm.ASSUME ``Rh (x:num) : bool``]
                   ([], ``!x:num. Rh x``) (Context.snapshot ())) () of
           SOME (_ :: _, _) => true
         | _ => false)

val repeated_c_def =
  new_definition ("repeated_c_def",
                  ``repeated_c (n:num) (x:'a) = T``)
val repeated_f_def =
  new_definition
    ("repeated_f_def",
     ``repeated_f (x:'a) (y:'a) = if repeated_c 0 x then x else y``)
val repeated_g_def =
  new_definition ("repeated_g_def", ``repeated_g (n:num) (x:'a) = x``)
val repeated_h_def =
  new_definition
    ("repeated_h_def",
     ``repeated_h (x:'a) (y:'a) =
         if repeated_g 0 x = repeated_g 0 y then x else y``)

fun repeated_rule statement =
  Tactical.prove
    (statement,
     Tactical.THEN
       (Rewrite.REWRITE_TAC
          [repeated_c_def, repeated_f_def, repeated_g_def, repeated_h_def],
        Tactical.THEN
          (Tactical.REPEAT Tactic.STRIP_TAC, Rewrite.ASM_REWRITE_TAC [])))

val _ =
  check
    ("a condition every level asks twice is answered once",
     fn () =>
       comes_back_unproved
         (map repeated_rule
          [``!x y. repeated_c 0 x ==> (repeated_f x y = (x:'a))``,
           ``!n (x:'a). repeated_c (SUC n) x ==> (repeated_c n x <=> T)``,
           ``!n (x:'a).
               repeated_c (SUC n) x ==> (repeated_c n x <=> x = x)``])
         ([], ``repeated_q (repeated_f repeated_a (repeated_b:'a)) : bool``))

val _ =
  check
    ("an equation condition asked both ways round is answered once",
     fn () =>
       comes_back_unproved
         (map repeated_rule
          [``!x y. repeated_g 0 x = repeated_g 0 y ==>
                   (repeated_h x y = (x:'a))``,
           ``!n (x:'a) y.
               repeated_g (SUC n) x = repeated_g (SUC n) y ==>
               (repeated_g n x = repeated_g n y <=> T)``,
           ``!n (x:'a) y.
               repeated_g (SUC n) y = repeated_g (SUC n) x ==>
               (repeated_g n x = repeated_g n y <=> T)``])
         ([], ``repeated_q (repeated_h repeated_a (repeated_b:'a)) : bool``))

val _ =
  check
    ("CLARSIMP charges literal fact insertion to its invocation",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = NONE, applications = SOME 0,
              normalization = NONE}
       in
         ((ignore
             (test_valid
                (clasimpLib.CLARSIMP_TAC_BUDGETED budget
                   [boolTheory.TRUTH])
                ([], ``T``));
           false)
          handle searchBudget.LimitReached
                   (searchBudget.Application, used) =>
                   #applications used = 0
               | _ => false)
       end)

val _ =
  check
    ("cyclic simp rules report a typed normalization limit",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = NONE, applications = NONE,
              normalization = SOME 100}
       in
         ((ignore
             (test_valid
                (clasimpLib.CLARSIMP_TAC_BUDGETED budget
                   [budget_cycle_lr, budget_cycle_rl])
                ([], ``budget_cycle_left``));
           false)
          handle searchBudget.LimitReached
                   (searchBudget.Normalization, used) =>
                   #normalization used = 100
               | _ => false)
       end)

val _ =
  check
    ("safe solver accepts an alpha-matching assumption",
     fn () =>
       valid_closes safe_simp
         ([``(\x:'a. P x) a : bool``], ``(\y:'a. P y) a : bool``))

val _ =
  check
    ("safe solver proves an alpha-reflexive equality",
     fn () =>
       valid_closes safe_simp
         ([], ``(\x:'a. f x) = (\y:'a. f y)``))

val _ =
  check
    ("safe solver proves truth",
     fn () => valid_closes safe_simp ([], boolSyntax.T))

val _ =
  check
    ("safe solver closes from a false assumption",
     fn () =>
       valid_closes safe_simp
         ([boolSyntax.F], ``clasimp_false_goal:bool``))

val _ =
  check
    ("safe solver does not instantiate an existential witness",
     fn () =>
       case residual safe_simp
         ([``P (clasimp_witness:'a) : bool``], ``?x:'a. P x``) of
           [goal] =>
             boolSyntax.goal_eq
               goal
                 ([``P (clasimp_witness:'a) : bool``], ``?x:'a. P x``)
         | _ => false)

val _ =
  check
    ("conditional witnesses retain every context theorem's support",
     fn () =>
       let
         val left = ``clasimp_witness_p (3:num) : bool``
         val right = ``clasimp_witness_q (3:num) : bool``
         val condition =
           ``?n:num. clasimp_witness_p n /\ clasimp_witness_q n``
         fun prove context_thms =
           clasimpLib.witness_subgoaler
             {stack = [],
              context_thms = context_thms,
              recurse = Thm.REFL} condition
         val proved = prove [Thm.ASSUME left, Thm.ASSUME right]
         val missing = prove [Thm.ASSUME left]
         val hypotheses = Thm.hyp proved
       in
         Term.aconv (Thm.concl proved)
           (boolSyntax.mk_eq (condition, boolSyntax.T)) andalso
         length hypotheses = 2 andalso
         List.exists (Term.aconv left) hypotheses andalso
         List.exists (Term.aconv right) hypotheses andalso
         Term.aconv (Thm.concl missing)
           (boolSyntax.mk_eq (condition, condition))
       end)

val _ =
  check
    ("conditional witnesses rebuild three separately supported conjuncts",
     fn () =>
       let
         val condition =
           ``?n:num. witness3_p n /\ witness3_q n /\ witness3_r n``
         val context_thms =
           map Thm.ASSUME
             [``witness3_p (3:num) : bool``, ``witness3_q (3:num) : bool``,
              ``witness3_r (3:num) : bool``]
         val result =
           clasimpLib.witness_subgoaler
             {stack = [], context_thms = context_thms,
              recurse = Thm.REFL} condition
       in
         Term.aconv (Thm.concl result)
           (boolSyntax.mk_eq (condition, boolSyntax.T))
       end)

val _ =
  check
    ("conditional witness matching follows nested conjunctions",
     fn () =>
       let
         val condition =
           ``((?n:num. witness_p n) /\ witness_q) /\ witness_r``
         val assumption =
           ``(witness_p (3:num) /\ witness_q) /\ witness_r``
         val result =
           clasimpLib.witness_subgoaler
             {stack = [], context_thms = [Thm.ASSUME assumption],
              recurse = Thm.REFL} condition
       in
         Term.aconv (Thm.concl result)
           (boolSyntax.mk_eq (condition, boolSyntax.T))
       end)

val _ =
  check
    ("conditional witnesses come from the conjuncts of a context theorem",
     fn () =>
       let
         val condition = ``?n:num. witness_p n /\ witness_q n``
         val assumption =
           ``witness_p (3:num) /\ witness_q (3:num) /\ witness_r``
         val result =
           clasimpLib.witness_subgoaler
             {stack = [], context_thms = [Thm.ASSUME assumption],
              recurse = Thm.REFL} condition
       in
         Term.aconv (Thm.concl result)
           (boolSyntax.mk_eq (condition, boolSyntax.T)) andalso
         List.all (Term.aconv assumption) (Thm.hyp result)
       end)

(* Transporting respectfulness through the relation in its own premise
   can keep generating larger side conditions after the ordinary pass
   has already left the only goal that needs proving. *)
val _ = check
  ("respectfulness facts leave the independent consequent alone",
   fn () => List.all (fn tactic =>
     leaves_term ``q:bool``
       (tactic [sumTheory.INL_RSP,sumTheory.INR_RSP])
       ([], ``p ==> (q:bool)``))
     [clasimpLib.CLARSIMP_TAC,clasimpLib.AUTO_TAC])

(* A conditional cancellation law can also fire on the equation in
   its own premise. Use the actual premise before simplifying it. *)
local
  val facts = [listTheory.MEM_APPEND_lemma]
  val given =
    [``(a:num list) ++ [x] ++ b = c ++ [x] ++ d``,
     ``~MEM (x:num) a``, ``~MEM (x:num) b``]
in
  val _ = check
    ("FORCE takes the suffix equation from a cancellation law",
     fn () => closes (clasimpLib.FORCE_TAC facts)
       (given, ``(b:num list) = d``))
  val _ = check
    ("explicit FORCE uses the context's cancellation rule",
     fn () =>
       let fun solve g c = clasimpLib.CS_FORCE_USING_TAC
             (clasetLib.the_claset_of c) (clasimpLib.clasimp_ss_of c)
             facts g c
       in closes solve (given, ``(a:num list) = c``) end)
  val _ = check
    ("FASTFORCE transports membership along the prefix equation",
     fn () => closes (clasimpLib.FASTFORCE_TAC facts)
       (``MEM (y:num) a`` :: given, ``MEM (y:num) c``))
  val _ = check
    ("AUTO uses a local equation before trying cancellation",
     fn () => closes (clasimpLib.AUTO_TAC facts)
       ([``(a:num list) = c``], ``P (a:num list) ==> P c``))
  val _ = check
    ("CLARSIMP splits an equality test before trying cancellation",
     fn () => closes (clasimpLib.CLARSIMP_TAC facts)
       ([], ``(if (a:num list) = c then c else a) = a``))
end

(* INJ_MAP_EQ's condition [?f. INJ f .. /\ MAP f l1 = MAP f l2] holds an
   equation between lists, on which the rule fires again with a larger
   condition, without end. *)
val _ =
  check
    ("a rule firing inside its own growing condition stops",
     fn () =>
       not (null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [listTheory.INJ_MAP_EQ])
         ([``P:bool``], ``(xs:'a list) = ys``)))
       handle searchBudget.LimitReached _ => false)

(* Beside a list equation in the context, INJ_MAP_EQ fires at that
   equation too, and its condition holds [MAP f l1 = MAP f l2] at its
   own witness [f], where it fires again about [MAP f' (MAP f l1)], and
   so on, with nothing to stop it: the context fixes [l1], so no
   condition is an instance of the one before. *)
val _ =
  check
    ("a condition about a pending condition's witness is not simplified",
     fn () =>
       null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [listTheory.INJ_MAP_EQ])
         ([``INJ (g:'a -> 'b) (set xs UNION set ys) UNIV``,
           ``MAP (g:'a -> 'b) xs = MAP g ys``], ``(xs:'a list) = ys``)))

(* The context names INJ_MAP_EQ's witness [g] through the injectivity,
   and the list equation the condition then states at [g] holds by the
   context's rewrites, not as an assumption. *)
val _ =
  check
    ("a conjunct the context does not state is proved at the witness",
     fn () =>
       null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [listTheory.INJ_MAP_EQ])
         ([``INJ (g:'a -> 'b) (set xs UNION set ys) UNIV``,
           ``MAP (g:'a -> 'b) xs = zs``, ``MAP (g:'a -> 'b) ys = zs``],
          ``(xs:'a list) = ys``)))

(* The same, with the goal's function named [f] as INJ_MAP_EQ names its
   witness: the context names the witness by a goal variable spelled
   like the rule's bound one. *)
val _ =
  check
    ("a witness spelled like the rule's bound variable is still named",
     fn () =>
       null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [listTheory.INJ_MAP_EQ])
         ([``INJ (f:'a -> 'b) (set xs UNION set ys) UNIV``,
           ``MAP (f:'a -> 'b) xs = zs``, ``MAP (f:'a -> 'b) ys = zs``],
          ``(xs:'a list) = ys``)))

(* [pending_c] needs [?x. pending_p x], and [pending_p x] needs
   [?y. MEM y [x]]: a condition about the pending condition's witness,
   which MEM and one-point prove, as Isabelle's solver closes [?y = ?x]
   by unification. *)
local
  val pending_p_def =
    new_definition ("pending_p_def", ``pending_p (x:num) <=> ?y. MEM y [x]``)
  val pending_c_def =
    new_definition ("pending_c_def", ``pending_c <=> ?x:num. pending_p x``)
  val rules =
    map (fn statement =>
           Tactical.prove (statement,
             metisLib.METIS_TAC [pending_p_def, pending_c_def]))
      [``!x:num y. MEM y [x] ==> pending_p x``,
       ``!x:num. pending_p x ==> pending_c``]
in
val _ =
  check
    ("a condition about a pending condition's witness is simplified",
     fn () =>
       null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) rules)
         ([], ``pending_c``)))
end

(* Whether a condition is about a pending condition's witness does not
   depend on names: the goal variable [x] in [clash_p]'s rule, held by
   its hypothesis [r x], is spelled like [clash_c]'s bound [x] but is
   not that witness, and renaming it changes nothing. *)
local
  val clash_p_def = new_definition ("clash_p_def", ``clash_p (u:num) = T``)
  val clash_c_def =
    new_definition ("clash_c_def",
      ``clash_c (q:num -> bool) <=> ?x. clash_p x /\ q x``)
  val conclusion =
    Tactical.prove
      (``!q (x:num). clash_p x /\ q x ==> clash_c q``,
       metisLib.METIS_TAC [clash_c_def])
  val premise =
    Drule.UNDISCH
      (Tactical.prove
         (``(r:num -> bool) x ==> !u:num w:num. MEM w [x] ==> clash_p u``,
          Rewrite.REWRITE_TAC [clash_p_def]))
in
val _ =
  check
    ("a goal variable spelled like a pending witness is not one",
     fn () =>
       List.all
         (fn goal_variable =>
            null (residual
              (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
                 [conclusion, Thm.INST [``x:num`` |-> goal_variable] premise])
              ([``(q:num -> bool) 3``,
                mk_comb (``r:num -> bool``, goal_variable)],
               ``clash_c q``)))
         [``x:num``, ``z:num``])
end

(* A premise about a variable an earlier rule's premise bound is
   simplified when it is not that premise again at other terms: simp
   proves [C] from [P1 x ==> C], [Q1 x y ==> P1 x] and
   [MEM z [y] ==> Q1 x y], as Isabelle's does, whatever the first
   rule's goal variable is called. *)
local
  val q = new_definition ("oc_q_def",
    ``oc_q (x:num) (y:num) <=> ?z:num. MEM z [y]``)
  val p = new_definition ("oc_p_def",
    ``oc_p (x:num) (u:num) <=> ?w:num. oc_q x w``)
  val c = new_definition ("oc_c_def", ``oc_c <=> ?x u. oc_p x u``)
  fun proof statement = Tactical.prove (statement,
    Tactical.EVERY
      [Rewrite.REWRITE_TAC [c, p, q], Tactical.REPEAT Tactic.STRIP_TAC,
       metisLib.METIS_TAC [listTheory.MEM]])
  val first = proof ``!u x. oc_p x u ==> oc_c``
  val second = proof ``!x y w. oc_q x w ==> oc_p x y``
  val third = proof ``!x w z. MEM z [w] ==> oc_q x w``
  fun closes_with goal_variable =
    null (residual
      (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
         [Thm.SPEC goal_variable first, second, third])
      ([], ``oc_c``))
in
val _ =
  check
    ("a rule's premise about an opened variable is simplified",
     fn () => List.all closes_with [``u:num``, ``w:num``])
end

(* The same chain a level deeper, its rules assumed, over predicate
   variables: [Q2 y y'] is not [Q1 x y] at larger terms, so it is
   simplified, and simp proves [C] from the rules, as Isabelle's does. *)
local
  val rules =
    [``!x:num. chain_p x ==> (chain_c:bool)``,
     ``!x:num y:num. chain_q x y ==> chain_p x``,
     ``!x:num y:num y':num. chain_r y y' ==> chain_q x y``,
     ``!v:num w:num z:num. MEM z [w] ==> chain_r v w``]
in
val _ =
  check
    ("a premise over predicate variables is simplified",
     fn () =>
       case clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
              (map ASSUME rules) ([], ``chain_c:bool``)
              (Context.snapshot()) of
           ([], validation) =>
             let val theorem = validation []
             in
               aconv (concl theorem) ``chain_c:bool`` andalso
               List.all (fn h => List.exists (aconv h) rules) (hyp theorem)
             end
         | _ => false
       handle HOL_ERR _ => false)
end

(* A premise that restates the pending one at a larger term is
   simplified once: [Q1 (g y) y'] is [Q1 x y] at [x := g y], and the
   last rule proves it, as Isabelle's simp proves [C] here.  The
   restatement of that one is what is cut. *)
local
  val rules =
    [``!x:num. restate_p x ==> (restate_c:bool)``,
     ``!x:num y:num. restate_q x y ==> restate_p x``,
     ``!x:num y:num y':num.
         restate_q (restate_g y) y' ==> restate_q x y``,
     ``!v:num w:num z:num.
         MEM z [w] ==> restate_q (restate_g v : num) w``]
in
val _ =
  check
    ("a premise restating a pending one is simplified once",
     fn () =>
       case clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
              (map ASSUME rules) ([], ``restate_c:bool``)
              (Context.snapshot()) of
           ([], validation) =>
             let val theorem = validation []
             in
               aconv (concl theorem) ``restate_c:bool`` andalso
               List.all (fn h => List.exists (aconv h) rules) (hyp theorem)
             end
         | _ => false
       handle HOL_ERR _ => false)
end

(* A rule supplied with [simp] that no rewrite of can fire is a
   destruction rule, and how it is stated must not decide how dear it is
   to use: Isabelle's [inj_onD] states the equation [f x = f y] before
   the memberships that name [x] and [y], and the search is to cost the
   same as with the equation stated last. *)
local
  val injective =
    pred_setTheory.INJ_DEF |> Drule.SPEC_ALL |> Thm.EQ_IMP_RULE |> fst
      |> Drule.UNDISCH |> Thm.CONJUNCT2 |> Drule.SPEC_ALL
  val (left_in, right_in) =
    boolSyntax.dest_conj (fst (boolSyntax.dest_imp (concl injective)))
  val equation =
    fst (boolSyntax.dest_imp (snd (boolSyntax.dest_imp (concl injective))))
  val conclusion =
    MP (MP injective (Thm.CONJ (ASSUME left_in) (ASSUME right_in)))
      (ASSUME equation)
  fun stated premises =
    Drule.GEN_ALL
      (List.foldr (fn (premise, th) => DISCH premise th) conclusion
         (hd (hyp injective) :: premises))
  fun closes rule =
    let
      val budget =
        searchBudget.create
          {candidates = SOME 6000, applications = SOME 6000,
           normalization = SOME 6000}
    in
      null (residual
        (clasimpLib.FORCE_TAC_BUDGETED budget [clasetLib.Simp rule])
        ([``INJ (m:'a -> 'b option) s UNIV``, ``~((a:'a) = b)``,
          ``(a:'a) IN s``, ``(b:'a) IN s``,
          ``(m:'a -> 'b option) a = SOME c``,
          ``(m:'a -> 'b option) b = SOME c``],
         ``F``))
      handle searchBudget.LimitReached _ => false
    end
in
val _ =
  check
    ("a destruction rule costs the same in either premise order",
     fn () =>
       closes (stated [equation, left_in, right_in]) andalso
       closes (stated [left_in, right_in, equation]))
end

(* Otherwise a rule's premises are attempted as stated: a selective
   premise stated first names what the others need.  With six facts
   for each of [prP], [prR] and [prS] and one [prQ] fact, FORCE under
   its default budget proves [prC] by naming [x], [y] and [z] from the
   [prQ] fact, as Isabelle's force does. *)
local
  val _ = new_constant ("prP", ``:num -> bool``)
  val _ = new_constant ("prR", ``:num -> bool``)
  val _ = new_constant ("prS", ``:num -> bool``)
  val _ = new_constant ("prQ", ``:num -> num -> num -> num -> bool``)
  val c = new_definition ("prC_def",
    ``prC <=> ?x y z w. prQ x y z w /\ prP x /\ prR y /\ prS z``)
  val rule = Tactical.prove
    (``!x y z w. prQ x y z w ==> prP x ==> prR y ==> prS z ==> prC``,
     Tactical.EVERY
       ([Rewrite.REWRITE_TAC [c], Tactical.REPEAT Tactic.STRIP_TAC] @
        map Tactic.EXISTS_TAC [``x:num``, ``y:num``, ``z:num``, ``w:num``] @
        [Rewrite.ASM_REWRITE_TAC []]))
  val n = 6
  fun fact name offset i =
    mk_comb (mk_const (name, ``:num -> bool``),
             numSyntax.term_of_int (i + offset))
  val facts =
    List.concat (List.tabulate (n, fn i =>
      [fact "prP" 0 i, fact "prR" 100 i, fact "prS" 200 i])) @
    [list_mk_comb (``prQ``,
       [numSyntax.term_of_int (n - 1), numSyntax.term_of_int (n + 99),
        numSyntax.term_of_int (n + 199), ``w0:num``])]
in
val _ =
  check
    ("a rule's premises are attempted as stated",
     fn () =>
       null (residual (clasimpLib.FORCE_TAC [clasetLib.Intro rule])
               (facts, ``prC``))
       handle searchBudget.LimitReached _ => false)
end

(* An equation premise stated first, as [inj_onD] states its own, is
   attempted there against the assumptions, and only after the other
   premises closed by reflexivity: one assumption names [y], [z] and [w]
   here, and naming them from the three facts each for [peP], [peR] and
   [peS] first spends FORCE's budget.  Isabelle's force proves both
   forms.  The tableau takes the premises in the stated order too, so
   blast proves [peC a] in five rule applications, from three facts
   each or twenty, and auto, which tries the tableau first, proves it
   from twenty each in a fraction of a second; with the equation last
   blast took 41 applications from three and 8,422 from twenty, and
   auto 3 s of CPU time. *)
local
  val _ = new_constant ("peP", ``:num -> bool``)
  val _ = new_constant ("peR", ``:num -> bool``)
  val _ = new_constant ("peS", ``:num -> bool``)
  val _ = new_constant ("peM", ``:num -> bool``)
  val _ = new_constant ("peK", ``:num -> num -> num -> num``)
  val named =
    ``?y z w. peK x x x = peK y z w /\ peP y /\ peR z /\ peS w``
  val c = new_definition ("peC_def", ``peC x <=> ^named``)
  val d = new_definition ("peD_def", ``peD x <=> peM x /\ ^named``)
  fun proved goal definition =
    Tactical.prove (goal,
      Tactical.EVERY
        ([Rewrite.REWRITE_TAC [definition], Tactical.REPEAT Tactic.STRIP_TAC,
          Rewrite.ASM_REWRITE_TAC []] @
         map Tactic.EXISTS_TAC [``y:num``, ``z:num``, ``w:num``] @
         [Rewrite.ASM_REWRITE_TAC []]))
  val intro = proved
    ``!x y z w. peK x x x = peK y z w ==> peP y ==> peR z ==> peS w ==>
                peC x`` c
  val dest = proved
    ``!x y z w. peM x ==> peK x x x = peK y z w ==> peP y ==> peR z ==>
                peS w ==> peD x`` d
  fun fact name offset i =
    mk_comb (mk_const (name, ``:num -> bool``),
             numSyntax.term_of_int (i + offset))
  fun facts n =
    List.concat (List.tabulate (n, fn i =>
      [fact "peP" 0 i, fact "peR" 100 i, fact "peS" 200 i])) @
    [boolSyntax.mk_eq (``peK a a a``,
            list_mk_comb (``peK``,
              map numSyntax.term_of_int [n - 1, n + 99, n + 199]))]
  fun proves rule goal =
    null (residual (clasimpLib.FORCE_TAC [rule]) goal)
    handle HOL_ERR _ => false
  val cs =
    clasetLib.add_rule {kind = clasetRules.Intro, safe = false, prio = NONE}
      ("peC_intro", intro) clasetLib.empty_cs
  fun blasts n =
    let
      val budget =
        searchBudget.create
          {candidates = NONE, applications = SOME 20, normalization = NONE}
    in
      case tableauLib.CS_BLAST_DEPTH_RESUMABLE budget cs 1
             (facts n, ``peC a``) (Context.snapshot ()) of
          blastSearch.BudgetFinished {result = SOME ([], _), ...} => true
        | _ => false
    end
  fun auto_proves_quickly n =
    let
      val timer = Timer.startCPUTimer ()
      val proved =
        null (residual (clasimpLib.AUTO_TAC [clasetLib.Intro intro])
                (facts n, ``peC a``))
        handle HOL_ERR _ => false
    in
      proved andalso
      Time.< (#usr (Timer.checkCPUTimer timer), Time.fromReal 1.0)
    end
in
val _ =
  check
    ("an equation premise is first attempted against the assumptions",
     fn () =>
       proves (clasetLib.Intro intro) (facts 3, ``peC a``) andalso
       proves (clasetLib.Dest dest) (``peM a`` :: facts 3, ``peD a``))
val _ =
  check
    ("blast attempts an equation premise where it is stated",
     fn () => blasts 3 andalso blasts 20)
val _ =
  check
    ("auto attempts an equation premise where it is stated",
     fn () => auto_proves_quickly 3 andalso auto_proves_quickly 20)
end

local
  val step = new_definition ("advance_def", ``advance (i:num) (s:num) = s``)
  val first =
    new_definition ("start_at_def", ``start_at (n:num) (s:num) = s``)
  val last = new_definition ("end_at_def", ``end_at (n:num) (s:num) = s``)
  val conditional = Tactical.prove
    (``!n. (!a b. a < n ==> b < n ==>
             advance a o advance b = advance b o advance a) ==>
           start_at n = end_at n``,
     Rewrite.REWRITE_TAC [first,last,boolTheory.FUN_EQ_THM])
  val commute = Tactical.prove
    (``!a b x. advance a (advance b x) = advance b (advance a x)``,
     Rewrite.REWRITE_TAC [step])
in
val _ = check
  ("AUTO proves a premise about compositions pointwise",
   fn () => valid_closes (clasimpLib.AUTO_TAC [conditional,commute])
              ([], ``start_at = end_at``))
end

(* The condition [?z. regrow_r c z /\ regrow_r d z] of [c = d] becomes
   [?z. z = regrow_f c /\ z = regrow_f d], whose [z = regrow_f c] is an
   instance of [x = y] again, with the condition
   [?z'. regrow_r z z' /\ regrow_r (regrow_f c) z'], and so on: each
   regrowth binds a fresh variable where the one before held a term, so
   none need be larger than the one before it. *)
local
  val regrow_f_def =
    new_definition ("regrow_f_def", ``regrow_f (n:num) = n``)
  val graph =
    new_definition ("regrow_r_def",
      ``regrow_r (x:num) (z:num) <=> (z = regrow_f x)``)
  val injective =
    Tactical.prove
      (``!x y. (?z. regrow_r x z /\ regrow_r y z) ==> (x:num = y)``,
       metisLib.METIS_TAC [graph, regrow_f_def])
in
val _ =
  check
    ("a condition regrowing through fresh variables stops",
     fn () =>
       not (null (residual
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [injective, graph])
         ([], ``(c:num) = d``)))
       handle searchBudget.LimitReached _ => false)
end

(* A condition that is a larger instance of a pending one is not
   simplified further, but the context still discharges it: here
   [?j. regrow_p j (SUC a)] under the pending [?k. regrow_p k a] is the
   assumption itself.  A condition about [regrow_g b] where one about [b]
   is pending is another condition, [b] being the goal's. *)
local
  val regrow_p_def =
    new_definition ("regrow_p_def", ``regrow_p (k:num) (n:num) = T``)
  val regrow_q_def = new_definition ("regrow_q_def", ``regrow_q (n:num) = T``)
  val regrow_g_def = new_definition ("regrow_g_def", ``regrow_g (n:num) = n``)
  fun rule statement =
    Tactical.prove (statement,
      Rewrite.REWRITE_TAC [regrow_p_def, regrow_q_def])
  val r1 = rule ``!k n. regrow_p k n ==> regrow_q n``
  val r2 = rule ``!j k n. regrow_p j (SUC n) ==> regrow_p k n``
  val s2 = rule ``!j k n. regrow_p j (regrow_g n) ==> regrow_p k n``
  val s0 = rule ``!j n. regrow_p j (regrow_g n)``
  val p0 = rule ``!j n. regrow_p j (SUC n)``
in
val _ =
  check
    ("a regrown condition is still discharged from the context",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [r1, r2])
         ([``regrow_p 0 (SUC a)``], ``regrow_q a``))

val _ =
  check
    ("a condition about another term of the goal is not a regrowth",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [r1, s2])
         ([``regrow_p 0 (regrow_g b)``], ``regrow_q b``))

(* One larger instance is simplified: a rule discharges it. *)
val _ =
  check
    ("a regrown condition a rule discharges is proved",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [s0, r1, s2])
         ([], ``regrow_q b``) andalso
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [p0, r1, r2])
         ([], ``regrow_q a``))
end

(* [pinned_rule]'s condition is [?s. pin_same s /\ x IN s /\ y IN s]: s
   shares a conjunct with a side of [x = y], so matching that conjunct
   against the context names it, and the rule stays a rewrite.  The same
   holds of a variable bound inside a conjunct. *)
local
  val pin_same_def =
    new_definition ("pin_same_def",
      ``pin_same (s:'a set) <=> !x y. x IN s /\ y IN s ==> x = y``)
  val pinned_rule =
    Tactical.prove
      (``!s (x:'a) y. pin_same s /\ x IN s /\ y IN s ==> x = y``,
       metisLib.METIS_TAC [pin_same_def])
  val pin_tag_def =
    new_definition ("pin_tag_def", ``pin_tag (s:'a set) (t:'a set) = T``)
  (* [?t. pin_tag s t] binds [t] inside a conjunct, where no side of
     [x = y] occurs, as [inj_onD]'s [t] is bound at the front. *)
  val nested_rule =
    Tactical.prove
      (``!s (x:'a) y.
           pin_same s /\ x IN s /\ y IN s /\ (?t. pin_tag s t) ==> x = y``,
       metisLib.METIS_TAC [pin_same_def])
in
val _ =
  check
    ("a rule whose condition variables the match pins can fire",
     fn () => clasimpLib.simp_argument_can_fire pinned_rule)

val _ =
  check
    ("a variable bound inside a condition conjunct must be pinned too",
     fn () => not (clasimpLib.simp_argument_can_fire nested_rule))
end

(* Isabelle's [let_simp] unfolds a paired let, whose body is no
   abstraction, and keeps a let binding a compound value its body uses
   twice. *)
val _ =
  check
    ("a paired let over an explicit pair is unfolded",
     fn () =>
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         ([], ``(let (q, b) = (x : num, y : bool) in f q b : num) =
                f x y``))

val _ =
  check
    ("a let binding a compound value used twice stays",
     fn () =>
       tactic_fails (clasimpLib.CLARSIMP_TAC [])
         ([], ``let v = (x : num) + y in (f v v : bool)``))

(* Isabelle reads [n + 1], [1 + n], [n + 2] and [2 + n] at nat as
   successors (One_nat_def, add_Suc_right, add_Suc, add_2_eq_Suc'), so a
   fact with one spelling meets a goal with the other. *)
val _ =
  check
    ("a successor written as a sum meets SUC",
     fn () =>
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         ([], ``EL ((1 + i) MOD LENGTH (xs : 'a list)) xs =
                EL (SUC i MOD LENGTH xs) xs``) andalso
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         ([``!n : num. P (n + 2) : bool``], ``P (SUC (SUC m)) : bool``) andalso
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         ([``(n : num) + 2 = n``], ``Q : bool``) andalso
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         ([], ``(m : num) <> 1 + m /\ m < m + 2``))

(* A successor inside a longer sum should not hide a summand from AC
   normalization.  Large numeral offsets must stay compact. *)
val _ =
  List.app
    (fn (name, tactic) =>
       List.app
         (fn (what, goal) =>
            check (name ^ " normalizes " ^ what,
                   fn () => valid_closes (tactic []) goal))
         [("a successor on either summand",
           ([``P (b + (t + 1) : num) : bool``],
            ``P (b + 1 + t : num) : bool``)),
          ("a successor and a numeral offset",
           ([``P (t + 5 : num) : bool``], ``P (2 + (3 + t) : num) : bool``)),
          ("an offset at the end of a longer sum",
           ([``P (b + (t + 5) : num) : bool``],
            ``P (b + 2 + (t + 3) : num) : bool``)),
          ("two small numeral offsets",
           ([``P (t + 3 : num) : bool``], ``P (1 + (t + 2) : num) : bool``)),
          ("a large numeral offset",
           ([``P (t + 1000 : num) : bool``], ``P (1000 + t : num) : bool``))])
    [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC),
     ("FASTFORCE", clasimpLib.FASTFORCE_TAC),
     ("CLARSIMP", clasimpLib.CLARSIMP_TAC)]

(* Combining three successors too early hides the constructor from
   recursion, injectivity, and facts about all successors. Conversely a
   cited sum law must not take us round a rewrite loop. *)
val _ =
  List.app
    (fn (name, tactic) =>
       check
         (name ^ " keeps a successor visible in a long chain",
          fn () =>
            valid_closes (tactic [])
              ([``!n. P (SUC n) : bool``], ``P (SUC (SUC (SUC t))) : bool``)
            andalso valid_closes (tactic [arithmeticTheory.FUNPOW])
              ([], ``FUNPOW (f:'a -> 'a) (SUC (SUC (SUC t))) x =
                     FUNPOW f t (f (f (f x)))``)
            andalso valid_closes (tactic [])
              ([``SUC (SUC (SUC t)) = SUC n``, ``P (SUC (SUC t)) : bool``],
               ``P (n:num) : bool``)
            andalso List.all
              (fn law =>
                 valid_closes (tactic [law])
                   ([``P (SUC (SUC (SUC t))) : bool``], ``P (t + 3n) : bool``))
              [arithmeticTheory.ADD1, arithmeticTheory.ADD_SUC,
               arithmeticTheory.ADD_ASSOC]))
    [("AUTO", clasimpLib.AUTO_TAC), ("CLARSIMP", clasimpLib.CLARSIMP_TAC),
     ("asm_full_simp", clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()))]

val _ =
  check
    ("gathering offsets uses only the selected assumptions",
     fn () =>
       let
         val _ = new_constant ("offset_opaque", ``:num -> bool``)
         val v = ``offset_opaque (SUC (SUC (SUC n)))``
         val w = ``offset_opaque (n + 3)``
         val goal = ([v, ``beside : bool``], w)
         fun simp control =
           clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [control]
       in
         leaves [goal] (simp markerLib.NoAsms) goal andalso
         leaves [goal] (simp (markerLib.IgnAsm [QUOTE "offset_opaque _"]))
           goal andalso
         closes (simp (markerLib.IgnAsm [QUOTE "beside"])) goal andalso
         closes (simp markerLib.NoAsms) ([], boolSyntax.mk_eq (v, w))
       end)

(* A match may need the inner summand rather than the offset pulled
   out to the top. The arguments of a single atom can constrain it. *)
val _ =
  List.app
    (fn (name, tactic) =>
       check
         (name ^ " keeps a summand for a nested or repeated unknown",
          fn () =>
            valid_closes (tactic [])
              ([``P (a + (2 + b) : num) : bool``],
               ``?n. P (a + (b + n) : num) : bool``) andalso
            valid_closes (tactic [])
              ([``R (a + (b + 1) : num) (a:num) : bool``],
               ``?m n. R (m + n : num) m : bool``)))
    [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC),
     ("FASTFORCE", clasimpLib.FASTFORCE_TAC),
     ("SLOWSIMP", clasimpLib.SLOWSIMP_TAC),
     ("BESTSIMP", clasimpLib.BESTSIMP_TAC)]

val _ =
  List.app
    (fn (name, tactic) =>
       check
         (name ^ " keeps sums for cited equations and below a function",
          fn () =>
            valid_closes (tactic [Drule.GEN_ALL arithmeticTheory.FUNPOW_ADD])
              ([], ``FUNPOW (f:'a -> 'a) (a + (b + 1)) x =
                     FUNPOW f a (FUNPOW f (b + 1) x)``) andalso
            valid_closes (tactic [arithmeticTheory.ADD1,
                                  arithmeticTheory.EXP_ADD])
              ([], ``(x:num) ** SUC a = x ** a * x``) andalso
            valid_closes (tactic [arithmeticTheory.SUC_ADD_SYM])
              ([``P (SUC (a + b)) : bool``], ``P (SUC b + a) : bool``) andalso
            valid_closes (tactic [])
              ([``h (a + 5n) = (c:num)``, ``G (c:num) : bool``],
               ``G (h (2 + (3 + a) : num) : num) : bool``)))
    [("AUTO", clasimpLib.AUTO_TAC), ("CLARSIMP", clasimpLib.CLARSIMP_TAC),
     ("asm_full_simp", clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()))]

(* In the sum spelling the conclusion can become identical to an
   ignored assumption, even though its successor spelling is not. *)
val _ =
  check
    ("a sum retry does not close by an ignored assumption",
     fn () =>
       let
         val ss = clasimpLib.clasimp_ss ()
         val goal = ([``offset_opaque (n + 5)``, ``beside : bool``],
                     ``offset_opaque (2 + (3 + n))``)
         fun check tactic =
           not (closes (tactic [markerLib.NoAsms]) goal) andalso
           not (closes (tactic [markerLib.IgnAsm [QUOTE "offset_opaque _"]])
                       goal) andalso
           closes (tactic [markerLib.IgnAsm [QUOTE "beside"]]) goal
       in
         List.all check
           [clasimpLib.asm_full_simp ss, clasimpLib.safe_asm_full_simp ss,
            clasimpLib.CS_CLARSIMP_USING_TAC (clasetLib.the_claset ()) ss,
            clasimpLib.AUTO_TAC]
       end)

(* A conditional equation produces an offset. Nobody needs a sum:
   [0 + 1] is evaluated either way. A second search here exhausted
   the caller's allowance after the first had returned the reduction. *)
val _ =
  check
    ("a conditional equation's result alone does not demand sums",
     fn () =>
       let
         val f = new_definition ("offset_f_def", ``offset_f (x:num) = 0n``)
         val g = new_definition ("offset_g_def", ``offset_g (x:num) = x``)
         val step = Tactical.prove
           (``!x. offset_opaque x ==>
                  offset_f x = offset_g (offset_f (x + 1))``,
            Rewrite.REWRITE_TAC [f, g])
         val budget = searchBudget.create
           {candidates = NONE, applications = NONE, normalization = SOME 3000}
         val facts = [``offset_opaque 0``]
       in
         leaves [(facts, ``p /\ (Q (offset_g (offset_f 1)) : bool)``)]
           (clasimpLib.CLARSIMP_TAC_BUDGETED budget [step])
           (facts, ``p /\ (Q (offset_f 0) : bool)``)
       end)

(* If the proof by sums runs between the readings of the fact, it
   spends the allowance for assuming the implication. *)
val _ =
  check
    ("a sum retry waits for the second reading of the fact",
     fn () =>
       let
         val def = new_definition ("offset_step_def",
                                   ``offset_step (x:num) = T``)
         val step = Tactical.prove
           (``!x. offset_step x ==> offset_step (SUC x)``,
            Rewrite.REWRITE_TAC [def])
         val facts = [``P (t + 1n) : bool``, ``P (b + (c + t) : num) : bool``,
                      ``offset_step (b + c)``, ``G (b + c : num) : bool``]
         val goal = ``?n. P (n + t : num) /\ offset_step n``
       in
         valid_closes (clasimpLib.FASTFORCE_TAC [step]) (facts, goal)
       end)

(* A family of length equations for successive maps. Simplifying all
   their instances as assumptions exhausts the search before it can
   use the membership test in the insertion equation. *)
val _ =
  check
    ("BESTSIMP uses a key already present before processing all the maps",
     fn () =>
       let
         val insert = new_definition
           ("insert_new_def",
            ``insert_new key x xs =
                if key x IN IMAGE key (set xs) then xs else x::xs``)
         val f = ``f : num -> num``
         fun stage i =
           let val xs = funpow i (fn t => ``MAP ^f ^t``) ``xs : num list``
           in Drule.GEN_ALL (Drule.ISPECL [xs, f] listTheory.LENGTH_MAP) end
         val rules = insert :: List.tabulate (50, stage)
       in
         valid_closes (clasimpLib.BESTSIMP_TAC rules)
           ([], ``!key x xs. key x IN IMAGE key (set xs) ==>
                    LENGTH (MAP (key:num -> num) (insert_new key x xs)) =
                    LENGTH xs``)
       end)

(* An arithmetic side condition reaches the arithmetic solver as it
   stands where simplification would leave it outside arithmetic:
   SUB_RIGHT_LESS turns EL_MAP's [LENGTH l - (i + 1) < LENGTH l] into
   [0 < LENGTH l], which the supplied LENGTH_NON_NIL turns into
   [l <> []], and only the original follows from the assumptions. *)
val _ =
  check
    ("an arithmetic condition reaches the solver as stated",
     fn () =>
       valid_closes
         (clasimpLib.CLARSIMP_TAC
            [listTheory.EL_MAP, listTheory.LENGTH_NON_NIL])
         ([``j < LENGTH (l : 'a list)``, ``i <= (j : num)``],
          ``EL (LENGTH l - (i + 1)) (MAP (f : 'a -> 'b) l) =
            f (EL (LENGTH l - (i + 1)) l)``))

(* Isabelle turns an assumption rule round when its left-hand side
   occurs in its condition: [m1 k] here rewrites to nothing, and [m2 k]
   and [m3 k] rewrite towards [m1 k], whose value an assumption gives. *)
val _ =
  check
    ("an assumption rule whose condition holds its left side is reversed",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
         ([``(m1 : num -> num option) a = SOME x``,
           ``!k. (?y. (m2 : num -> num option) k = SOME y) ==>
                 m2 k = (m3 : num -> num option) k``,
           ``!k. (?y. (m1 : num -> num option) k = SOME y) ==>
                 m1 k = m2 k``],
          ``(m2 : num -> num option) a = m3 a``))

(* A fact of the call that such an orientation would turn round, for a
   variable or a constant on its left, is an assumption too.  It rewrites
   as it is cited, and the assumption does not undo that, but it still
   rewrites, turned round, what the citation does not match. *)
val _ =
  let
    val next = Definition.new_definition
      ("cited_next_def", ``cited_next n = n + 1``)
    val after = Definition.new_definition
      ("cited_after_def", ``cited_after n m <=> (m = n + 1)``)
    val two = Definition.new_definition
      ("cited_two_def", ``cited_two = cited_next 1``)
    val next_all = Tactical.prove
      (``!P n. P (cited_next n) <=> !m. cited_after n m ==> P m``,
       Tactical.THEN (Rewrite.REWRITE_TAC [next, after],
         simpLib.SIMP_TAC bossLib.std_ss []))
    val tactics =
      [("CLARSIMP_TAC", clasimpLib.CLARSIMP_TAC),
       ("AUTO_TAC", clasimpLib.AUTO_TAC),
       ("FORCE_TAC", clasimpLib.FORCE_TAC),
       ("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
       ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC),
       ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC)]
    fun closed (name, tactic) = app
      (fn (what, theorem, goal) =>
         check
           (name ^ " rewrites " ^ what,
            fn () => valid_closes (tactic [theorem]) goal))
      [("the conclusion with a cited equation of a predicate",
        next_all,
        ([``!m. cited_after a m ==> Q m``], ``Q (cited_next a) : bool``)),
       ("an assumption with a cited equation of a predicate",
        next_all,
        ([``Q (cited_next a) : bool``, ``cited_after a b``],
         ``Q (b : num) : bool``)),
       ("an assumption that only the turned equation matches", next_all,
        ([``!m. cited_after a m ==> (m = c)``], ``cited_next a = c``)),
       ("the conclusion with a cited definition", two,
        ([``Q (cited_next 1) : bool``], ``Q cited_two : bool``)),
       ("an assumption with a cited definition", two,
        ([``Q cited_two : bool``], ``Q (cited_next 1) : bool``))]
  in app closed tactics end

val _ =
  check
    ("a single supplied commutation can leave the opposite spelling",
     fn () =>
       let
         val once = BoundedRewrites.Once arithmeticTheory.ADD_COMM
         val goal = ([], ``(P:num -> bool) (a + b)``) : Abbrev.goal
         val other = ``(P:num -> bool) (b + a)``
       in
         List.all (fn tac => leaves_term other (tac [once]) goal)
           [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
            clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC]
       end)

(* A permutative assumption, a commutativity, is not turned round:
   Isabelle keeps it as an ordered rewrite. *)
val _ =
  check
    ("a commutative assumption still rewrites in order",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
         ([``!x y z. (g : num -> num -> num) (g x y) z = g x (g y z)``,
           ``!x y. (g : num -> num -> num) x y = g y x``],
          ``(g : num -> num -> num) a (g b c) = g b (g a c)``))

(* Isabelle makes an assumption [!x. x ~: A] the equation [A = {}]
   ([all_not_in_conv], Set.thy:1640) and rewrites [A] with it, so a goal
   about [A] meets what is known of [{}]; the set may be any term. *)
val _ =
  check
    ("an assumption that a set has no members rewrites the set to {}",
     fn () =>
       List.all
         (valid_closes
            (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) []))
         [([``!x. x NOTIN (emptied_d : 'a set)``,
            ``(emptied_p : 'a set -> bool) {}``],
           ``(emptied_p : 'a set -> bool) emptied_d``),
          ([``!y x. x NOTIN (emptied_f : 'b -> 'a set) y``,
            ``(emptied_p : 'a set -> bool) {}``],
           ``(emptied_p : 'a set -> bool) (emptied_f (b : 'b))``)])

val _ =
  check
    ("AUTO substitutes an emptiness assumed in membership form",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC [])
         ([], ``(!x. x NOTIN (emptied_d : 'a set)) ==>
                (emptied_p : 'a set -> bool) {} ==>
                emptied_p emptied_d``))

val _ =
  check
    ("AUTO uses a witness named after its numeric bound",
     fn () =>
       let
         val target = ``?x:num. x + 1 <= 2 * n /\ x IN {m + 1 | m < n}``
         val given = ``?x:num. x IN {m + 1 | m < n} /\ x + 1 <= 2 * n``
         val bounds = {blast=4, depth=2}
         val ctxt = Context.snapshot ()
         val cs = clasetLib.the_claset_of ctxt
         val ss = clasimpLib.clasimp_ss_of ctxt
         val goals =
           [([``m < n:num``], target), ([given], target),
            ([], ``P (17:num) ==> ?x:num.
               x * (a + (b + x*x)) <= a*x + (b*x + x*(x*x)) /\ P x``),
            ([``P (a:num):bool``, ``Q (b:num):bool``,
              ``a < n:num``, ``b < n:num``],
             ``T /\ ?x y:num. x + y + 2 <= 2 * n /\ P x /\ Q y``)]
       in
         List.all (fn tac => List.all (valid_closes tac) goals)
           [clasimpLib.AUTO_TAC [], clasimpLib.AUTO_DEPTH_TAC bounds [],
            clasimpLib.CS_AUTO_USING_TAC bounds cs ss [],
            clasimpLib.CS_AUTO_TAC bounds cs ss]
       end)

(* Simplifying the assumptions can take apart the only witness. The same
   witness still works for differently grouped and ordered conclusions. *)
val _ =
  check
    ("AUTO keeps a common witness of reordered conjunctions",
     fn () =>
       let
         val xs = listSyntax.mk_list
           (List.tabulate (1300, fn _ => ``a:num``), numSyntax.num)
         val a = ``?y:num. y IN {m+1 | m<n} /\ R y ^xs /\ y+1<=2*n``
         val b = ``?x:num. x+1<=2*n /\ R x ^xs /\ x IN {m+1 | m<n}``
         val c = ``?v:num. (v+1<=2*n /\ v IN {k+1 | k<n}) /\ R v ^xs``
         val d = ``?q:num. R q ^xs /\ q+1<=2*n /\ q IN {p+1 | p<n}``
       in
         valid_closes (clasimpLib.AUTO_TAC [])
           ([a],boolSyntax.mk_conj (d,boolSyntax.mk_conj (c,b)))
       end)

(* Beta reduction in the standard kernel can leave a binder over a free
   variable of the same name, and the witness matcher must tell the two
   apart. *)
val _ =
  check
    ("AUTO's reordered witness keeps free namesakes of binders apart",
     fn () =>
       let
         val l = beta_conv ``(\a x. (r : num -> num -> bool) a x) x``
         val m = beta_conv ``(\a y. (r : num -> num -> bool) a y) y``
         val goal =
           ([``?x:num. P x /\ Q x``],
            ``(?y:num. Q y /\ P y) /\ (^l = ^m)``)
       in not (null (residual (clasimpLib.AUTO_TAC []) goal)) end)

val _ =
  check
    ("AUTO's reordered witness ignores the names of binders",
     fn () =>
       let
         val xs = listSyntax.mk_list
           (List.tabulate (1300, fn _ => ``a:num``), numSyntax.num)
         val l = beta_conv ``(\a x. (r : num -> num -> bool) a x) z``
         val m = beta_conv ``(\a z. (r : num -> num -> bool) a z) z``
         val a = ``?y:num. y IN {m+1 | m<n} /\ R y ^xs /\ held ^l /\ y+1<=2*n``
         val b = ``?x:num. x+1<=2*n /\ R x ^xs /\ held ^m /\ x IN {m+1 | m<n}``
         val c = ``?q:num. held ^m /\ R q ^xs /\ q+1<=2*n /\ q IN {p+1 | p<n}``
       in
         valid_closes (clasimpLib.AUTO_TAC [])
           ([a],boolSyntax.mk_conj (c,b))
       end)

(* An assumption [?x. P x] is taken apart, and Isabelle's is not: it
   closes a goal whose conclusion comes to the same. *)
val _ =
  List.app
    (fn (what, assumption, conclusion) =>
      check
        ("asm_full_simp closes what an assumption states: " ^ what,
         fn () =>
           valid_closes
             (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
             ([assumption], conclusion)))
    [("an element of an image, its equation last",
      ``?x : num. x IN IMAGE (parts_f : num -> num) s /\ x = a + 0``,
      ``?x : num. x = a + 0 /\ x IN IMAGE (parts_f : num -> num) s``),
     ("an element of an image, its equation first",
      ``?x : num. x = a /\ x IN IMAGE (parts_f : num -> num) s``,
      ``?x : num. x IN IMAGE (parts_f : num -> num) s /\ x = a``),
     ("a member of a union", ``(a : num) IN BIGUNION sets``,
      ``?x. x = a /\ x IN BIGUNION (sets : num set set)``),
     ("the conjuncts in another order",
      ``?x : num. parts_p x /\ parts_q x``,
      ``?x : num. parts_q x /\ parts_p x``)]

val _ =
  check
    ("asm_full_simp names witnesses only from selected assumptions",
     fn () =>
       let
         val goal = ([``(parts_p:num -> bool) a``,
                      ``(parts_q:num -> bool) a``],
                     ``?x:num. parts_p x /\ parts_q x``)
         fun simp control =
           clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [control]
       in
         List.all (fn control => leaves [goal] (simp control) goal)
           [markerLib.NoAsms, markerLib.IgnAsm [QUOTE "parts_p a"],
            BoundedRewrites.Once markerLib.NoAsms,
            markerLib.mk_Req0 (markerLib.IgnAsm [QUOTE "parts_p a"])]
         andalso valid_closes (simp (markerLib.IgnAsm [QUOTE "F"])) goal
       end)

(* A rule whose right-hand side names a variable only its condition
   binds rewrites, the condition naming the variable from the context:
   Isabelle's [x : A ==> F A = G x]. *)
local
  val witnessed_f_def =
    new_definition ("witnessed_f_def", ``witnessed_f (A : num set) = 0n``)
  val witnessed_g_def =
    new_definition ("witnessed_g_def", ``witnessed_g (x : num) = 0n``)
  val witnessed_rule =
    Tactical.prove
      (``!A x. x IN A ==> witnessed_f A = witnessed_g x``,
       Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
in
val _ =
  check
    ("a variable only the condition binds is named from the context",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
            [witnessed_rule])
         ([``y IN (B : num set)``, ``(P : num -> bool) (witnessed_g y)``],
          ``(P : num -> bool) (witnessed_f B)``))

val _ =
  check
    ("AUTO uses a universal member before rewriting its image away",
     fn () =>
       let
         val next_def = new_definition
           ("witnessed_next_def", ``witnessed_next (x : num) = 0n``)
         val onwards = Tactical.prove
           (``!x. witnessed_g x = witnessed_next x``,
            Rewrite.REWRITE_TAC [witnessed_g_def, next_def])
       in
         valid_closes
           (clasimpLib.AUTO_TAC [witnessed_rule, BoundedRewrites.Once onwards])
           ([``!x. x IN (family : num -> num set) x``,
             ``!y. (P : num -> bool) (witnessed_g y)``],
            ``!z:num. (P : num -> bool) (witnessed_f (family z))``)
       end)

val _ =
  check
    ("a simplifier called by a conversion finds its own witness",
     fn () =>
       let
         val given = ``y IN (B : num set)``
         val left = ``witnessed_f B``
         val right = ``witnessed_g y``
         val ss = clasimpLib.clasimp_ss ()
         val inner = clasimpLib.asm_full_simp ss [witnessed_rule]
         val ctxt = Context.snapshot ()
         fun convert t =
           case inner ([given], boolSyntax.mk_eq (t,right)) ctxt of
               ([],prove) => prove []
             | _ => raise Conv.UNCHANGED
         val fragment = simpLib.std_conv_ss
           {name="WITNESS", pats=[left], conv=convert}
       in
         valid_closes (clasimpLib.asm_full_simp (simpLib.++ (ss,fragment)) [])
           ([given, ``(P : num -> bool) ^right``], ``(P : num -> bool) ^left``)
       end)

(* An unrelated witnessed rule must not send the traversal back into
   itself. The caller still gets the premise of an ordinary rewrite. *)
val _ =
  check
    ("a delegating subgoaler works beside a witnessed rule",
     fn () =>
       let
         val goal = ([], ``witnessed_g y = 0``)
         val ss = clasimpLib.clasimp_ss ()
         fun closes sub rules = valid_closes
           (clasimpLib.asm_full_simp (simpLib.set_subgoaler sub ss) rules)
           goal
         val ok = new_definition ("witnessed_ok_def",
                                  ``witnessed_ok (x:num) = T``)
         val conditional = Tactical.prove
           (``!x. witnessed_ok x ==> witnessed_g x = 0``,
            Rewrite.REWRITE_TAC [witnessed_g_def])
         fun solve ({recurse,...} : Traverse.simp_prover_ctxt) =
           Conv.ORELSEC (Conv.REWR_CONV ok, recurse)
       in
         closes #recurse [witnessed_g_def] andalso
         closes #recurse [witnessed_g_def, witnessed_rule] andalso
         closes solve [conditional, witnessed_rule]
       end)

val _ =
  check
    ("a witness may not change the argument fixed by a cited assumption",
     fn () =>
       let
         val given = ``!y:num. y < 2 ==> ((f:num -> num) x = g y)``
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
                      [Thm.ASSUME given]
         val target = ``(g:num -> num) 0 = f 3``
       in
         leaves_term target simp ([given], target) andalso
         valid_closes simp ([given], ``(g:num -> num) 0 = f (x:num)``)
       end)

val _ =
  check
    ("a witness for the set is found beside its many extensions",
     fn () =>
       let
         val a = ``A : num set``
         fun extension i =
           let val k = numSyntax.term_of_int i
           in ``(P : num -> bool) (witnessed_f (^k INSERT ^a))`` end
         val group = boolSyntax.list_mk_conj (List.tabulate (48, extension))
       in
         valid_closes
           (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
              [witnessed_rule])
           ([``y IN ^a``, ``z IN ^a``, group,
             ``(P : num -> bool) (witnessed_g z)``],
            ``(P : num -> bool) (witnessed_f ^a)``)
       end)

val _ =
  check
    ("FORCE uses the implied member before a rewrite hides its name",
     fn () =>
       let
         fun rule tm = Tactical.prove
           (tm, Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
         val outside = rule
           ``!A x. x IN A ==> witnessed_f (COMPL A) = witnessed_g x``
         val back = rule ``!x. witnessed_g x = witnessed_f {}``
       in
         valid_closes
           (clasimpLib.FORCE_TAC
             [witnessed_rule, outside, BoundedRewrites.Once back])
           ([``(Q : num -> bool) y``, ``!z. Q z ==> z IN (B : num set)``,
             ``(P : num -> bool) (witnessed_g y)``],
            ``(P : num -> bool) (witnessed_f (COMPL B))``)
       end)

(* Where no assumption is a member of the unknown set, a guess closes that
   goal, and the goal that settles the set comes first.  The assumption
   that another element is a member of [B] closes none of them. *)
val _ =
  let
    val chosen =
      [``(R : num set -> bool) {z | Q (h z : num)}``,
       ``c IN (B : num set)``]
    val held = ``(Q : num -> bool) (h (b : num) : num)``
    val denied = boolSyntax.mk_neg held
  in
    List.app
      (fn (name, assumptions, goal) =>
         check
           ("a set is settled before it is guessed: " ^ name,
            fn () =>
              List.all
                (fn tactic => valid_closes (tactic []) (assumptions, goal))
                [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC,
                 clasimpLib.FORCE_TAC]))
      [("a member", held :: chosen,
        ``?A. b IN A /\ (R : num set -> bool) A``),
       ("no member", denied :: chosen,
        ``?A. b NOTIN A /\ (R : num set -> bool) A``),
       ("some member", held :: chosen,
        ``?A. (?x. x IN A) /\ (R : num set -> bool) A``),
       ("some element outside", denied :: chosen,
        ``?A. (?x. x NOTIN A) /\ (R : num set -> bool) A``)]
  end

(* With two members of [B] in context the rule cannot tell which the
   goal wants; the equation itself names the member, in either order of
   the assumptions and as premises. *)
val _ =
  check
    ("a witness the goal names is used when the context has several",
     fn () =>
       List.all
         (fn goal =>
            valid_closes (clasimpLib.CLARSIMP_TAC [witnessed_rule]) goal
            andalso
            valid_closes
              (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
                 [witnessed_rule]) goal)
         [([``a IN (B : num set)``, ``b IN (B : num set)``],
           ``witnessed_f B = witnessed_g b``),
          ([], ``b IN (B : num set) ==> a IN B ==>
                 witnessed_f B = witnessed_g b``)])

local
  val pair_def = new_definition
    ("witness_pair_def", ``witness_pair (x:'a) (y:'a) (n:num) = 0n``)
  val _ = new_definition ("witness_item_def", ``witness_item (x:'a) = T``)
  val box_def = new_definition
    ("witness_box_def", ``witness_box (x:'a) (n:num) = 0n``)
  val wrap_def = new_definition
    ("witness_wrap_def", ``witness_wrap (n:num) = 0n``)
  val _ = new_definition
    ("witness_test_def", ``witness_test (x:num) (y:num) = (x = y)``)
  val rule = Tactical.prove
    (``!n (x:'a) y. witness_item x /\ (n = 0 ==> witness_item y) ==>
        witnessed_g n = witness_pair x y n``,
     Rewrite.REWRITE_TAC [witnessed_g_def, pair_def])
in
val _ =
  check
    ("naming one witness fixes the type but not the value of the other",
     fn () =>
       let
         val facts = [``witness_item 1``]
         val goal = (facts, ``(U:num -> bool) (witnessed_g 3)``)
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [rule]
       in
         leaves [goal] simp goal andalso
         valid_closes simp (facts, ``witnessed_g 3 = witness_pair 1 4 3``)
       end)

val _ =
  check
    ("erasing an unnamed witness takes one use for each occurrence",
     fn () =>
       let
         val erase = Tactical.prove
           (``!x y n. witness_pair x y n = witnessed_f {n}``,
            Rewrite.REWRITE_TAC [pair_def, witnessed_f_def])
         val mono = Thm.INST_TYPE [alpha |-> numSyntax.num] rule
         val p = ``V : num -> num -> bool``
         val given = [``^p (witnessed_f {3}) (witnessed_f {3})``,
                      ``witness_item 1``]
         val goal = (given, ``^p (witnessed_g 3) (witnessed_g 3)``)
         val left = (given, ``^p (witnessed_f {3}) (witnessed_g 3)``)
         fun simp n = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
                        [mono, BoundedRewrites.Ntimes erase n]
       in
         leaves [left] (simp 1) goal andalso valid_closes (simp 2) goal
       end)

val _ =
  check
    ("erasure may keep a context type but not a fresh witness type",
     fn () =>
       let
         fun law tm = Tactical.prove (tm, Rewrite.REWRITE_TAC
           [witnessed_g_def, witnessed_f_def, pair_def, box_def])
         val hidden = law
           ``!n x. (n = 0 ==> witness_item x) ==>
                   witnessed_g n = witness_pair x x n``
         val project = law
           ``!n (x:'a) y. witness_pair x y n = witness_box (NONE:'a option) n``
         val erase = law ``!x n. witness_box x n = witnessed_f {n}``
         val once = BoundedRewrites.Once
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
         val target = ``(U:num -> bool) (witnessed_g 3)``
         val goal = ([], target)
         val given = [``witness_item (z:'a)``]
         val typed = ``(U:num -> bool) (witness_box (NONE:'a option) 3)``
       in
         leaves [goal] (simp [hidden, project]) goal andalso
         leaves [goal] (simp [hidden, once project]) goal andalso
         leaves [(given, typed)] (simp [rule, once project])
           (given, target) andalso
         valid_closes (simp [hidden, project, once erase])
           ([``(U:num -> bool) (witnessed_f {3})``], target)
       end)

val _ =
  check
    ("the parent may erase a witness type after ordinary proofs",
     fn () =>
       let
         fun law tm = Tactical.prove (tm, Rewrite.REWRITE_TAC
           [witnessed_g_def, pair_def, box_def, wrap_def])
         val hidden = law
           ``!n x. (n = 0 ==> witness_item x) ==>
                   witnessed_g n = witness_pair x x n``
         val project = law
           ``!n (x:'a) y. witness_pair x y n = witness_box (NONE:'a option) n``
         val erase = law
           ``!n. witness_wrap (witness_box (NONE:'a option) n) = 0n``
         val ancestor = law
           ``!n (x:num). (n = 0 ==> witness_item x) ==>
               witness_wrap (witness_wrap (witnessed_g n)) =
               witness_pair x x n``
         val rules = [hidden, project, erase]
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
         val target = ``witness_wrap (witnessed_g 3)``
         val goal = ([], ``(U:num -> bool) ^target``)
         val original = ([], ``witness_wrap ^target =
                               witness_box (NONE:num option) 3``)
         val cong = Tactical.prove
           (``!x y z. y = z ==> (witness_test x y = witness_test x z)``,
            Tactical.THEN (Tactical.REPEAT Tactic.GEN_TAC,
              Tactical.THEN (Thm_cont.DISCH_THEN Tactic.SUBST1_TAC,
                             Tactic.REFL_TAC)))
         val ignored = ([], ``witness_test ^target ^target =
                              witness_test 0 0``)
         val donor = ([snd goal], ``witness_test ^target 0``)
         val threaded = simpLib.++ (clasimpLib.clasimp_ss (),
                                    simpLib.threaded_cong_ss [cong])
       in
         List.all (fn tac => leaves [ignored] tac ignored andalso
                             leaves [donor] tac donor)
           [simp (markerLib.Cong cong :: rules),
            clasimpLib.asm_full_simp threaded rules] andalso
         leaves [goal] (simp [hidden, project, BoundedRewrites.Once erase])
           goal andalso
         leaves_term ``(U:num -> bool) 0`` (simp rules) goal andalso
         List.all (fn tac =>
           valid_closes (tac rules) ([], ``^target = 0n``) andalso
           valid_closes (tac (ancestor::rules)) original)
           [simp, clasimpLib.AUTO_TAC]
       end)
end

val _ =
  check
    ("either member suffices for a proof, neither determines a residual",
     fn () =>
       let
         val all = ``!z. (P : num -> bool) (witnessed_g z)``
         val other = ``!z. (X : num -> bool) (witnessed_g z)``
         val w = ``(P : num -> bool) (witnessed_f B)``
         val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
         fun check_members members =
           let val open_goal = (members @ [other], w)
           in
             valid_closes (simp [witnessed_rule]) (members @ [all], w) andalso
             valid_closes (clasimpLib.CLARSIMP_TAC [witnessed_rule])
               (all :: members, w) andalso
             leaves [open_goal] (simp [witnessed_rule]) open_goal
           end
       in
         List.all check_members
           [[``a IN (B : num set)``, ``b IN (B : num set)``],
            [``(B : num set) a``, ``(B : num set) b``],
            [``(B : num set) a``]]
       end)

(* A condition that becomes [x = t] names [x] where the context names
   nothing: [x IN {a}], also where the term has another left-hand side
   below it, and an equation that is stated about a member. *)
val _ =
  let
    val successor =
      Tactical.prove
        (``!A x y. y IN A /\ (x = SUC y) ==> witnessed_f A = witnessed_g x``,
         Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
  in
    check
      ("a variable is named by a condition that equates it",
       fn () =>
         List.all
           (fn (rule, goal) =>
              List.all (fn tactic => valid_closes (tactic [rule]) goal)
                [clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
                 clasimpLib.FORCE_TAC])
           [(witnessed_rule,
             ([``(P : num -> bool) (witnessed_g a)``],
              ``(P : num -> bool) (witnessed_f {a})``)),
            (witnessed_rule,
             ([``!z. (Q : num -> bool) z``,
               ``(P : num -> bool) (witnessed_g (witnessed_g a))``],
              ``(P : num -> bool) (witnessed_f {witnessed_f {a}})``)),
            (successor,
             ([``c IN (B : num set)``,
               ``(P : num -> bool) (witnessed_g (SUC c))``],
              ``(P : num -> bool) (witnessed_f B)``))])
  end

(* The rules are not tried at the terms of a goal that closes without
   them.  With the second one, which undoes the first, each of the nested
   sets would be written in as many ways as there are sets around it. *)
val _ =
  let
    val back =
      Tactical.prove
        (``!x. witnessed_g x = witnessed_f {x}``,
         Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
    val nested =
      funpow 48 (fn set => ``{witnessed_f ^set}``) ``B : num set``
    val fact = ``(P : num -> bool) (witnessed_f ^nested)``
    val conclusion = ``(Q : num -> bool) 1``
    val goal =
      ([``y IN (B : num set)``, boolSyntax.mk_disj (fact, conclusion),
        boolSyntax.mk_imp (fact, ``(Q : num -> bool) (1 + 0)``)],
       conclusion)
  in
    check
      ("a goal that needs no witnessed rule is not searched with them first",
       fn () =>
         List.all
           (fn rules =>
              List.all (fn tactic => valid_closes (tactic rules) goal)
                [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
                 clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
                 clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC])
           [[witnessed_rule], [witnessed_rule, back]])
  end

(* Nor does the size of the work on such terms grow much faster than they
   do where a goal needs the rules, or its search does. *)
val _ =
  let
    val back =
      Tactical.prove
        (``!x. witnessed_g x = witnessed_f {x}``,
         Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
    val nested =
      funpow 100 (fn set => ``{witnessed_f ^set}``) ``B : num set``
    val goal =
      ([``y IN (B : num set)``, ``(P : num -> bool) (witnessed_g y)``,
        ``(P : num -> bool) (witnessed_f ^nested) ==> Q (7 : num)``],
       ``(P : num -> bool) (witnessed_f B)``)
  in
    check
      ("witnessed rules rewrite a goal beside deeply nested terms",
       fn () =>
         List.all
           (fn rules =>
              List.all (fn tactic => valid_closes (tactic rules) goal)
                [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
                 clasimpLib.FASTFORCE_TAC])
           [[witnessed_rule], [witnessed_rule, back]])
  end

(* A term is in normal form only under the rewrites there are.  One with a
   bound waits while the rule's left-hand side is on trial, and rewrites
   what the rule made of it afterwards.  One that a call excludes rewrites
   the same terms in the calls before and after. *)
val _ =
  let
    val witnessed_l_def =
      new_definition ("witnessed_l_def", ``witnessed_l (x : num) = 0n``)
    val onwards =
      Tactical.prove
        (``!x. witnessed_g x = witnessed_l x``,
         Rewrite.REWRITE_TAC [witnessed_g_def, witnessed_l_def])
    val given =
      [``y IN (B : num set)``, ``(P : num -> bool) (witnessed_l y)``]
    val goal = (given, ``(P : num -> bool) (witnessed_f B)``)
    val simp = clasimpLib.asm_full_simp
    val plain = clasimpLib.clasimp_ss ()
    val ss =
      simpLib.++
        (plain, simpLib.rewrites_with_names
                  [({Thy = Theory.current_theory (), Name = "onwards"},
                    onwards)])
  in
    check
      ("a rewrite with a bound applies to what a witnessed rule makes",
       fn () =>
         List.all
           (fn tactic =>
              valid_closes
                (tactic [witnessed_rule, BoundedRewrites.Once onwards]) goal)
           [simp plain, clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
            clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC]);
    check
      ("an excluded rewrite rewrites nothing that a witnessed rule makes",
       fn () =>
         valid_closes (simp ss [witnessed_rule]) goal andalso
         leaves [(given, ``(P : num -> bool) (witnessed_g y)``)]
           (simp ss [witnessed_rule, markerLib.Excl "onwards"]) goal andalso
         valid_closes (simp ss [witnessed_rule]) goal)
  end

(* The context names a variable only at the types of the term rewritten:
   a fact about another type is no second witness. *)
val _ =
  let
    val typed_w_def = new_definition ("typed_w_def", ``typed_w = (ARB : 'a)``)
    val typed_v_def =
      new_definition ("typed_v_def", ``typed_v (x : 'b) = (ARB : 'a)``)
    val _ =
      new_definition ("typed_l_def", ``typed_l (x : 'b) (y : 'a) = T``)
    val rule =
      Tactical.prove
        (``!(x : 'b) (y : 'a). typed_l x y ==> typed_w = (typed_v x : 'a)``,
         Rewrite.REWRITE_TAC [typed_w_def, typed_v_def])
    val named =
      [``typed_l (b : num) (y : 'c)``,
       ``(P : 'c -> bool) (typed_v (b : num))``]
    val other = ``typed_l (a : num) (m : num)``
  in
    check
      ("the context names a variable at the types of the goal",
       fn () =>
         List.all
           (fn assumptions =>
              List.all
                (fn tactic =>
                   valid_closes (tactic [rule])
                     (assumptions, ``(P : 'c -> bool) typed_w``))
                [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
                 clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
                 clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC])
           [other :: named, named @ [other]])
  end

(* A rule may leave a larger instance of its left-hand side.  It is not
   applied to that one without end, but as often as a conditional in it
   asks for. *)
val _ =
  let
    val definitions =
      [new_definition ("growing_c_def", ``growing_c (k : num) = T``),
       new_definition ("growing_f_def", ``growing_f (n : num) = 0n``),
       new_definition ("growing_g_def", ``growing_g n = SUC n``),
       new_definition ("growing_p_def", ``growing_p (n : num) = T``),
       new_definition
         ("growing_h_def", ``growing_h (k : num) (n : num) = 0n``)]
    fun rule statement =
      Tactical.prove
        (statement,
         Rewrite.REWRITE_TAC
           (pairTheory.SND :: boolTheory.COND_ID :: definitions))
    val c = ``growing_c e``
    val dropped =
      ([rule ``!n k. growing_c k ==>
                growing_f n = SND (growing_f (growing_g n), growing_h k n)``],
       ([c, ``(P : num -> bool) (growing_h e a)``],
        ``(P : num -> bool) (growing_f a)``))
    val ended =
      ([rule ``!n k. growing_c k ==>
                growing_f n =
                  if growing_p n then growing_h k n
                  else growing_f (growing_g n)``],
       ([c, ``~growing_p a``, ``growing_p (growing_g a)``,
         ``(P : num -> bool) (growing_h e (growing_g a))``],
        ``(P : num -> bool) (growing_f a)``))
    val recursion =
      rule ``!n k. growing_c k ==>
                   growing_f n = growing_h k (growing_f (growing_g n))``
    val stop = rule ``!n. growing_p n ==> growing_f n = 0``
    val target = ``(P : num -> bool) (growing_f a)``
    fun step n = ``growing_g ^n``
    fun guarded depth =
      let
        val last = funpow depth step ``a:num``
        val result = funpow depth (fn t => ``growing_h e ^t``) ``0n``
        val goal = ([``growing_p ^last``, c, ``(P : num -> bool) ^result``],
                    target)
        val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
      in
        List.all (fn rules => valid_closes (simp rules) goal)
          [[recursion, stop], [stop, recursion]]
      end
    val twice = ``(P : num -> bool) (growing_h e (growing_h e 0))``
    val assumed =
      ([recursion],
       ([c, ``growing_f (growing_g (growing_g a)) = 0``, twice],
        ``(P : num -> bool) (growing_f a)``))
    val cited =
      ([recursion, rule ``growing_f (growing_g (growing_g 1)) = 0``],
       ([c, twice],
        ``(P : num -> bool) (growing_f 1)``))
    val argument =
      ([recursion],
       ([c, ``growing_g (growing_g a) = b``, ``growing_f b = 0``, twice],
        ``(P : num -> bool) (growing_f a)``))
    val tactics =
      [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
       clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
       clasimpLib.FASTFORCE_TAC]
    fun closed (rules, goal) =
      List.all (fn tactic => valid_closes (tactic rules) goal) tactics
  in
    check ("a rule is not applied to its own growing results without end",
           fn () => closed dropped);
    check ("a rule follows a growing recursion that a conditional ends",
           fn () => closed ended);
    check ("an assumed condition ends a growing recursion in either order",
           fn () => List.all guarded [2, 5]);
    check ("a rule follows a growing recursion that another rewrite ends",
           fn () => List.all closed [assumed, cited, argument])
  end

(* Cited with a bound, such a rule closes the equation it states. *)
val _ =
  check
    ("a rule with a bound and a variable of its conditions rewrites",
     fn () =>
       List.all
         (fn rule =>
            List.all
              (fn tactic =>
                 valid_closes (tactic [rule])
                   ([``y IN (B : num set)``],
                    ``witnessed_f B = witnessed_g y``))
              [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
               clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
               clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC])
         [BoundedRewrites.Once witnessed_rule,
          BoundedRewrites.Ntimes witnessed_rule 2] andalso
       List.all
         (fn tactic =>
            valid_closes (tactic [BoundedRewrites.Once witnessed_rule])
              ([``y IN (B : num set)``],
               ``(\z. witnessed_f B + z) = (\z. witnessed_g y + z)``))
         [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
          clasimpLib.FASTFORCE_TAC])

(* Such a rewrite that another rule undoes is not made: the simplifier
   turns [MAP f []] back to [[]], and a cited rule [g x] to [f s].  The
   rest of the goal is simplified all the same. *)
val _ =
  check
    ("CLARSIMP leaves out a rewrite the simplifier undoes",
     fn () =>
       leaves [([``(Q : num -> bool) 2``, ``(P : num -> bool) 1``],
                ``r : bool``)]
         (clasimpLib.CLARSIMP_TAC
            [Tactical.prove
               (``!f : num -> num. ONE_ONE f ==> [] = MAP f []``,
                Rewrite.REWRITE_TAC [listTheory.MAP])])
         ([``(P : num -> bool) 1 /\ (Q : num -> bool) 2``], ``r : bool``))
val _ =
  let
    val witnessed_s_def =
      new_definition ("witnessed_s_def", ``witnessed_s = {0n}``)
    val back =
      Tactical.prove
        (``!x. witnessed_g x = witnessed_f witnessed_s``,
         Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
  in
    check
      ("CLARSIMP leaves out a rewrite a cited rule undoes",
       fn () =>
         leaves
           [([``(P : num -> bool) (witnessed_f witnessed_s)``,
              ``y IN witnessed_s``], ``r : bool``)]
           (clasimpLib.CLARSIMP_TAC [witnessed_rule, back])
           ([``(P : num -> bool) (witnessed_g y)``,
             ``y IN witnessed_s``], ``r : bool``));
    check
      ("a rewrite with a bound is not used up by a step that is undone",
       fn () =>
         List.all
           (fn rules =>
              valid_closes
                (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) rules)
                ([``y IN witnessed_s``,
                  ``(P : num -> bool) (witnessed_f witnessed_s)``],
                 ``(P : num -> bool) (witnessed_g y)``))
           [[witnessed_rule, BoundedRewrites.Once back],
            [BoundedRewrites.Once back, witnessed_rule]]);
    check
      ("CLARSIMP keeps two uses for the goal beside a witnessed fact",
       fn () =>
         valid_closes
           (clasimpLib.CLARSIMP_TAC
              [witnessed_rule, BoundedRewrites.Ntimes back 2])
           ([``y IN (B : num set)``, ``z IN (B : num set)``],
            ``witnessed_g y = witnessed_g z``));
    (* The one use goes to the assumption, but the goal needs it at neither
       side or at both. *)
    check
      ("CLARSIMP tries a goal again without a rewrite it used up",
       fn () =>
         List.all
           (fn rules =>
              valid_closes (clasimpLib.CLARSIMP_TAC rules)
                ([``y IN (B : num set)``,
                  ``(P : num -> bool) (witnessed_g y)``],
                 ``(P : num -> bool) (witnessed_f B)``))
           [[witnessed_rule, BoundedRewrites.Once back],
            [BoundedRewrites.Once back, witnessed_rule]]);
    check
      ("a rewrite with a bound serves after a step that is undone",
       fn () =>
         let
           val bounded_k_def =
             new_definition ("bounded_k_def", ``bounded_k (n : num) = n``)
           val inner =
             Tactical.prove
               (``!A x. x IN A ==>
                        witnessed_f A = witnessed_g (bounded_k x)``,
                Rewrite.REWRITE_TAC [witnessed_f_def, witnessed_g_def])
           val unfold = BoundedRewrites.Once bounded_k_def
         in
           List.all
             (fn tactic =>
                valid_closes (tactic [inner, back, unfold])
                  ([``y IN witnessed_s``,
                    ``(P : num -> bool) (witnessed_f witnessed_s)``,
                    ``(Q : num -> bool) y``],
                   ``(Q : num -> bool) (bounded_k y)``))
             [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
              clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC]
         end);
    check
      ("a rewrite with a bound keeps its own conditions beside such a rule",
       fn () =>
         let
           val witnessed_q_def =
             new_definition
               ("witnessed_q_def", ``witnessed_q (A : num set) = T``)
           val member =
             Tactical.prove
               (``!A x. x IN A ==> witnessed_q A``,
                Rewrite.REWRITE_TAC [witnessed_q_def])
         in
           valid_closes
             (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
                [witnessed_rule, BoundedRewrites.Once member])
             ([``y IN (B : num set)``], ``witnessed_q B``)
         end);
    check
      ("a rule applies to a set written out beside one that leads back",
       fn () =>
         List.all
           (fn rules =>
              List.all (valid_closes (clasimpLib.CLARSIMP_TAC rules))
                [([``(P : num -> bool) (witnessed_g 3)``],
                  ``(P : num -> bool) (witnessed_f {3})``),
                 ([``(P : num -> bool) (witnessed_g x)``],
                  ``(P : num -> bool) (witnessed_f {x})``),
                 ([``(P : num -> bool) (witnessed_f {3})``],
                  ``(P : num -> bool) (witnessed_g 3)``),
                 ([``!x. (P : num -> bool) (witnessed_g x)``],
                  ``(P : num -> bool) (witnessed_f {3})``),
                 ([], ``witnessed_f {3} = witnessed_g 3``)])
           [[witnessed_rule, back], [back, witnessed_rule]]);
    check
      ("a rule applies to the set of what a cited rule leaves",
       fn () =>
         valid_closes (clasimpLib.CLARSIMP_TAC [witnessed_rule, back])
           ([``y IN (B : num set)``,
             ``(P : num -> bool) (witnessed_g (witnessed_g y))``],
            ``(P : num -> bool) (witnessed_f {witnessed_f B})``))
  end

(* A rewrite left out does not keep another rule for the same term from
   being used, in either order. *)
val _ =
  let
    val undone =
      Tactical.prove
        (``!A x. x IN A ==>
                 witnessed_f A = witnessed_g x + witnessed_f A``,
         Rewrite.REWRITE_TAC
           [witnessed_f_def, witnessed_g_def, arithmeticTheory.ADD_CLAUSES])
    val goal =
      ([``y IN (B : num set)``, ``(P : num -> bool) (witnessed_g y)``],
       ``(P : num -> bool) (witnessed_f B)``)
  in
    check
      ("a rule for a term is used where another one's rewrite is left out",
       fn () =>
         List.all
           (fn rules => valid_closes (clasimpLib.CLARSIMP_TAC rules) goal)
           [[undone, witnessed_rule], [witnessed_rule, undone]])
  end

(* The left-hand side in the right-hand side does no harm where
   simplification removes it. *)
val _ =
  check
    ("a witnessed rewrite is made where its left-hand side does not stay",
     fn () =>
       valid_closes
         (clasimpLib.CLARSIMP_TAC
            [Tactical.prove
               (``!A x. x IN A ==>
                        witnessed_f A =
                        if x IN A then witnessed_g x else witnessed_f A``,
                Rewrite.REWRITE_TAC
                  [witnessed_f_def, witnessed_g_def, boolTheory.COND_ID])])
         ([``y IN (B : num set)``, ``(P : num -> bool) (witnessed_g y)``],
          ``(P : num -> bool) (witnessed_f B)``))

(* A left-hand side inside another is met again in the condition of the
   outer one's rule, and where the outer one is on trial.  The work does
   not multiply with the depth, so a small budget is enough. *)
local
  fun nested 0 = ``B : num set``
    | nested n = ``{witnessed_f ^(nested (n - 1))}``
  val witnessed_by_def =
    new_definition ("witnessed_by_def",
      ``witnessed_by (x : num) (A : num set) = (x = x)``)
  val definitions =
    [witnessed_f_def, witnessed_g_def, arithmeticTheory.ADD_CLAUSES,
     arithmeticTheory.SUB_EQUAL_0]
  fun undone condition =
    Tactical.prove
      (``!A x. ^condition ==>
               witnessed_f A =
               witnessed_g x + (witnessed_f A - witnessed_g x)``,
       Rewrite.REWRITE_TAC definitions)
  val depth = 8
  val goal =
    ``witnessed_f ^(nested depth) IN {witnessed_f ^(nested depth); 1}``
  fun closes_cheaply rule assumptions =
    valid_closes (clasimpLib.FORCE_TAC [rule]) (assumptions, goal) andalso
    (case charged (fn budget => clasimpLib.FORCE_TAC_BUDGETED budget [rule])
            (SOME 20000) (assumptions, goal) of
         (Leaves [], _) => true
       | _ => false)
  val _ = new_constant ("witnessed_guard", ``:num -> bool``)
  val guarded_rule = Tactical.prove
    (``!A x. x IN A /\ witnessed_guard x ==>
             witnessed_f A = witnessed_g x``,
     Rewrite.REWRITE_TAC definitions)
  val givens = [``y IN (B : num set)``, ``witnessed_guard y``,
                ``(P : num -> bool) (witnessed_g y)``]
in
val _ =
  check
    ("a conjunctive witness closes beside a deeply nested assumption",
     fn () =>
       valid_closes (clasimpLib.FORCE_TAC [guarded_rule])
         (givens @ [``(P : num -> bool) (witnessed_f ^(nested 100)) ==>
                      witnessed_guard 7``],
          ``(P : num -> bool) (witnessed_f B)``))

(* Splitting the assumptions leaves a small case between two cases
   with a large atom. Closing it must not make search traverse that
   atom in the next case. *)
val _ =
  check
    ("FASTFORCE can name a large atom after closing a smaller case",
     fn () =>
       let
         val large = ``(P : num -> bool) (witnessed_f ^(nested 700))``
         val goal =
           (givens @ [``witnessed_guard 1 \/ ^large``,
                      ``witnessed_guard 1 ==> witnessed_guard 2``,
                      ``^large ==> witnessed_guard 2``],
            ``(P : num -> bool) (witnessed_f B) /\ witnessed_guard 2``)
       in
         autoTestTimeout.apply (Time.fromSeconds 5)
           (valid_closes (clasimpLib.FASTFORCE_TAC [guarded_rule])) goal
         handle autoTestTimeout.TIMEOUT _ => false
       end)

val _ =
  check
    ("naming a large proposition respects IgnAsm",
     fn () =>
       let
         val def = new_definition
           ("witness_top_def", ``witness_top (b:bool) = T``)
         val ss = simpLib.++ (boolSimps.bool_ss,
                              simpLib.rewrites [Thm.SPEC boolSyntax.T def])
         val p = ``witnessed_by y ^(nested 6)``
         val goal = ([p, ``^p ==> q:bool``], ``witness_top (q:bool)``)
         val ignore_p = markerLib.IgnAsm [QUOTE "witnessed_by _ _"]
         fun retains simp =
           let val tac = simp ss [ignore_p, witnessed_rule]
           in
             case residual tac goal of
                 [(_, w)] => aconv w (#2 goal)
               | _ => false
           end
       in
         retains clasimpLib.asm_full_simp andalso
         retains clasimpLib.safe_asm_full_simp
       end)

val _ =
  check
    ("nested left-hand sides of a rewrite left out are tried once",
     fn () =>
       closes_cheaply (undone ``(x : num) IN A``) [``y IN (B : num set)``])
val _ =
  check
    ("a rewrite left out at every level of a nested term is tried once",
     fn () =>
       closes_cheaply (undone ``witnessed_by (x : num) (A : num set)``)
         (List.tabulate (depth + 1, fn i =>
            ``witnessed_by ^(mk_var ("w" ^ Int.toString i, ``:num``))
                ^(nested i)``)))
end

(* A rule stated at a set builder reads the goal's set variable in its
   conclusion, and the witnessed rule's condition is a membership that
   such a rule has to read first.  It is read where the condition is
   asked, also while the term around it is being read: with [readable],
   [witnessed_t Q] becomes [witnessed_o (witnessed_f Q)]. *)
local
  val witnessed_i_def =
    new_definition ("witnessed_i_def", ``witnessed_i (A : num set) = A``)
  val witnessed_m_def =
    new_definition ("witnessed_m_def", ``witnessed_m (A : num set) = A``)
  val witnessed_t_def =
    new_definition ("witnessed_t_def", ``witnessed_t (A : num set) = 0n``)
  val witnessed_o_def =
    new_definition ("witnessed_o_def", ``witnessed_o (n : num) = 0n``)
  fun by_definition term =
    Tactical.prove
      (term,
       Rewrite.REWRITE_TAC
         [witnessed_f_def, witnessed_g_def, witnessed_i_def, witnessed_m_def,
          witnessed_t_def, witnessed_o_def, GSPEC_ETA])
  val common =
    [by_definition
       ``!A x. x IN witnessed_i A ==> witnessed_f A = witnessed_g x``,
     by_definition ``!P. witnessed_i {y | P y} = witnessed_m P``]
  val readable =
    by_definition ``!P. witnessed_t {y | P y} = witnessed_o (witnessed_f P)``
  val rules =
    [by_definition ``!P. witnessed_t P = witnessed_o (witnessed_f P)``,
     readable,
     by_definition
       ``!P. witnessed_t {y | P y} = witnessed_o (witnessed_f {y | P y})``]
  val member = ``y IN witnessed_m (Q : num -> bool)``
  val holds = ``(Q : num -> bool) 1``
  val unread = ``(P : num -> bool) (witnessed_t Q)``
  val finished = ``(P : num -> bool) (witnessed_o (witnessed_g y))``
  val goals =
    [([member, holds, finished], unread),
     ([member, holds, unread], finished),
     ([member, holds, finished, ``(P : num -> bool) (witnessed_f Q) ==> R 1``,
       ``(P : num -> bool) (witnessed_g y)``], ``^unread /\ R 1``),
     ([member, holds, finished],
      ``^unread /\ (witnessed_f Q = witnessed_g y)``)]
  val tactics =
    [("CLARSIMP_TAC", clasimpLib.CLARSIMP_TAC),
     ("asm_full_simp",
      clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())),
     ("AUTO_TAC", clasimpLib.AUTO_TAC),
     ("FORCE_TAC", clasimpLib.FORCE_TAC),
     ("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC)]
in
val _ =
  app
    (fn (name, tactic) =>
       check
         (name ^ " reads a witnessed rule's condition while it reads a term",
          fn () =>
            List.all
              (fn rule =>
                 List.all (valid_closes (tactic (rule :: common))) goals)
              rules))
    tactics

(* A rule's condition may need a part of the term that is being read.
   The part can be read once that is over, where it was not tried before,
   as in a branch of a conditional; and so can a term that waits for such
   a part.  With an assumption of the condition's own it is read at
   once.  Where the part cannot be read only because the rewrite of
   [trial_f trial_s] is being tried, the condition asked meanwhile holds
   afterwards, and so does one that is first asked in a later reading, or
   when a condition that was pending no longer is. *)
local
  fun same_set name =
    let val constant = mk_var (name, ``:num set -> num set``)
    in new_definition (name ^ "_def", ``^constant A = A``) end
  fun every_set name =
    let val constant = mk_var (name, ``:num set -> bool``)
    in new_definition (name ^ "_def", ``^constant A = T``) end
  val definitions =
    map same_set ["part_f", "part_f'", "part_g", "part_g'", "part_h",
                  "part_h'"] @
    map every_set ["part_p", "part_q", "part_r", "part_s"]
  val trial_definitions =
    map (fn (name, term) => new_definition (name, term))
      [("trial_f_def", ``trial_f (A : num set) = 0n``),
       ("trial_g_def", ``trial_g (x : num) = 0n``),
       ("trial_k_def", ``trial_k (A : num set) (n : num) = 0n``),
       ("trial_p_def", ``trial_p (n : num) = T``),
       ("trial_q_def", ``trial_q = (UNIV : num set)``),
       ("trial_r_def", ``trial_r = (UNIV : num set)``),
       ("trial_s_def", ``trial_s = (UNIV : num set)``),
       ("trial_b_def", ``trial_b = T``)]
  fun by_part_definition term =
    Tactical.prove
      (term,
       Rewrite.REWRITE_TAC
         ([witnessed_f_def, witnessed_g_def, GSPEC_ETA] @ definitions @
          trial_definitions))
  val read_part = by_part_definition ``!P. part_f {y | P y} = part_f' P``
  val assumed_part =
    by_part_definition ``!P. a ==> (part_f {y | P y} = part_f' P)``
  val part_holds = by_part_definition ``!P. part_p (part_f' P)``
  val in_branch =
    [by_part_definition
       ``!b A B. part_p A ==> (witnessed_f (if b then A else B) = 0)``,
     read_part, part_holds]
  val in_condition =
    [by_part_definition ``!A. (a ==> part_p A) ==> (witnessed_f A = 0)``,
     assumed_part, part_holds]
  val in_part =
    [by_part_definition
       ``!b A B. part_r (part_h (part_g A)) ==>
                 (witnessed_f (if b then part_f A else B) = 0)``,
     read_part, part_holds,
     by_part_definition ``!P. part_p (part_f P) ==>
                              (part_g {y | P y} = part_g' P)``,
     by_part_definition ``!P. part_q P ==> (part_h {y | P y} = part_h' P)``,
     by_part_definition ``!P. part_q (part_g' P)``,
     by_part_definition ``!P. part_r (part_h' P)``]
  val witnessed_in_branch =
    [by_part_definition
       ``!b A B x. x IN B /\ part_p A ==>
                   (witnessed_f (if b then A else B) = witnessed_g x)``,
     read_part, part_holds]
  fun trial_rules result =
    [by_part_definition
       ``!b A B. part_p A ==> (witnessed_f (if b then A else B) = 0)``,
     part_holds,
     by_part_definition ``!A x. x IN A ==> (trial_f A = trial_g x)``,
     by_part_definition
       ``!x. trial_g x = trial_k (part_f trial_q) ^result``,
     by_part_definition ``!A n. trial_p (trial_k A n)``]
  val on_trial =
    by_part_definition ``!P. trial_p (trial_f trial_s) ==>
                             (part_f {y | P y} = part_f' P)``
  val in_trial =
    on_trial ::
    trial_rules
      ``witnessed_t (if trial_b then part_f trial_q else trial_r)``
  val after_trial = on_trial :: trial_rules ``0n``
  val below_condition =
    [by_part_definition ``!P. part_q (part_g P) ==>
                              (part_f {y | P y} = part_f' P)``,
     by_part_definition ``!P. trial_p (trial_f trial_s) ==>
                              (part_g {y | P y} = part_g' P)``,
     by_part_definition ``!P. part_q (part_g' P)``,
     by_part_definition ``!P. part_r (part_g' P)``,
     by_part_definition ``!P. part_r (part_g P) ==> part_s P``] @
    trial_rules ``0n``
  val read_later =
    ``(P : num -> bool)
        (witnessed_t (if trial_b then part_f trial_q else trial_r))``
  val zero = ``(P : num -> bool) (witnessed_o 0)``
  val branch = ``if b then part_f Q else (R : num set)``
  fun goals set =
    let val read = ``(P : num -> bool) (witnessed_t ^set)``
    in
      [([holds, zero], read),
       ([holds, zero], ``^read /\ (witnessed_f ^set = 0)``)]
    end
  val cases =
    [(in_branch, goals branch), (in_part, goals branch),
     (in_condition, goals ``part_f (Q : num -> bool)``),
     (witnessed_in_branch,
      [([holds, ``y IN (R : num set)``, finished],
        ``(P : num -> bool) (witnessed_t ^branch)``)]),
     (in_trial,
      [([``trial_q 1``, ``y IN trial_s``],
        ``trial_p (trial_f trial_s) /\
          (witnessed_f
             (if trial_b then part_f trial_q else trial_r) = 0)``)]),
     (after_trial,
      [([``trial_q 1``, ``y IN trial_s``, zero],
        ``trial_p (trial_f trial_s) /\ ^read_later``)]),
     (below_condition,
      [([``trial_q 1``, ``y IN trial_s``, zero],
        ``part_s trial_q /\ ^read_later``)])]
in
val _ =
  app
    (fn (name, tactic) =>
       check
         (name ^ " answers a condition about a part of a term once it is read",
          fn () =>
            List.all
              (fn (rules, goals) =>
                 List.all (valid_closes (tactic (readable :: rules))) goals)
              cases))
    tactics
end
end
end

(* The condition of a rule that names a variable may hold an instance of
   the rule's own left-hand side, at an earlier number or at a new
   variable.  At 0 the first rule's condition is about 0 again and is not
   asked once more; the second rule's goes on with new variables and ends
   at the limit on nested conditions.  FUNPOW_CONG's is to name its [g],
   and is not asked again for a new variable. *)
local
  val counted_f_def =
    new_definition ("counted_f_def", ``counted_f (n : num) = 0n``)
  val counted_g_def =
    new_definition ("counted_g_def", ``counted_g (n : num) = 0n``)
  val counted_p_def =
    new_definition ("counted_p_def", ``counted_p (n : num) = T``)
  val rule =
    Tactical.prove
      (``!n x. x IN B /\ (n <> 0 ==> counted_p (counted_f (n - 1))) ==>
               (counted_f n = counted_g x)``,
       Rewrite.REWRITE_TAC [counted_f_def, counted_g_def])
  val below_rule =
    Tactical.prove
      (``!n x. x IN B /\ (!m. m < n ==> counted_p (counted_f m)) ==>
               (counted_f n = counted_g x)``,
       Rewrite.REWRITE_TAC [counted_f_def, counted_g_def])
  val goal =
    ([``y IN (B : num set)``, ``counted_p (counted_g y)``],
     ``counted_p (counted_f 5)``)
  fun ends_within units goal arguments tactic =
    case charged (fn budget => tactic budget arguments) (SOME units) goal of
        (Cutoff _, _) => false
      | _ => true
in
val _ =
  check
    ("a witnessed rule's condition is not asked again while it is asked",
     fn () =>
       (case charged (fn budget => clasimpLib.FORCE_TAC_BUDGETED budget [rule])
               (SOME 20000) goal of
            (Leaves [], _) => true
          | _ => false) andalso
       List.all (fn tactic => valid_closes (tactic [rule]) goal)
         [clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()),
          clasimpLib.AUTO_TAC, clasimpLib.FASTFORCE_TAC])
val _ =
  check
    ("the conditions of a witnessed rule end at the limit on nesting",
     fn () =>
       ends_within 150000
         ([``y IN (B : num set)``], ``counted_p (counted_f n)``)
         [below_rule] clasimpLib.CLARSIMP_TAC_BUDGETED)
val _ =
  check
    ("a condition that names a witness is not asked for a new variable",
     fn () =>
       List.all
         (ends_within 20000 ([], ``p ==> q : bool``)
            [arithmeticTheory.FUNPOW_CONG])
         [clasimpLib.CLARSIMP_TAC_BUDGETED, clasimpLib.FORCE_TAC_BUDGETED])
end

(* An equation that a rule with such a variable states is read either way
   round.  Its condition may also leave a variable open that the equation
   does not have, and hold by simplification alone. *)
local
  val turned_f_def =
    new_definition ("turned_f_def", ``turned_f (n : num) = 0n``)
  val turned_l_def =
    new_definition ("turned_l_def",
      ``turned_l (g : num -> num) (n : num) = 0n``)
  val turned_s_def =
    new_definition ("turned_s_def", ``turned_s (A : num set) = 0n``)
  val turned_r_def =
    new_definition ("turned_r_def", ``turned_r (x : num) (y : num) = T``)
  val definitions = [turned_f_def, turned_l_def, turned_s_def]
  val below_rule =
    Tactical.prove
      (``!n g. (!m. m < n ==> (turned_f m = g m)) ==>
               (turned_f n = turned_l g n)``,
       Rewrite.REWRITE_TAC definitions)
  val related_rule =
    Tactical.prove
      (``!A x y. x IN A /\ turned_r x y ==> (turned_s A = turned_f y)``,
       Rewrite.REWRITE_TAC definitions)
  val tactics =
    [("clarsimp", clasimpLib.CLARSIMP_TAC),
     ("asm_full_simp",
      clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())),
     ("auto", clasimpLib.AUTO_TAC)]
in
val _ =
  app (fn (name, tactic) =>
    check
      (name ^ " reads a witnessed rule's equation either way round",
       fn () =>
         List.all (fn (rule, goal) => valid_closes (tactic [rule]) goal)
           [(below_rule, ([], ``?g. turned_f 0 = turned_l g 0``)),
            (below_rule, ([], ``?g. turned_l g 0 = turned_f 0``)),
            (related_rule,
             ([``turned_r b c``], ``turned_s {a; b} = turned_f c``)),
            (related_rule,
             ([``turned_r b c``], ``turned_f c = turned_s {a; b}``))]))
    tactics

(* A condition about a function below a bound names the function by the
   values it leaves.  Naming it as the function that the rule rewrites is
   no use: that hides the equation from the rule. *)
val recursion_rule =
  Tactical.prove
    (``!n g. (!m. m < n ==> (turned_f m = g m)) ==>
             (turned_f n = if n = 0 then 0 else g (n - 1))``,
     Tactical.EVERY
       [Tactical.REPEAT Tactic.STRIP_TAC, Tactic.COND_CASES_TAC,
        Rewrite.ASM_REWRITE_TAC [turned_f_def],
        Tactical.FIRST_X_ASSUM
          (Tactic.MP_TAC o Thm.SPEC ``n - 1n``),
        bossLib.ASM_SIMP_TAC bossLib.arith_ss [turned_f_def]])
val _ = new_definition ("turned_c_def", ``turned_c (n : num) = 0n``)
val _ =
  app (fn (name, tactic) =>
    check
      (name ^ " names a function that a condition compares with another",
       fn () =>
         List.all (fn (rule, goal) => valid_closes (tactic [rule]) goal)
           [(below_rule,
             ([``turned_f 0 = h 0``], ``turned_f 1 = turned_l h 1``)),
            (below_rule,
             ([``turned_f 0 = turned_c 0``],
              ``turned_f 1 = turned_l turned_c 1``)),
            (below_rule,
             ([``turned_f 0 = 3``], ``turned_f 1 = turned_l (\x. 3) 1``)),
            (below_rule,
             ([``turned_f 0 = 0``,
               ``(P : num -> bool) (turned_l (\x. 0) 1)``],
              ``(P : num -> bool) (turned_f 1)``)),
            (below_rule, ([], ``turned_f 1 = turned_l turned_f 1``)),
            (below_rule, ([], ``turned_f n = turned_l turned_f n``)),
            (below_rule, ([], ``turned_f 1 = turned_l (turned_l h) 1``)),
            (recursion_rule, ([``turned_f 0 = 0``], ``turned_f 1 = 0``))]))
    tactics
end

(* Where a condition holds whatever its variable is, the rewrite is made
   if simplification takes the variable out of the result. *)
local
  val unnamed_f_def =
    new_definition ("unnamed_f_def", ``unnamed_f (n : num) = 0n``)
  val unnamed_h_def =
    new_definition ("unnamed_h_def", ``unnamed_h (n : num) = 0n``)
  val unnamed_l_def =
    new_definition ("unnamed_l_def",
      ``unnamed_l (g : num -> num) (n : num) = 0n``)
  val prove_from =
    fn statement =>
      Tactical.prove
        (statement,
         Rewrite.REWRITE_TAC [unnamed_f_def, unnamed_h_def, unnamed_l_def])
  val below_rule =
    prove_from
      ``!n g. (!m. m < n ==> (unnamed_f m = g m)) ==>
              (unnamed_f n = unnamed_l g n)``
  val result_rule = prove_from ``!g n. unnamed_l g n = unnamed_h n``
in
val _ =
  check
    ("a witnessed rewrite is made where its variable does not stay",
     fn () =>
       List.all
         (valid_closes (clasimpLib.CLARSIMP_TAC [below_rule, result_rule]))
         [([], ``unnamed_f 0 = unnamed_h 0``),
          ([``n < 1``], ``unnamed_f n = unnamed_h n``),
          ([``(P : num -> bool) (unnamed_h 0)``], ``P (unnamed_f 0) : bool``)])
end

(* Naming three variables from ten members, under a further condition
   nothing discharges, is a search over the members, not a proof
   attempt for each of the thousand namings: the call comes back within
   its budget, failing on the goal it leaves as it was. *)
local
  val witnessed_h_def =
    new_definition ("witnessed_h_def", ``witnessed_h (A : num set) = 0n``)
  val witnessed_k_def =
    new_definition ("witnessed_k_def",
      ``witnessed_k (x : num) (y : num) (z : num) = 0n``)
  val witnessed_r_def =
    new_definition ("witnessed_r_def",
      ``witnessed_r (x : num) (y : num) (z : num) = (x = y + z)``)
  val witnessed_rule =
    Tactical.prove
      (``!A x y z. x IN A /\ y IN A /\ z IN A /\ witnessed_r x y z ==>
                   witnessed_h A = witnessed_k x y z``,
       Rewrite.REWRITE_TAC [witnessed_h_def, witnessed_k_def])
  val members =
    List.tabulate (10, fn i =>
      pred_setSyntax.mk_in
        (mk_var ("m" ^ Int.toString i, ``:num``), ``B : num set``))
in
val _ =
  check
    ("naming several witnesses comes back within budget",
     fn () =>
       case outcome (clasimpLib.CLARSIMP_TAC [witnessed_rule])
              (members, ``(P : num -> bool) (witnessed_h B)``) of
           Fails (_, "CHANGED_TAC", _) => true
         | _ => false)
end

(* The witness search on side conditions, through CLARSIMP_TAC: a rule
   whose condition is existential is discharged by naming the witness
   from an assumption, which charges candidates; an eta-short
   existential, a plain condition and one under a disjunction are not
   matched against the assumptions. *)
local
  val witness_k_def =
    new_definition ("witness_k_def", ``witness_k (x : bool) = T``)
  val _ = new_constant ("witness_c", ``:bool``)
  val _ = new_constant ("witness_sp", ``:num -> bool``)
  val _ = new_constant ("witness_sq", ``:num -> bool``)
  val _ = new_constant ("witness_sr", ``:bool``)
  val _ = new_constant ("witness_sb", ``:bool``)
  fun rule condition =
    Tactical.prove
      (boolSyntax.mk_imp (condition, ``witness_k witness_c``),
       Rewrite.REWRITE_TAC [witness_k_def])
  val target = ``witness_k witness_c``
  fun budget candidates =
    searchBudget.create
      {candidates = candidates, applications = NONE, normalization = NONE}
in
val _ =
  check
    ("eta-short applications alone do not trigger witness matching",
     fn () =>
       let
         val assumptions =
           [``witness_sp 3 /\ witness_sq 4``]
         val opened =
           [``witness_sq 4``, ``witness_sp 3``]
       in
         (* As a rewrite only, the eta-short rule is not discharged.
            Cited plainly it is a premise as well, which closes the
            goal. *)
         leaves [(opened, target)]
           (clasimpLib.CLARSIMP_TAC
              [clasetLib.Simp (rule ``($? witness_sp) /\
                                      ($? witness_sq)``)])
           (assumptions, target) andalso
         closes
           (clasimpLib.CLARSIMP_TAC
              [rule ``($? witness_sp) /\
                      ($? witness_sq)``])
           (assumptions, target) andalso
         closes
           (clasimpLib.CLARSIMP_TAC
              [rule ``(?n. witness_sp n) /\
                      (?n. witness_sq n)``])
           (assumptions, target)
       end)

(* Isabelle's auto, force and fastforce prove this goal [using] the
   rule: the inserted implication is taken apart, and its premise proved
   from the assumptions.  A destruction rule alone needs an assumption
   [($? witness_sp) /\ ($? witness_sq)], which the goal never has. *)
val _ =
  check
    ("a searching call proves an implication's premise as Isabelle's using",
     fn () =>
       let
         val eta = rule ``($? witness_sp) /\ ($? witness_sq)``
       in
         List.all
           (fn tactic =>
              closes (tactic [eta])
                ([``witness_sp 3 /\ witness_sq 4``], target))
           [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
            clasimpLib.FASTFORCE_TAC]
       end)

(* [idle] is a rewrite whose condition names its variable.  Its inserted
   copy meets that condition, and [MAP f [] = []] undoes the rewrite. *)
val _ =
  check
    ("a call ends that inserts a theorem whose rewrite is undone",
     fn () =>
       let
         val eta = rule ``($? witness_sp) /\ ($? witness_sq)``
         val idle =
           Tactical.prove
             (``!f:num -> num. ONE_ONE f ==> ([] = MAP f [])``,
              Rewrite.REWRITE_TAC [listTheory.MAP])
       in
         List.all
           (fn tactic =>
              closes (tactic [eta, idle])
                ([``witness_sp 3 /\ witness_sq 4``], target))
           [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
            clasimpLib.FASTFORCE_TAC]
       end)

(* The conditions of [chain] name the variables of its right-hand side.
   The call needs the rewrite and, for the other conjunct, a reading that
   inserts the cited theorems. *)
val _ =
  check
    ("a call that inserts a theorem still rewrites with it",
     fn () =>
       let
         val _ = new_constant ("witness_sl", ``:num -> num -> bool``)
         val _ = new_constant ("witness_sx", ``:num -> bool``)
         val source_def =
           new_definition ("witness_sf_def", ``witness_sf (x : num) = 0``)
         val result_def =
           new_definition
             ("witness_sg_def", ``witness_sg (y : num) (z : num) = 0``)
         val eta = rule ``($? witness_sp) /\ ($? witness_sq)``
         val chain =
           Tactical.prove
             (``!x y z.
                  witness_sl x y /\ witness_sl y z ==>
                  (witness_sf x = witness_sg y z)``,
              Rewrite.REWRITE_TAC [source_def, result_def])
         val goal =
           ([``witness_sl a b``, ``witness_sl b c``,
             ``witness_sp 3 /\ witness_sq 4``,
             ``witness_sx (witness_sg b c)``],
            boolSyntax.mk_conj (``witness_sx (witness_sf a)``, target))
       in
         List.all (fn tactic => closes (tactic [eta, chain]) goal)
           [clasimpLib.AUTO_TAC, clasimpLib.FASTFORCE_TAC,
            clasimpLib.SLOWSIMP_TAC]
       end)

(* The simplification of the goal with an inserted induction theorem need
   not end either.  The user has not asked for it, so it has a budget.
   With option_Induct each step of the search is dear for its size.  A
   call that spends the whole budget takes about two minutes under Moscow
   ML, so only one of these is run there. *)
val _ =
  check
    ("the searching calls fail with an induction theorem cited in vain",
     fn () =>
       let
         fun fails (tactic, theorem) =
           autoTestTimeout.apply
             (Time.fromSeconds
                (if Systeml.ML_SYSNAME = "mosml" then 600 else 60))
             (fn () =>
                (ignore
                   (tactic [theorem] ([], ``p ==> (q:bool)``)
                      (Context.snapshot ()));
                 false)
                handle HOL_ERR _ => true) ()
           handle autoTestTimeout.TIMEOUT _ => false
       in
         List.all fails
           ([(clasimpLib.FORCE_TAC, relationTheory.TC_STRONG_INDUCT),
             (clasimpLib.FASTFORCE_TAC, relationTheory.TC_STRONG_INDUCT),
             (clasimpLib.FORCE_TAC, optionTheory.option_Induct),
             (clasimpLib.BESTSIMP_TAC, optionTheory.option_Induct)] @
            (if Systeml.ML_SYSNAME = "mosml" then []
             else
               [(clasimpLib.SLOWSIMP_TAC, relationTheory.TC_STRONG_INDUCT),
                (clasimpLib.BESTSIMP_TAC, relationTheory.TC_STRONG_INDUCT),
                (clasimpLib.FASTFORCE_TAC, optionTheory.option_Induct),
                (clasimpLib.SLOWSIMP_TAC, optionTheory.option_Induct)]))
       end)

val _ =
  check
    ("a condition under a disjunction is discharged from assumptions only",
     fn () =>
       let
         val opaque =
           rule ``witness_sb \/ ((?n. witness_sp n) /\ witness_sr)``
       in
         not (closes (clasimpLib.CLARSIMP_TAC [opaque]) ([], target)) andalso
         closes (clasimpLib.CLARSIMP_TAC [opaque])
           ([``witness_sp 2``, ``witness_sr``], target)
       end)

val _ =
  check
    ("witness matching charges candidates inside one condition",
     fn () =>
       let
         val existential = rule ``?n. witness_sp n``
         val goal = ([``witness_sp 3``], target)
         val used = budget NONE
       in
         closes (clasimpLib.CLARSIMP_TAC_BUDGETED used [existential]) goal
         andalso #candidates (searchBudget.usage used) > 0 andalso
         (case outcome
                 (clasimpLib.CLARSIMP_TAC_BUDGETED (budget (SOME 0))
                    [existential]) goal of
              Cutoff (searchBudget.Candidate, usage) =>
                #candidates usage = 0
            | _ => false)
       end)

val _ =
  check
    ("witness matching leaves plain conditions to the simplifier",
     fn () =>
       let val goal = ([``witness_sp 3``], target)
       in
         (* The goal stays as it was, which CLARSIMP reports. *)
         case outcome (clasimpLib.CLARSIMP_TAC [rule ``witness_sp 4``]) goal
         of
             Fails (_, "CHANGED_TAC", _) => true
           | _ => false
       end)
end

(* A plain conditional citation must remain available to the safe
   simplifier even if unsafe search also compiles a rule view of it. *)
val invocation_q_def =
  new_definition
    ("invocation_q_def", ``invocation_q (x:'a) <=> T``)
val invocation_implication =
  Tactical.prove
    (``!x:'a. invocation_p x ==> invocation_q x``,
     Rewrite.REWRITE_TAC [invocation_q_def])
val invocation_goal =
  ([``invocation_p (a:'a):bool``], ``invocation_q (a:'a)``)
fun invocation_closes tactic =
  null (residual tactic invocation_goal) handle HOL_ERR _ => false

val _ =
  check
    ("CLARSIMP_TAC uses a directly supplied conditional fact",
     fn () =>
       invocation_closes
         (Tactical.THEN
           (Tactic.ASSUME_TAC invocation_implication,
            clasimpLib.CLARSIMP_TAC [])) andalso
       invocation_closes
         (clasimpLib.CLARSIMP_TAC [invocation_implication]))

val _ =
  check
    ("the conditional citation does not add unsafe CLARSIMP search",
     fn () =>
       (* The goal stays as it was, which CLARSIMP reports. *)
       case outcome (clasimpLib.CLARSIMP_TAC [invocation_implication])
              ([], ``invocation_q (a:'a)``) of
           Fails (_, "CHANGED_TAC", _) => true
         | _ => false)

val _ =
  check
    ("AUTO_DEPTH_TAC simplifies with a supplied conditional fact",
     fn () =>
       invocation_closes
         (clasimpLib.AUTO_DEPTH_TAC {blast = 0, depth = 0}
            [invocation_implication]))

(* The first cited rewrite exposes the bool-typed application of the
   second.  The initial target has no application of invocation_id, so
   an initial-goal-only literal specialization cannot supply that view. *)
val invocation_id_def =
  new_definition ("invocation_id_def", ``invocation_id (x:'a) = x``)
val invocation_bridge_def =
  new_definition
    ("invocation_bridge_def",
     ``invocation_bridge (n:num) = invocation_id T``)
val invocation_id_fact =
  Tactical.prove
    (``!x:'a. invocation_id x = x``,
     Rewrite.REWRITE_TAC [invocation_id_def])
val invocation_bridge_fact =
  Tactical.prove
    (``!n:num. invocation_bridge n = invocation_id T``,
     Rewrite.REWRITE_TAC [invocation_bridge_def])

val _ =
  check
    ("CLARSIMP_TAC uses a fact after another fact exposes its type",
     fn () =>
       let
         val goal = ([], ``invocation_bridge 0 = T``)
         fun closes facts =
           valid_closes (clasimpLib.CLARSIMP_TAC facts) goal
             handle HOL_ERR _ => false
       in
         not (closes [invocation_bridge_fact]) andalso
         not (closes [invocation_id_fact]) andalso
         closes [invocation_bridge_fact, invocation_id_fact]
       end)

val _ =
  check
    ("AUTO simplification uses a fact at a type exposed by another",
     fn () =>
       let
         val goal = ([], ``invocation_bridge 0 = T``)
         fun closes facts =
           valid_closes
             (clasimpLib.AUTO_DEPTH_TAC {blast = 0, depth = 0} facts)
             goal
             handle HOL_ERR _ => false
       in
         not (closes [invocation_bridge_fact]) andalso
         not (closes [invocation_id_fact]) andalso
         closes [invocation_bridge_fact, invocation_id_fact]
       end)

val _ =
  check
    ("clasimpset fixes conditional-rewrite depth at forty",
     fn () =>
       #cond_depth
         (simpLib.traverseconfig_for_ss (clasimpLib.clasimp_ss ())) =
       SOME 40)

val _ =
  check
    ("clasimpset carries the splitter",
     fn () =>
       let
         val original =
           ``P (if clasimp_split_b then clasimp_split_x:'a
               else clasimp_split_y) : bool``
       in
         case residual
           (simpLib.SIMP_TAC (clasimpLib.clasimp_ss ()) [])
           ([], original) of
             [([], result)] =>
               not (aconv result original) andalso
               not (can (find_term boolSyntax.is_cond) result)
           | _ => false
       end)

val derived_base_identity = clasimpLib.clasimp_ss ()
val derived_lhs = ``clasimp_derived_lhs:'a``
val derived_rhs = ``clasimp_derived_rhs:'a``
val derived_rule = ASSUME (boolSyntax.mk_eq (derived_lhs, derived_rhs))
val derived_before =
  Conv.QCONV
    (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) []) derived_lhs

(* The extra rewrite is scoped to this one probe: the tests below run
   against the ambient simpsets, and a rewrite with a live hypothesis left
   in srw_ss would make an unrelated one fail for an unrelated reason. *)
val derived_after =
  BasicProvers.with_simpset_updates
    (fn ss =>
      simpLib.++
        (ss, simpLib.named_rewrites "clasimp-selftest-derived"
               [derived_rule]))
    (fn () =>
      Conv.QCONV
        (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) []) derived_lhs)
    ()

val derived_restored =
  Conv.QCONV
    (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) []) derived_lhs

(* More other simpsets than the derivation memos hold entries. *)
val _ =
  List.app
    (fn index =>
      BasicProvers.with_simpset_updates
        (fn ss =>
          simpLib.++
            (ss,
             simpLib.named_rewrites
               ("clasimp-selftest-other-" ^ Int.toString index)
               [derived_rule]))
        (fn () => ignore (clasimpLib.clasimp_ss ()))
        ())
    (List.tabulate (5, fn index => index))

val _ =
  check
    ("restoring a context restores the exact clasimpset",
     fn () =>
       Portable.pointer_eq
         (derived_base_identity, clasimpLib.clasimp_ss ()))

val _ =
  check
    ("clasimpset cache recomputes around a simpset update",
     fn () =>
       aconv (snd (boolSyntax.dest_eq (concl derived_before)))
         derived_lhs andalso
       aconv (snd (boolSyntax.dest_eq (concl derived_after)))
         derived_rhs andalso
       aconv (snd (boolSyntax.dest_eq (concl derived_restored)))
         derived_lhs)

(* A recursive equation whose right-hand side is a conditional is the
   ordinary way to state an interval or an iteration.  Under HOL4's
   COND_CONG the simplifier enters the then-branch with the test
   assumed, and the test is exactly what licenses the next unfolding, so
   the rewriting never stops.  The weak congruence this layer installs
   simplifies the test alone, so one unfolding is the normal form: the
   expected right-hand side below still carries the recursive call.  The
   budget is what keeps a regression a failure rather than a hang. *)
val recursion =
  ASSUME
    ``!item.
        clasimp_iterate item =
          if clasimp_test item then clasimp_iterate (clasimp_step item)
          else clasimp_base``

val recursion_step = Drule.SPEC_ALL recursion

val recursion_unfolded =
  Lib.total
    (autoTestTimeout.apply (Time.fromSeconds 30)
       (Conv.QCONV
          (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [recursion])))
    (boolSyntax.lhs (concl recursion_step))

val _ =
  check
    ("a conditional recursion unfolds once, not forever",
     fn () =>
       case recursion_unfolded of
           NONE => false
         | SOME theorem =>
             aconv (boolSyntax.rhs (concl theorem))
               (boolSyntax.rhs (concl recursion_step)))

(* And it reports an absent CONG fragment rather than replacing nothing:
   a simpset that kept the strong congruence under the weakened name
   would unfold forever again, silently. *)
val _ =
  check
    ("weakening reports a simpset with no conditional congruence",
     fn () =>
       (ignore (clasimpLib.weaken_cond_congruence simpLib.empty_ss);
        false)
       handle HOL_ERR error =>
                Feedback.top_function_of error = "weaken_cond_congruence"
            | Conv.UNCHANGED => false)

(* The core takes srw_ss's CONG fragment out and puts the weak
   congruence in its place, but it does not exclude the name: a CONG
   fragment added afterwards is a request for the strong congruence, and
   the then-branch is simplified with the test assumed again. *)
val _ =
  check
    ("a CONG fragment added to clasimp_ss is honoured",
     fn () =>
       let
         val conditional = ``if cong_p then cong_p /\ cong_q else cong_r``
         fun result ss =
           boolSyntax.rhs
             (Thm.concl (Conv.QCONV (simpLib.SIMP_CONV ss []) conditional))
       in
         aconv (result (simpLib.++ (clasimpLib.clasimp_ss (),
                                    boolSimps.CONG_ss)))
           ``if cong_p then cong_q else cong_r : bool`` andalso
         not (aconv (result (clasimpLib.clasimp_ss ()))
                ``if cong_p then cong_q else cong_r : bool``)
       end)

val mutual_goal =
  ([``P (a:'a) : bool``, ``a:'a = b``], ``mutual_q:bool``)
val mutual_expected =
  [([``P (b:'a) : bool``, ``a:'a = b``], ``mutual_q:bool``)]

val _ =
  check
    ("asm_full_simp uses later assumptions mutually",
     fn () =>
       same_goals
         (residual
            (clasimpLib.asm_full_simp boolSimps.bool_ss [])
            mutual_goal)
         mutual_expected)

val chain_goal =
  ([``(f:'a -> 'b) x = g x``, ``(g:'a -> 'b) x = z``,
    ``R ((f:'a -> 'b) x) : bool``], ``chain_s:bool``)
val chain_expected =
  [([``(f:'a -> 'b) x = z``, ``(g:'a -> 'b) x = z``,
     ``R (z:'b) : bool``], ``chain_s:bool``)]

val _ =
  check
    ("asm_full_simp closes a three-assumption mutual chain",
     fn () =>
       same_goals
         (residual
            (clasimpLib.asm_full_simp boolSimps.bool_ss [])
            chain_goal)
         chain_expected)

(* A source result states its premises as the antecedents of its
   conclusion, and mut_impc is mutual over exactly those.  Here the
   first antecedent is the one [LENGTH_TAKE] applies to and the second
   is its side condition, so the implication congruence -- which offers
   an antecedent only the ones before it -- leaves the goal standing. *)
val antecedent_goal =
  ([] : term list,
   ``LENGTH (TAKE n (l:'a list)) = k ==> n <= LENGTH l ==> n = k``)

val _ =
  check
    ("asm_full_simp simplifies an antecedent with the ones after it",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
         antecedent_goal)

val _ =
  check
    ("the ambient simplifier alone leaves that goal standing",
     fn () =>
       same_goals
         (residual
            (Tactical.TRY
               (simpLib.FULL_SIMP_TAC (clasimpLib.clasimp_ss ()) []))
            antecedent_goal)
         [antecedent_goal])

(* Isabelle simplifies the body of a bounded existential with its bound
   in context, [bex_cong_simp] being a default congruence there.  HOL4
   spells a bounded existential unfolded, so the fragment that carries
   the bound in is the congruence over the conjunction it unfolds to;
   with the fragment gone nothing offers the body its bound and the
   equivalence stands. *)
val bounded_goal =
  ([``!b:'a. MEM b zs ==> (p b <=> q b)``],
   ``(?e:'a. MEM e zs /\ p e) <=> (?e:'a. MEM e zs /\ q e)``)

val _ =
  check
    ("asm_full_simp simplifies a bounded body with its bound in context",
     fn () =>
       valid_closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
         bounded_goal)

val _ =
  check
    ("without the congruence fragment that equivalence stands",
     fn () =>
       same_goals
         (residual
            (Tactical.TRY
               (clasimpLib.asm_full_simp
                  (simpLib.remove_ssfrags ["CONGWEAK"]
                     (clasimpLib.clasimp_ss ())) []))
            bounded_goal)
         [bounded_goal])

(* The congruence leaves the membership of a bounded existential
   standing, and once no rule stated of the quantifier has taken it, it
   is rewritten all the same.  Left as the congruence found it, this
   goal would be unchanged.  So it is too in a simpset that takes only
   the congruences from this layer, as aesop's does. *)
val _ =
  app
    (fn (name, simpset) =>
       check
         ("the bound of a bounded existential is still rewritten" ^ name,
          fn () =>
            aconv
              (boolSyntax.rhs
                 (Thm.concl
                    (simpLib.SIMP_CONV (simpset ()) []
                       ``?w:'a. MEM w (v::vs) /\ bounded_c w``)))
              ``?w:'a. ((w = v) \/ MEM w vs) /\ bounded_c (w:'a)``))
    [("", clasimpLib.clasimp_ss),
     (" with the congruences alone",
      clasimpLib.weaken_cond_congruence o BasicProvers.srw_ss)]

(* A rule stated of a bounded existential meets it before its membership
   is rewritten, as Isabelle's [bex_simps] meet [Bex]: with the
   membership rewritten first, [bounded_bex] would no longer match and
   the equivalence would stand. *)
val _ =
  check
    ("a rule stated of a bounded existential precedes its membership's",
     fn () =>
       let
         val bounded_bex =
           ASSUME ``!P s. (?x:'a. x IN bounded_set s /\ P x) <=>
                          bounded_ex (s:'b) P``
         val membership =
           ASSUME ``!x:'a s:'b. x IN bounded_set s <=> bounded_mem x s``
         val (goals, _) =
           clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
             [bounded_bex, membership]
             ([], ``(?x:'a. x IN bounded_set (s:'b) /\ bounded_p x) <=>
                    bounded_ex s bounded_p``)
             (Context.snapshot ())
       in
         null goals
       end)

(* A variable an existential one level in defines is substituted: the
   membership expansions -- [MEM x (MAP g ps)], [x IN IMAGE f s] -- state
   the defining equation under a quantifier of their own, where the
   unwinding of the outer quantifier does not reach it. *)
val _ =
  check
    ("a variable defined under a nested existential is substituted",
     fn () =>
       aconv
         (boolSyntax.rhs
            (Thm.concl
               (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) []
                  ``?x:'b. (?y:'a. unwound_q y /\ x = unwound_f y) /\
                           unwound_p x``)))
         ``?y:'a. unwound_q y /\ unwound_p (unwound_f y : 'b)``)

(* The conjuncts keep their places meanwhile.  [m < n] also meets the
   assumption [SUC a < n], so the search, which takes them in their order,
   finds the witness only if [p (SUC m)] comes first, as it is stated. *)
val _ =
  let
    val sets =
      [``{x + 1 | x < n}``, ``{x + 2 | x < n}``, ``IMAGE SUC (count n)``]
    fun goals set =
      map (fn conclusion =>
            ([``?x. x IN ^set /\ (stated_p x /\ x < n)``], conclusion))
        [``?x. (stated_p x /\ x < n) /\ x IN ^set``,
         ``?x. stated_p x /\ x IN ^set /\ x < n``]
    val stated = List.concat (map goals sets)
  in
    List.app
      (fn (name, tactic) =>
        check
          (name ^ " meets the conjuncts of a set's elements as stated",
           fn () => List.all (closes (tactic [])) stated))
      [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC)]
  end

(* A variable the goal applies is a predicate, whose set is Isabelle's
   [Collect P]: a membership in it is its application, as
   [mem_Collect_eq] reads it, so a set written [\y. P y] or [{y | P y}]
   on one side and [P] on the other is one set, under simp as under
   clarsimp. *)
val _ =
  check
    ("two spellings of a predicate's set meet",
     fn () =>
       let
         fun proved tactic goal = null (residual tactic ([], goal))
         val memberships =
           [``x IN IMAGE (f:'a -> 'b) (\y. P y) ==> x IN IMAGE f P``,
            ``x IN IMAGE (f:'a -> 'b) P ==> x IN IMAGE f (\y. P y)``]
         val builders =
           [``IMAGE (f:'a -> 'b) {y | P y} = IMAGE f P``,
            ``(s:'a set) INTER {y | P y} = s INTER P``]
       in
         List.all
           (proved (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) []))
           ([``x IN IMAGE (f:'a -> 'b) (\y. P y) <=> ?y. x = f y /\ P y``,
             ``(x:'a) IN s INTER (\y. P y) <=> x IN s /\ P x``,
             ``IMAGE (f:'a -> 'b) (\y. P y) = IMAGE f P``,
             ``(s:'a set) INTER (\y. P y) = s INTER P``,
             ``FINITE (IMAGE (f:'a -> 'b) (\y. P y)) ==>
               FINITE (IMAGE f P)``,
             ``CARD ((s:'a set) INTER (\y. P y)) = CARD (s INTER P)``] @
            memberships @ builders) andalso
         List.all (proved (clasimpLib.CLARSIMP_TAC []))
           (memberships @ builders)
       end)

(* The reading changes what the simplifier changes and no more: a goal
   simplified without the reading's fragment keeps its memberships. *)
val _ =
  check
    ("a predicate's membership is read only where simp reads it",
     fn () =>
       let
         val goal = ([``(x:'a) IN P``], ``P (y:'a) /\ y IN P \/ Q \/ F``)
         fun simplified arguments =
           residual
             (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) arguments)
             goal
         fun is (assumption, conclusion) [(assumptions, result)] =
               aconv result conclusion andalso
               boolSyntax.tmem assumption assumptions
           | is _ _ = false
       in
         is (``(P:'a -> bool) x``, ``P (y:'a) \/ Q``) (simplified []) andalso
         is (``(x:'a) IN P``, ``P (y:'a) /\ y IN P \/ Q``)
           (simplified [markerLib.ExclSF "PREDICATE_MEMBERSHIP"])
       end)

(* A supplied rule stating a membership in a predicate rewrites the
   membership before the simplifier reads it. *)
val _ =
  check
    ("a supplied rule meets a predicate's membership before its reading",
     fn () =>
       let
         val rule = ASSUME ``!x:'a. x IN P <=> R x``
         fun proved goal =
           case clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [rule]
                  ([], goal) (Context.snapshot ()) of
               ([], validation) =>
                 let val theorem = validation []
                 in
                   aconv (concl theorem) goal andalso
                   List.all (aconv (concl rule)) (hyp theorem)
                 end
             | _ => false
       in
         proved ``(a:'a) IN P ==> P b ==> R a`` andalso
         proved ``P (b:'a) ==> ((a:'a) IN P <=> R a)``
       end)

(* A rule may meet a membership in a predicate only once the simplifier
   has rewritten its element or its set, or matched it higher-order:
   the membership is read no earlier, as Isabelle's simplifier reads
   mem_Collect_eq bottom-up.  And a rule stating a builder or a
   membership below the top of its left-hand side meets the goal's
   reading of it, and a condition stating a membership is discharged by
   the assumption read from it, as Isabelle keeps [Collect Q] for its
   rules and discharges [a : P] by that assumption. *)
local
  val _ = new_constant ("mrf", ``:num -> num``)
  val _ = new_constant ("mrg", ``:num -> num``)
  val _ = new_constant ("mrR", ``:num -> bool``)
  val _ = new_constant ("mrS", ``:num -> bool``)
  val _ = new_constant ("mrh", ``:(num -> num) -> num``)
  val _ = new_constant ("mrk", ``:num -> num``)
  val _ = new_constant ("mrc", ``:(num -> bool) -> num``)
  val element = ASSUME ``!x. mrf x = mrg x``
  val element_rule = ASSUME ``!y. mrg y IN P <=> mrR y``
  val set = ASSUME ``P = mrS``
  val set_rule = ASSUME ``!y. y IN mrS <=> mrR y``
  val higher_order = ASSUME ``!f. mrh (\x. mrk (f x)) IN P <=> mrR 0``
  val rewritten_first =
    [([element, element_rule], ``P (b:num) ==> mrf a IN P ==> mrR a``),
     ([set, set_rule], ``P (b:num) ==> a IN P ==> mrR a``),
     ([higher_order],
      ``P (b:num) ==> mrh (\y. mrk (mrf (mrg y))) IN P ==> mrR 0``)]
  val counted = ASSUME ``!P:num -> bool. CARD {y | P y} = 7``
  val imaged = ASSUME ``!P:num -> bool. IMAGE mrf {y | P y} = {0}``
  val below = ASSUME ``!P:num -> bool. mrc {y | y IN P /\ mrR y} = 7``
  val fixed_below = ASSUME ``mrc {y | y IN P /\ mrR y} = 7``
  val conditional = ASSUME ``!P (y:num). y IN P ==> (mrf y = 0)``
  val read_in_rules =
    [([counted], ``CARD {y:num | Q y} = 7``),
     ([counted], ``(Q:num -> bool) a ==> (CARD {y | Q y} = 7)``),
     ([imaged], ``IMAGE mrf {y:num | Q y} = {0}``),
     ([below], ``(Q:num -> bool) a ==> (mrc {y | y IN Q /\ mrR y} = 7)``),
     ([fixed_below], ``P (a:num) ==> (mrc {y | y IN P /\ mrR y} = 7)``),
     ([conditional], ``P (b:num) ==> a IN P ==> (mrf a = 0)``)]
  fun proved tactic (rules, goal) =
    (case tactic rules ([], goal) (Context.snapshot ()) of
         ([], validation) =>
           let val theorem = validation []
           in
             aconv (concl theorem) goal andalso
             List.all (fn h => List.exists (aconv h o concl) rules)
               (hyp theorem)
           end
       | _ => false)
    handle HOL_ERR _ => false
  fun all_proved tactics cases () =
    List.all (fn tactic => List.all (proved tactic) cases) tactics
in
val _ =
  check
    ("a predicate's membership is read after the rewrites that reach it",
     all_proved [clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC]
       rewritten_first)
val _ =
  check
    ("a rule meets a predicate's set below its top and in its condition",
     all_proved
       [clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
        clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())]
       read_in_rules)
end

val subset_rule =
  Tactical.prove
    (``!y:num. y IN P /\ P SUBSET Q ==> y IN Q``,
     Tactical.EVERY
       [Rewrite.REWRITE_TAC [SUBSET_DEF],
        Tactical.REPEAT Tactic.STRIP_TAC,
        Tactical.FIRST_ASSUM Tactic.MATCH_MP_TAC,
        Tactical.FIRST_ASSUM Tactic.ACCEPT_TAC])

(* A plain theorem the call inserts proves a goal as a premise, as
   Isabelle's [using] makes it, where its rewrite, which takes the
   inserted copy away, leaves the goal open.  Here the premise, read as
   [!y. P y /\ ... ==> Q y], is what proves [Q a]; the rewrite of its
   [y IN Q] meets no [Q a]. *)
val _ =
  check
    ("a theorem the call inserts proves the goal as a premise",
     fn () =>
     let
       fun proved tactic goal =
         null (residual (tactic [subset_rule]) ([], goal))
         handle HOL_ERR _ => false
     in
       List.all
         (fn tactic =>
            proved tactic
              ``P SUBSET Q ==> P (b:num) ==> a IN P ==> Q a`` andalso
            proved tactic ``P SUBSET Q ==> a IN P ==> (Q:num -> bool) a``)
         [clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC,
          clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC]
     end)

(* Not corpus entries.  The rule's premise [a IN ?P] closes against the
   assumption [a IN P], binding [?P], and the sibling [P SUBSET R] then
   fails.  Applied to that premise again, the rule leaves [?P SUBSET R] to
   solve at another value.  No step of FAST meets that goal at any value,
   so the calls fail.  FASTFORCE may go on for ever, as the simplifier
   proves the goal at some values.  Both find a proof the rule has.
   Isabelle2025-2's fast and fastforce run past 10 seconds on the first
   goal; on the second its fast fails at once, as [R a] is no membership
   there, and its fastforce, given the fact, runs past 10 seconds. *)
val _ =
  check
    ("a rule that recurs on its premise: FAST fails, proofs are found",
     fn () =>
       let
         fun ends_with expected tactic conclusion =
           (autoTestTimeout.apply (Time.fromSeconds 10)
              (fn () =>
                 SOME (null (#1 (test_valid tactic ([], conclusion))))
                 handle HOL_ERR _ => NONE) () = expected)
           handle autoTestTimeout.TIMEOUT _ => false
         val fast = classicalLib.FAST_TAC [clasetLib.Intro subset_rule]
       in
         List.all (ends_with NONE fast)
           [``P SUBSET Q ==> a IN P ==> (a:num) IN R``,
            ``P SUBSET Q ==> a IN P ==> (R:num -> bool) a``] andalso
         List.all
           (fn tactic =>
              List.all (ends_with (SOME true) tactic)
                [``P SUBSET Q ==> Q SUBSET R ==> a IN P ==> (a:num) IN R``,
                 ``P SUBSET Q ==> Q SUBSET R ==> a IN P ==>
                   (R:num -> bool) a``])
           [fast, clasimpLib.FASTFORCE_TAC [subset_rule]]
       end)

(* An existential conclusion whose witness an assumption names is
   closed, what the assumptions do not state proved at that witness;
   Isabelle's clarsimp leaves such a goal for an unsafe step.  One no
   assumption names the witness of stays. *)
val _ =
  check
    ("clarsimp closes an existential an assumption names the witness of",
     fn () =>
     let
       fun proved goal =
         null (residual (clasimpLib.CLARSIMP_TAC []) goal)
         handle HOL_ERR _ => false
     in
       proved
         ([``MEM (a:'a) l``], ``?x. (f:'a -> 'b) a = f x /\ MEM x l``)
       andalso
       proved
         ([``MEM (a:'a) l``, ``(Q:'a -> bool) a``],
          ``?x. MEM x l /\ (f:'a -> 'b) a = f x /\ Q x``)
       andalso
       not (proved
              ([``MEM (a:'a) l``],
               ``?x. (f:'a -> 'b) a = f x /\ MEM x m``))
     end)

(* Conditions that name the same witnesses have to agree on them.  Here 20
   assumptions meet each of the first four conditions, and one value meets
   the others too: to try the combinations in turn takes the whole
   allowance. *)
val _ =
  check
    ("clarsimp finds the witnesses that many assumptions leave open",
     fn () =>
       valid_closes (clasimpLib.CLARSIMP_TAC [])
         (List.tabulate
            (20, fn i =>
                   ``meets_r (k : num) ^(numSyntax.term_of_int i) : bool``) @
          [``meets_r 19 19 : bool``],
          ``?a b c d. meets_r k a /\ meets_r k b /\ meets_r k c /\
                      meets_r k d /\ meets_r a b /\ meets_r b c /\
                      meets_r c d /\ meets_r d (a : num)``))

(* The witness search matches the existential's witnesses only: once a
   context theorem names one by a variable of the context, a later
   condition does not instantiate that variable.  Here the first
   theorem, [Rcw n0 n0], names [x0] and [x1] both by [n0], [Qcw x1] then
   meets no [Qcw n0], and [Rcw n0 n1] names the witnesses instead, in
   CLARSIMP's step and in the subgoaler alike. *)
local
  val _ = new_constant ("Rcw", ``:num -> num -> bool``)
  val _ = new_constant ("Qcw", ``:num -> bool``)
  val fcw_def =
    new_definition
      ("fcw_def", ``fcw x = if ?y. Rcw x y /\ Qcw y then 0 else 1``)
  val rule =
    Tactical.prove
      (``!x y. Rcw x y /\ Qcw y ==> (fcw x = 0)``,
       Tactical.THEN (bossLib.rw [fcw_def], bossLib.METIS_TAC []))
in
val _ =
  check
    ("the witness search does not instantiate the context's variables",
     fn () =>
       closes (clasimpLib.CLARSIMP_TAC [])
         ([``Rcw n0 n0``, ``Rcw n0 n1``, ``Qcw n1``],
          ``?x0 x1. Rcw x0 x1 /\ Qcw x1``) andalso
       closes
         (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [rule])
         ([``Rcw a n0``, ``Rcw a n1``, ``Qcw n1``], ``fcw a = 0``))
end

(* CLARSIMP's witness step adds to what CLARSIMP leaves, and one that
   finds no witness leaves it: a chain of conditions, each met by many
   assumptions, whose last none meets, is left as it was simplified
   rather than searched until the budget is spent. *)
val _ =
  check
    ("clarsimp leaves an existential no assumption chain names",
     fn () =>
     let
       fun numeral i = numSyntax.term_of_int i
       fun witness i = mk_var ("x" ^ Int.toString i, numSyntax.num)
       val edge = mk_var ("Rn", ``:num -> num -> bool``)
       val last = mk_var ("Qn", ``:num -> bool``)
       val (k, n) = (4, 5)
       val edges =
         List.concat
           (List.tabulate (k, fn i =>
              List.tabulate (k, fn j =>
                list_mk_comb (edge, [numeral i, numeral j]))))
       val body =
         boolSyntax.list_mk_conj
           (List.tabulate (n - 1, fn i =>
              list_mk_comb (edge, [witness i, witness (i + 1)])) @
            [mk_comb (last, witness (n - 1))])
       val goal =
         (edges @ [mk_comb (last, numeral 99), ``(Pz:bool) \/ Pz``],
          boolSyntax.list_mk_exists (List.tabulate (n, witness), body))
     in
       case outcome (clasimpLib.CLARSIMP_TAC []) goal of
           Leaves [_] => true
         | _ => false
     end)

(* Several assumptions name possible witnesses. Only the last one
   discharges the other conjunct, and only if the simplifier has the
   assumption in the goal, not just as a rewrite. *)
local
  val _ = new_constant ("names_w", ``:num -> num -> bool``)
  val holds_def =
    new_definition ("holds_w_def", ``holds_w (x:num) (y:num) <=> T``)
  val ss = clasimpLib.clasimp_ss ()
  val cs = clasetLib.the_claset ()
  fun variable name i = mk_var (name ^ Int.toString i, numSyntax.num)
  val others = List.tabulate
    (30, fn i => ``names_w ^(variable "a" i) ^(variable "b" i)``)
  val premise = ``names_w b 3``
  val target = ``holds_w 3 b``
  val conclusion = ``?x y. holds_w y x /\ names_w x y``
  fun goal n = (List.take (others,n) @ [premise],conclusion)
  fun prove term = Tactical.prove (term, Rewrite.REWRITE_TAC [holds_def])
  val fact = prove ``names_w b 3 ==> holds_w 3 b``
  fun solve again ({context_thms,recurse,...} : Traverse.simp_prover_ctxt) t =
    if aconv t target then
      Thm.MP fact (if again then Drule.EQT_ELIM (recurse premise)
                   else Lib.first (aconv premise o concl) context_thms)
    else raise mk_HOL_ERR "selftest" "solve" "another conclusion"
  fun solver again = simpLib.add_safe_solver
    {name="holds_w",solve=solve again} ss
  val looper = simpLib.add_looper
    ("holds_w", fn _ => fn (g as (asl,w)) =>
       if aconv target w andalso boolSyntax.tmem premise asl then
         Tactic.MATCH_MP_TAC fact g
       else Tactical.NO_TAC g) ss
  (* Rebuilding discharges the head assumption first. *)
  val whole = prove
    ``(names_w x 3 ==> r ==> s ==> t ==> holds_w 3 x) <=> T``
  val guarded = Tactical.prove
    (``(q = holds_w 3 b) ==> ((names_w b 3 ==> r ==> s ==> t ==> q) <=> T)``,
     Tactical.THEN (Tactic.DISCH_TAC, Rewrite.ASM_REWRITE_TAC [holds_def]))
  fun check_step (name,simpset,n) =
    check ("CLARSIMP checks a later witness with " ^ name,
           fn () => valid_closes (clasimpLib.CS_CLARSIMP_TAC cs simpset)
                      (goal n))
in
val _ = List.app check_step
  [("a safe solver reading the context",solver false,30),
   ("a safe solver simplifying a premise",solver true,3),
   ("a looper using the premise",looper,3),
   ("a whole implication rule",simpLib.++ (ss,simpLib.rewrites [whole]),3),
   ("a condition on the conclusion",
    simpLib.++ (ss,simpLib.rewrites [guarded]),3)]
val _ = check
  ("CLARSIMP leaves the existential when none of the witnesses works",
   fn () =>
     case outcome (clasimpLib.CS_CLARSIMP_TAC cs (solver false))
            (boolSyntax.T :: others,conclusion) of
         Leaves [(left,w)] =>
           aconv w conclusion andalso length left = length others andalso
           List.all (fn a => boolSyntax.tmem a left) others
       | _ => false)
end

(* A rule's statement read at a set the rule instantiates meets a term
   only where no other rewrite does.  IN_GSPEC_IFF does not read
   [1 IN ovr_s] as [ovr_s 1], which the rule about [x IN ovr_s] would
   then not meet, and a rule about [ovr_f {x | P x}] does not meet
   [ovr_f {1}] before [ovr_f]'s definition does.  Where nothing else
   meets the term it is read at any set: a variable the goal only uses
   as a set, the set a builder of memberships names, or a constant. *)
local
  val ovr_s_def = new_definition ("ovr_s_def", ``ovr_s (x:num) <=> x < 3``)
  val ovr_f_def =
    new_definition
      ("ovr_f_def", ``ovr_f (s:num -> bool) = if s = {} then 0 else 1``)
  val ovr_g_def =
    new_definition ("ovr_g_def", ``ovr_g (s:num -> bool) = ovr_f s``)
  val membership =
    Tactical.prove
      (``!x. x IN ovr_s <=> x < 3``,
       Rewrite.REWRITE_TAC [SPECIFICATION, ovr_s_def])
  val builder =
    Tactical.prove
      (``!P. ovr_f {x | P x} = ovr_g P``,
       Rewrite.REWRITE_TAC [ovr_g_def, GSPEC_ETA])
  val empty =
    Tactical.prove (``ovr_f {} = 0``, Rewrite.REWRITE_TAC [ovr_f_def])
  val ovr_h_def =
    new_definition ("ovr_h_def", ``ovr_h (s:num -> bool) = ovr_f s``)
  val renamed = Conv.GSYM ovr_h_def
  val ovr_small_def =
    new_definition
      ("ovr_small_def", ``ovr_small (s:num -> bool) <=> ovr_f s <= 3``)
  val bound =
    Tactical.prove
      (``!P. ovr_f {x | P x} <= 3 <=> ovr_small P``,
       Rewrite.REWRITE_TAC [ovr_small_def, GSPEC_ETA])
  val ovr_k_def = new_definition ("ovr_k_def", ``ovr_k (s:num -> bool) = s``)
  val ovr_l_def = new_definition ("ovr_l_def", ``ovr_l (s:num -> bool) = s``)
  val ovr_c_def =
    new_definition ("ovr_c_def", ``ovr_c (s:num -> bool) <=> 0 IN s``)
  val conditional =
    Tactical.prove
      (``!P. ovr_c P ==> (ovr_k {x | P x} = ovr_l P)``,
       Rewrite.REWRITE_TAC [ovr_k_def, ovr_l_def, GSPEC_ETA])
  val simp = clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
in
val _ =
  check
    ("a rule read at a set it instantiates defers to other rewrites",
     fn () =>
       closes (simp [IN_GSPEC_IFF, membership]) ([], ``1 IN ovr_s``)
       andalso
       closes (simp [builder, empty, ovr_f_def])
         ([], ``ovr_f {1} = 1``))

val _ =
  check
    ("a rule read at a set it instantiates meets a set nothing else meets",
     fn () =>
       List.all
         (fn tactic =>
            List.all
              (fn target => closes (tactic [builder]) ([], target))
              [``ovr_f {x | x IN ovr_t} = ovr_g ovr_t``,
               ``ovr_f ovr_t = ovr_g ovr_t``,
               ``ovr_f {x | x IN EVEN} = ovr_g EVEN``])
         [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
          clasimpLib.FASTFORCE_TAC, clasimpLib.CLARSIMP_TAC, simp])

(* A bounded rewrite comes before the read statement, however often its
   bound lets it, and so does a decision procedure. *)
val _ =
  check
    ("a rule read at a set leaves a bounded rewrite its applications",
     fn () =>
       List.all
         (fn (bounded, target) =>
            closes (simp [builder, bounded]) ([], target) andalso
            closes (simp [bounded, builder]) ([], target))
         [(BoundedRewrites.Once renamed,
           ``(ovr_h ovr_t = n) ==> (ovr_f ovr_t = n)``),
          (BoundedRewrites.Ntimes renamed 2,
           ``(ovr_h ovr_t = m) /\ (ovr_h ovr_u = n) ==>
             (ovr_f ovr_t = m) /\ (ovr_f ovr_u = n)``)])

val _ =
  check
    ("a rule read at a set defers to a decision procedure",
     fn () =>
       closes (simp [bound]) ([``ovr_f ovr_t <= 2``], ``ovr_f ovr_t <= 3``))

(* The cost of a read statement whose own condition fails must not double
   with every such term around it: Isabelle's simp leaves this goal at
   once. *)
val _ =
  check
    ("a rule read at a set fails its condition once at each nested term",
     fn () =>
       let
         fun nest 0 = ``ovr_t:num -> bool``
           | nest n = mk_comb (``ovr_k``, nest (n - 1))
         val goal = ([], mk_comb (``ovr_z:(num -> bool) -> bool``, nest 16))
       in
         case autoTestTimeout.apply (Time.fromSeconds 5)
                (outcome (simp [conditional])) goal of
             Leaves [_] => true
           | _ => false
       end
       handle autoTestTimeout.TIMEOUT _ => false)

(* A condition about a larger term of the statement's own holds a larger
   one each time.  Isabelle's simp leaves these goals. *)
val _ =
  check
    ("a rule read at a set leaves a goal whose condition grows its term",
     fn () =>
       let
         val growing =
           Tactical.prove
             (``!P. ovr_c (ovr_k (ovr_k {x | P x})) ==>
                    (ovr_k {x | P x} = ovr_l P)``,
              Rewrite.REWRITE_TAC [ovr_k_def, ovr_l_def, GSPEC_ETA])
         fun nest 0 set = set
           | nest n set = mk_comb (``ovr_k``, nest (n - 1) set)
         fun leaves (depth, set) =
           case outcome (simp [growing])
                  ([], mk_comb (``ovr_z:(num -> bool) -> bool``,
                                nest depth set)) of
               Leaves [_] => true
             | _ => false
       in
         List.all leaves
           [(1, ``ovr_t:num -> bool``), (1, ``{x | x < 3n}``),
            (12, ``ovr_t:num -> bool``)]
       end)

(* A fact may end the growth at any depth, whether the goal assumes it or
   the call cites it. *)
val _ =
  check
    ("a rule read at a set grows its term until a fact proves the condition",
     fn () =>
       let
         val growing =
           Tactical.prove
             (``!P. ovr_c (ovr_k P) ==> ovr_c {x | P x}``,
              Rewrite.REWRITE_TAC [ovr_k_def, GSPEC_ETA])
         fun nest 0 set = set
           | nest n set = mk_comb (``ovr_k``, nest (n - 1) set)
         fun holds n set = mk_comb (``ovr_c``, nest n set)
         val cited =
           Tactical.prove
             (holds 8 ``ovr_s``,
              Tactical.THEN
                (Rewrite.REWRITE_TAC [ovr_c_def, ovr_k_def, membership],
                 numLib.DECIDE_TAC))
       in
         List.all
           (fn tactic =>
              closes (tactic [growing])
                ([holds 8 ``ovr_t:num -> bool``],
                 holds 0 ``ovr_t:num -> bool``) andalso
              closes (tactic [growing, cited]) ([], holds 0 ``ovr_s``))
           [simp, clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
            clasimpLib.FASTFORCE_TAC, clasimpLib.CLARSIMP_TAC]
       end)

val _ =
  check
    ("a conditional builder rule can ask about the set itself",
     fn () =>
       let
         val law = ``!P. ovr_c (ovr_k P) ==> ovr_c {x | P x}``
         val fact = ``ovr_c (ovr_k {x | x < 3n})``
         val target = ``ovr_c {x | x < 3n}``
         val rules = [Drule.SPEC_ALL (ASSUME law), ASSUME fact]
         val marked = map clasetLib.Simp rules
         fun supplied tactic =
           case test_valid (fn (_,w) => tactic ([],w))
                  ([law,fact],target) of
               ([],v) =>
                 let val th = v []
                 in aconv (concl th) target andalso
                    HOLset.equal (hypset th,
                      HOLset.addList (Term.empty_tmset,[law,fact]))
                 end
             | _ => false
       in
         List.all supplied
           [simp rules, clasimpLib.AUTO_TAC marked,
            clasimpLib.FASTFORCE_TAC marked]
       end)

(* The assumption proves the condition of the rule's first use, or the goal
   itself.  A further use would ask for a larger set each time. *)
val _ =
  check
    ("a rule read at a set grows no term where a proof needs none",
     fn () =>
       let
         val ovr_j_def =
           new_definition ("ovr_j_def", ``ovr_j (s:num -> bool) = T``)
         fun settled statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [ovr_j_def])
         val nested =
           settled ``!P. ovr_j (ovr_k {x | P x}) ==> ovr_j {x | P x}``
         val image =
           settled ``!P. ovr_j (IMAGE SUC {x | P x}) ==> ovr_j {x | P x}``
         val conclusion = ``ovr_j {x | x < 3n}``
         fun cheap (rule, assumption) =
           case charged
                  (fn budget => clasimpLib.CLARSIMP_TAC_BUDGETED budget [rule])
                  (SOME 10000) ([assumption], conclusion) of
               (Leaves [], _) => true
             | _ => false
       in
         List.all cheap
           [(nested, conclusion), (nested, ``ovr_j (ovr_k {x | x < 3n})``),
            (image, ``ovr_j (IMAGE SUC {x | x < 3n})``)]
       end)

(* The growing rule has no use here, and the counted rewrite is wanted by
   the pass with the rule in full as well as by the one without. *)
val _ =
  let
    val cut_g_def = new_definition ("cut_g_def", ``cut_g (s:num -> bool) = s``)
    val cut_k_def = new_definition ("cut_k_def", ``cut_k P = {x:num | P x}``)
    val cut_z_def = new_definition ("cut_z_def", ``cut_z (s:num -> bool) = T``)
    val cut_a_def = new_definition ("cut_a_def", ``cut_a = 3n``)
    val cut_b_def = new_definition ("cut_b_def", ``cut_b = 3n``)
    fun settled statement =
      Tactical.prove
        (statement,
         Rewrite.REWRITE_TAC
           [cut_g_def, cut_k_def, cut_z_def, cut_a_def, cut_b_def])
    val grows =
      settled
        ``!P. cut_z (cut_g (cut_g {x | P x})) ==> (cut_g {x | P x} = cut_k P)``
    val equal = settled ``cut_a = cut_b``
    fun both facts = [facts, List.rev facts]
    val counted =
      [BoundedRewrites.Once equal, BoundedRewrites.Ntimes equal 2]
  in
    check
      ("a set condition already assumed needs no larger sets",
       fn () =>
         case charged
                (fn b => clasimpLib.CLARSIMP_TAC_BUDGETED b [grows])
                (SOME 10000)
                ([``cut_z (cut_g (cut_g t))``], ``cut_g t = cut_k t``) of
             (Leaves [], _) => true
           | _ => false);
    check
      ("simplifying a set leaves a predicate with no rule for it",
       fn () =>
         case charged
                (fn b => clasimpLib.CLARSIMP_TAC_BUDGETED b [grows])
                (SOME 10000) ([], ``p ==> p /\ cut_z (cut_g t)``) of
             (Leaves [([],w)], _) => aconv w ``cut_z (cut_g t)``
           | _ => false);
    check
      ("a rule read at ever larger sets costs little beside a counted rewrite",
       fn () =>
         let
           val goal =
             ([], ``cut_z (cut_g t) /\ cut_a < 7 ==> 7 <= cut_b ==> F``)
           fun cheap facts =
             case charged
                    (fn units => clasimpLib.CLARSIMP_TAC_BUDGETED units facts)
                    (SOME 10000) goal of
                 (Leaves [], _) => true
               | _ => false
         in
           List.all cheap
             (List.concat (map (fn rewrite => both [rewrite, grows]) counted))
         end);
    check
      ("a counted rewrite has all its uses when a simplification is redone",
       fn () =>
         List.all
           (fn facts =>
              leaves_term ``cut_z (cut_g t) /\ cut_b < 7``
                (clasimpLib.CLARSIMP_TAC facts)
                ([], ``cut_z (cut_g t) /\ cut_a < 7``))
           (List.concat (map (fn rewrite => both [rewrite, grows]) counted)))
  end

val _ =
  check
    ("an equation's condition read at a set grows until a fact proves it",
     fn () =>
       let
         val ovr_d_def =
           new_definition ("ovr_d_def", ``ovr_d (s:num -> bool) = T``)
         fun settled statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [ovr_d_def])
         val growing =
           Tactical.prove
             (``!P. ovr_d (ovr_k (ovr_k P)) ==> (ovr_k {x | P x} = ovr_l P)``,
              Rewrite.REWRITE_TAC [ovr_k_def, ovr_l_def, GSPEC_ETA])
         val rules =
           [growing, settled ``!P. ovr_d (ovr_k (ovr_l P))``,
            settled ``!P. ovr_d (ovr_l P)``]
         fun nest 0 = ``ovr_t:num -> bool``
           | nest n = mk_comb (``ovr_k``, nest (n - 1))
         val fact = mk_comb (``ovr_d``, nest 9)
         val shorter = mk_comb (``ovr_d``, nest 8)
         val goal = ``ovr_k ovr_t = ovr_l ovr_t``
       in
         List.all
           (fn tactic =>
              closes (tactic rules) ([fact], goal) andalso
              closes (tactic (settled fact :: rules)) ([], goal))
           [simp, clasimpLib.AUTO_TAC, clasimpLib.FASTFORCE_TAC] andalso
         closes (clasimpLib.FORCE_TAC rules) ([shorter], goal)
       end)

val _ =
  check
    ("a set condition can have a witness even without existential rewrites",
     fn () =>
       let
         val _ = new_constant ("ovr_rel", ``:(num -> bool) -> num -> bool``)
         val def = new_definition
           ("ovr_has_def", ``ovr_has s <=> ?y. ovr_rel s y``)
         val rule = Tactical.prove
           (``!P. (?y. ovr_rel P y) ==> ovr_has {x | P x}``,
            Rewrite.REWRITE_TAC [GSPEC_ETA, def])
         val fragments = simpLib.ssfrags_of (clasimpLib.clasimp_ss ())
         fun named name =
           valOf (List.find (fn f => simpLib.frag_name f = SOME name)
                    fragments)
         val ss = simpLib.mk_simpset
           [pureSimps.PURE_ss, named "PREDICATE_MEMBERSHIP",
            named "READ_STATEMENTS"]
       in
         valid_closes
           (clasimpLib.CS_CLARSIMP_USING_TAC clasetLib.empty_cs ss
              [clasetLib.Simp rule])
           ([``ovr_rel s a``], ``ovr_has s``)
       end)

(* [depth] images of the set of the [x] with [body], each of the set of
   the [x] that [member] says are in the one before. *)
fun nested_images member depth body =
  let
    val body =
      if depth = 1 then body
      else member (nested_images member (depth - 1) body)
  in
    mk_comb (``IMAGE SUC``, pred_setSyntax.mk_set_spec (``x:num``, body))
  end

(* The simplifier charges each decision procedure for every term it is
   asked about, and FORCE_TAC's normalization budget is the smallest: a
   read statement must not be paid for where none waits. *)
val _ =
  check
    ("force reads a rule at a set through nested images within its budget",
     fn () =>
       let
         val ovr_i_def =
           new_definition ("ovr_i_def", ``ovr_i (s:num -> bool) = T``)
         fun settled statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [ovr_i_def])
         val image =
           settled ``!P. ovr_i (IMAGE SUC {x | P x}) ==> ovr_i {x | P x}``
         val images = nested_images (fn s => mk_comb (s, ``x:num``))
         fun holds set = mk_comb (``ovr_i``, set)
         fun proves (depth, set, body) =
           closes
             (clasimpLib.FORCE_TAC [image, settled (holds (images depth body))])
             ([], holds set)
       in
         List.all proves
           [(3, ``{x | x < 3n}``, ``x < 3n``),
            (6, ``ovr_t:num -> bool``, ``(ovr_t:num -> bool) x``)]
       end)

(* With a selection of assumptions, there is no preliminary proof by
   predicate readings. The first reading leaves a goal within the budget,
   and the next one, with the rule's views, spends it. *)
val _ =
  check
    ("what the first reading left stands if a later one spends the budget",
     fn () =>
       let
         val ovr_z_def =
           new_definition ("ovr_z_def", ``ovr_z (s:num -> bool) = T``)
         fun settled statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [ovr_z_def])
         val image =
           settled ``!P. ovr_z (IMAGE SUC {x | P x}) ==> ovr_z {x | P x}``
         fun fact depth =
           mk_comb
             (``ovr_z``,
              nested_images (fn s => pred_setSyntax.mk_in (``x:num``, s))
                depth ``x IN (ovr_t:num -> bool)``)
         val goal = ``ovr_z ovr_t``
         val select = markerLib.IgnAsm [QUOTE "ovr_k _ = _"]
         fun leaves tactic facts assumptions =
           case Tactical.VALID (tactic (select :: image :: facts))
                  (assumptions, goal)
                  (Context.snapshot ()) of
             ([(_ :: _, left)], _) => Term.aconv left goal
           | _ => false
       in
         leaves clasimpLib.AUTO_TAC [settled (fact 9)] [] andalso
         leaves clasimpLib.AUTO_TAC [] [fact 10] andalso
         leaves clasimpLib.CLARSIMP_TAC [settled (fact 12)] []
       end)

(* The first simplification reduces the nested images. Clarification
   invokes the simplifier again, and the growing chain of premises may
   spend what is left. That must not undo the reduction. *)
val _ =
  check
    ("CLARSIMP keeps its simplification when clarification runs out of work",
     fn () =>
       let
         val _ = new_constant ("image_test", ``:(num -> bool) -> bool``)
         val def = new_definition
           ("image_holds_def", ``image_holds (s:num -> bool) <=> T``)
         fun settled term = Tactical.prove (term, Rewrite.REWRITE_TAC [def])
         val image = settled
           ``!P. image_holds (IMAGE SUC {x | P x}) ==> image_holds {x | P x}``
         val set = nested_images (fn s => pred_setSyntax.mk_in (``x:num``,s))
           14 ``x IN (ovr_t:num -> bool)``
         val rules = [image, settled ``image_holds ^set``]
         val target = ``image_test ^set \/ G``
         val goal = ([``H:bool``],target)
         val budget = searchBudget.create
           {candidates=NONE, applications=NONE, normalization=SOME 3000}
         val external = clasimpLib.CLARSIMP_TAC_BUDGETED budget rules
       in
         (case residual (Tactical.TRY (clasimpLib.CLARSIMP_TAC rules)) goal of
              [(_,w)] => Term.term_size w < Term.term_size target andalso
                         boolSyntax.is_disj w
            | _ => false) andalso
         (case outcome external goal of
              Cutoff (searchBudget.Normalization,_) => true
            | _ => false)
       end)

(* The second reading can exhaust a wrapper's own limit after the first
   has simplified the goal. The wrapper did not spend CLARSIMP's budget. *)
val _ =
  check
    ("TRY sees CLARSIMP fail when a wrapper runs out of steps",
     fn () =>
       let
         val limit = searchBudget.create
           {candidates=NONE, applications=SOME 1, normalization=NONE}
         fun metered step g ctxt =
           (searchBudget.charge limit searchBudget.Application; step g ctxt)
         val cs = clasetLib.add_safe_wrapper ("metered", metered)
                    (clasetLib.the_claset ())
         val tac = clasimpLib.CS_CLARSIMP_TAC cs (clasimpLib.clasimp_ss ())
         val goal = ([], ``T /\ (p:bool)``)
       in
         leaves [goal] (Tactical.TRY tac) goal
       end)

(* Charge only in the second spelling of the sum, irrespective of how
   many safe steps the first spelling takes. The wrapper only delegates. *)
val _ =
  check
    ("a wrapper cutoff in the sum retry cannot keep the first residue",
     fn () =>
       let
         val def = new_definition
           ("retry_sum_def", ``retry_sum (n:num) = T``)
         val goal = ([], ``T /\ retry_sum (x + 1)``)
         val ss = clasimpLib.clasimp_ss ()
         fun run cap caller =
           let
             val other = searchBudget.create
               {candidates=NONE, applications=cap, normalization=NONE}
             val refused = searchBudget.refused_since other
             val seen = ref false
             fun meter step g ctxt =
               (if isSome (clasetLib.reading_budget ctxt) then
                  (seen := true;
                   searchBudget.charge other searchBudget.Application)
                else ();
                step g ctxt)
             val cs = clasetLib.add_safe_wrapper ("meter", meter)
                        (clasetLib.the_claset ())
             fun apply () =
               let
                 val tac =
                   if caller then clasimpLib.CLARSIMP_TAC_BUDGETED
                                    (searchBudget.unbounded ()) []
                   else clasimpLib.CS_CLARSIMP_USING_TAC cs ss []
                 val (gs, validate) = test_valid (Tactical.TRY tac) goal
                 val expected = if isSome cap then goal
                                else ([], ``retry_sum (SUC x)``)
                 val th = validate (map (fn (_,t) =>
                   Tactical.prove (t, Rewrite.REWRITE_TAC [def])) gs)
               in
                 not caller andalso boolSyntax.goals_eq gs [expected] andalso
                 null (hyp th) andalso aconv (concl th) (#2 goal)
               end
               handle searchBudget.LimitReached (searchBudget.Application,u) =>
                 caller andalso u = searchBudget.usage other
           in
             clasetLib.with_claset cs apply () andalso !seen andalso
             isSome (refused ()) = isSome cap
           end
       in
         run NONE false andalso run (SOME 0) false andalso run (SOME 0) true
       end)

(* The small proof-only trial omits the four inserted length laws. A
   refusal here must not restart with those copies and prove the goal. *)
val _ =
  check
    ("FASTFORCE propagates a wrapper cutoff in the trial without copies",
     fn () =>
       let
         val p = ``(P:num -> bool) a``
         val q = ``(Q:num -> bool) a``
         val goal = ([p,q], ``?x:num. P x /\ Q x``)
         val witness = Thm.EXISTS (#2 goal, ``a:num``)
                         (Thm.CONJ (ASSUME p) (ASSUME q))
         fun law i =
           let
             val f = ``f : num -> num``
             val xs = funpow i (fn t => ``MAP ^f ^t``) ``xs : num list``
           in Drule.GEN_ALL (Drule.ISPECL [xs,f] listTheory.LENGTH_MAP) end
         val rules = List.tabulate (4,law)
         val other = searchBudget.create
           {candidates=NONE, applications=SOME 0, normalization=NONE}
         val refused = searchBudget.refused_since other
         fun meter step (g as (asl,_)) ctxt =
           (if length asl <= 2 then
              searchBudget.charge other searchBudget.Application
            else ();
            step g ctxt)
         val cs = clasetLib.the_claset ()
         fun tactic cs = clasimpLib.CS_FASTFORCE_USING_TAC cs
                           (clasimpLib.clasimp_ss ()) rules
         val guarded = tactic (clasetLib.add_safe_wrapper ("meter",meter) cs)
         fun check_result tac goals proofs =
           let val (gs, validate) = test_valid tac goal in
             boolSyntax.goals_eq gs goals andalso
             let val th = validate proofs in
               aconv (concl th) (#2 goal) andalso
               List.all (fn h => boolSyntax.tmem h (#1 goal)) (hyp th)
             end
           end
       in
         check_result (tactic cs) [] [] andalso
         check_result (Tactical.TRY guarded) [goal] [witness] andalso
         isSome (refused ())
       end)

(* Splitting DIV_P's equivalence leaves an arbitrary predicate. Trying
   its instances at depth two used to spend the whole call's budget,
   leaving even the sibling with an immediate witness unsolved. *)
local
  val division = concl arithmeticTheory.ADD_DIV_ADD_DIV
  fun only_division tactic target =
    case residual (Tactical.TRY (tactic [arithmeticTheory.DIV_P]))
           ([], target) of
        [] => true
      | [left] =>
          same_goal (left, ([``0 < n``], ``(r + n * x) DIV n = x + r DIV n``))
      | _ => false
in
  val _ =
    check
      ("AUTO keeps the simplified division goal after search",
       fn () => only_division clasimpLib.AUTO_TAC division)
  val _ =
    check
      ("AUTO still finds a sibling's witness beside a loose predicate",
       fn () =>
         only_division (clasimpLib.AUTO_DEPTH_TAC {blast = 0, depth = 2})
           ``(R (a:ind) b /\ R b c ==> ?x. R a x /\ R x c) /\ ^division``)
end

val _ =
  check
    ("an arithmetic alternative needs the solver, not just its reducer",
     fn () =>
       let
         val goal =
           ([``a < x``, ``y < b``, ``a < y``, ``SUC (SUC a) = b``],
            ``(x:num) = y \/ ~(x < b)``)
         val ss = clasimpLib.clasimp_ss ()
         val absent = simpLib.remove_solver linarithLib.linarith_solver_name ss
         fun solved simpset =
           closes (clasimpLib.asm_full_simp simpset []) goal
       in
         solved ss andalso not (solved absent) andalso
         not (closes (clasimpLib.asm_full_simp ss [markerLib.NoAsms]) goal)
       end)

(* Whichever decision procedures a simpset has, and in whatever order. *)
val _ =
  check
    ("a rule is read at a set whatever decision procedures there are",
     fn () =>
       let
         exception no_context
         val procedure =
           simpLib.SSFRAG
             {name = NONE, ac = [], congs = [], convs = [], filter = NONE,
              rewrs = [],
              dprocs =
                [Traverse.REDUCER
                   {name = SOME "refuses", initial = no_context,
                    addcontext = fn (context, _) => context,
                    apply = fn _ => fn _ =>
                      raise mk_HOL_ERR "selftest" "refuses" "any term"}]}
         val full = clasimpLib.clasimp_ss ()
         fun without names = simpLib.remove_ssfrags names full
         val simpsets =
           [without ["LINARITH"], without ["ORDER"],
            without ["LINARITH", "ORDER"]]
         val target = ([], ``ovr_f ovr_t = ovr_g ovr_t``)
         fun reads ss =
           closes (clasimpLib.asm_full_simp ss [builder]) target andalso
           closes
             (clasimpLib.CS_CLARSIMP_TAC (clasetLib.the_claset ())
                (simpLib.++ (ss, simpLib.rewrites [builder])))
             target
         fun reads_without exclusion =
           List.all
             (fn tactic => closes (tactic [builder, exclusion]) target)
             [simp, clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
              clasimpLib.CLARSIMP_TAC]
       in
         List.all
           (fn ss => reads ss andalso reads (simpLib.++ (ss, procedure)))
           (full :: simpsets) andalso
         List.all reads_without
           [markerLib.Excl "LINARITH_DP", markerLib.Excl "ORDER_DP",
            markerLib.ExclSF "LINARITH", markerLib.ExclSF "ORDER"]
       end)

(* A statement may name a set former any number of times.  It is read at
   the goal's sets, and one the goal does not need is no hindrance. *)
val _ =
  check
    ("a rule may repeat a set former, a renamed copy or one it holds",
     fn () =>
       let
         val ovr_e_def =
           new_definition
             ("ovr_e_def", ``ovr_e (s:num -> bool) (b:'a) = ovr_l s``)
         fun rule statement =
           Tactical.prove
             (statement,
              Rewrite.REWRITE_TAC [ovr_e_def, ovr_k_def, ovr_l_def, GSPEC_ETA])
         val goal = ``ovr_e ovr_t ovr_t = ovr_l ovr_t``
         val rules =
           [(rule ``!P. ovr_e {x | P x} {x | P x} = ovr_l P``, goal),
            (rule ``!P. ovr_e {x | P x} {y | P y} = ovr_l P``, goal),
            (rule ``!P a. ovr_e {x | P x} (a IN {x | P x}) = ovr_l P``,
             ``ovr_e ovr_t (ovr_t 0) = ovr_l ovr_t``),
            (rule ``!P. ovr_e {x | P x} (ovr_k {x | P x}) = ovr_l P``,
             ``ovr_e ovr_t (ovr_k ovr_t) = ovr_l ovr_t``)]
         val unneeded =
           map rule
             [``!P. ovr_e {x | P x} {z | z IN {y | P y}} = ovr_l P``,
              ``!P. ovr_c {x | P x} ==>
                    (ovr_e {x | P x} {x | P x} = ovr_l P)``]
         val conjuncts = ``p /\ q ==> q /\ p``
         fun proves tactic (theorem, target) =
           closes (tactic [theorem]) ([], target)
       in
         List.all
           (fn tactic =>
              List.all (proves tactic) rules andalso
              List.all (fn theorem => proves tactic (theorem, conjuncts))
                (unneeded @ map #1 rules))
           [simp, clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
            clasimpLib.FASTFORCE_TAC, clasimpLib.CLARSIMP_TAC]
       end)

(* The set may grow at every step where another argument gets smaller. *)
val _ =
  check
    ("a rule read at a set recurses along a list while the set grows",
     fn () =>
       let
         val ovr_n_def =
           new_definition
             ("ovr_n_def", ``ovr_n (l:num list) (s:num -> bool) = T``)
         fun prove statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [ovr_n_def])
         val base = prove ``!s. ovr_n [] s``
         val step =
           prove ``!h t P. ovr_n t (h INSERT {x | P x}) ==>
                           ovr_n (h::t) {x | P x}``
       in
         closes (simp [base, step]) ([], ``ovr_n [5; 4; 3; 2; 1] ovr_t``)
       end)

(* A chain ends in a fact written with membership throughout. The
   variable in the growing list is common to the rule and fact but
   occurs nowhere in the conclusion. *)
val _ =
  check
    ("a conditional reading meets a fact at the end of a growing list",
     fn () =>
       let
         val holds_def = new_definition
           ("ovr_holds_def", ``ovr_holds (l:num list) (s:num -> bool) = T``)
         fun prove statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [holds_def])
         val step = prove
           ``!l P. ovr_holds (a::l) (ovr_k {x | P x}) ==>
                   ovr_holds l {x | P x}``
         fun grow 0 l s = ``ovr_holds ^l ^s``
           | grow n l s =
               grow (n - 1) ``(a:num)::^l`` ``ovr_k {x | x IN ^s}``
         val fact = grow 16 ``l:num list`` ``ovr_t:num -> bool``
         val target = ``ovr_holds l ovr_t``
         fun proves tactic =
           closes (tactic [step]) ([fact], target) andalso
           closes (tactic [step, prove fact]) ([], target)
         fun clarsimp rules budget =
           clasimpLib.CLARSIMP_TAC_BUDGETED budget rules
         fun kept rules =
           case charged (clarsimp rules) (SOME 10000) ([fact], target) of
               (Leaves [], _) => false
             | _ => true
       in
         List.all proves [simp, clasimpLib.AUTO_TAC, clasimpLib.CLARSIMP_TAC,
                          clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC]
         andalso kept [markerLib.NoAsms, step]
         andalso kept [markerLib.IgnAsm [QUOTE "ovr_holds _ _"], step]
         andalso kept [BoundedRewrites.Once step]
         andalso (case replayed_charge (clarsimp [step]) ([fact], target) of
                      SOME (Leaves [], _) => true
                    | _ => false)
       end)

(* The final fact and the rule state the same predicate. The question
   instead uses its name under a supplied equation, in a disjunction. *)
val _ =
  check
    ("a conditional reading can close a disjunct under a supplied equation",
     fn () =>
       let
         val d = new_definition ("ovr_first_def",
                                 ``ovr_first (s:num -> bool) = T``)
         val e = new_definition ("ovr_next_def",
                                 ``ovr_next (s:num -> bool) = T``)
         fun prove statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC [d, e])
         val rule = prove
           ``!P. ovr_first (IMAGE SUC {x | P x}) ==> ovr_first {x | P x}``
         val rename = prove ``ovr_first s = ovr_next s``
         fun member s = pred_setSyntax.mk_in (``x:num``, s)
         val set = nested_images member 9 ``x IN (ovr_t:num -> bool)``
         val fact = prove ``ovr_first ^set``
         val rules = [clasetLib.Simp rename, rule, fact]
         val goal = ([], ``ovr_next ovr_t \/ p``)
         fun proves tactic =
           case charged (fn units => tactic units rules) (SOME 30000) goal of
               (Leaves [], _) => true
             | _ => false
       in
         List.all proves [clasimpLib.CLARSIMP_TAC_BUDGETED,
                          clasimpLib.FORCE_TAC_BUDGETED]
       end)

val _ =
  check
    ("a recursive citation settles one side of a conjunction",
     fn () =>
       let
         val _ = new_constant ("given_set", ``:num -> bool``)
         val _ = new_constant ("other_part", bool)
         val d = new_definition ("reaches_set_def",
           ``reaches_set (s:num -> bool) = T``)
         fun prove t = Tactical.prove (t,Rewrite.REWRITE_TAC [d])
         val step = prove
           ``!P. reaches_set (IMAGE SUC {x | P x}) ==> reaches_set {x | P x}``
         val base = prove
           ``reaches_set
               (IMAGE SUC {x | x IN IMAGE SUC {y | y IN given_set}})``
         val goal = ([], ``reaches_set given_set /\ other_part``)
         fun partial tac = leaves_term ``other_part`` (tac [step,base]) goal
       in
         partial clasimpLib.CLARSIMP_TAC andalso partial clasimpLib.AUTO_TAC
       end)

(* The procedure is asked while the outer goal's term is being read, and
   simplifies a goal that needs a read statement itself. *)
val _ =
  check
    ("a decision procedure's own simplification reads rules at sets",
     fn () =>
       let
         val inner =
           Tactical.prove
             (``!P. ovr_k {x | P x} = ovr_l P``,
              Rewrite.REWRITE_TAC [ovr_k_def, ovr_l_def, GSPEC_ETA])
         val from_inner =
           Tactical.prove
             (``(ovr_k ovr_t = ovr_l ovr_t) ==> (ovr_f ovr_t = ovr_h ovr_t)``,
              Rewrite.REWRITE_TAC [ovr_h_def])
         fun apply _ term =
           if aconv term ``ovr_f ovr_t`` then
             Drule.MATCH_MP from_inner
               (Tactical.prove (``ovr_k ovr_t = ovr_l ovr_t``, simp [inner]))
           else raise mk_HOL_ERR "selftest" "own_goal" "another term"
         exception no_context
         val procedure =
           simpLib.SSFRAG
             {name = NONE, ac = [], congs = [], convs = [], filter = NONE,
              rewrs = [],
              dprocs =
                [Traverse.REDUCER
                   {name = SOME "own goal", initial = no_context,
                    addcontext = fn (context, _) => context, apply = apply}]}
         val ss = simpLib.++ (clasimpLib.clasimp_ss (), procedure)
       in
         closes (clasimpLib.asm_full_simp ss [builder])
           ([], ``ovr_f ovr_t = ovr_h ovr_t``)
       end)
end

fun local_clasimp body base_cs base_ss controls =
  clasimpLib.process_clasimp_args body base_cs base_ss controls

fun probe_goal tactic =
  not
    (tactic_fails tactic
       ([], ``clasimp_argument_processor_probe:bool``))

fun same_thm left right =
  Term.aconv (concl left) (concl right)

fun same_spec
      ({kind = kind1, safe = safe1, prio = prio1} :
        clasetRules.rulespec)
      ({kind = kind2, safe = safe2, prio = prio2} :
        clasetRules.rulespec) =
  kind1 = kind2 andalso safe1 = safe2 andalso prio1 = prio2

datatype iff_test_shape = IffShape | NegShape | PlainShape

val iff_test_x = mk_var ("clasimp_iff_x", Type.ind)
val iff_test_pred =
  mk_var ("clasimp_iff_pred", Type.ind --> Type.bool)
val iff_test_left = mk_comb (iff_test_pred, iff_test_x)
val iff_test_right = mk_var ("clasimp_iff_right", Type.bool)
val iff_test_condition =
  boolSyntax.mk_eq (iff_test_x, iff_test_x)

fun iff_test_theorem conditional proposition =
  if conditional then
    DISCH iff_test_condition
      (Drule.ADD_ASSUM iff_test_condition (ASSUME proposition))
  else ASSUME proposition

fun install_iff name theorem =
  let
    val {rules, rewrite} =
      clasimpLib.iff_declaration name theorem
    val cs = clasimpLib.add_iff_rules rules clasetLib.empty_cs
    val ss =
      simpLib.++
        (BasicProvers.bool_ss, simpLib.rewrites [rewrite])
  in
    (rules, cs, ss)
  end

fun simp_rewrites_to ss source target =
  let
    val theorem =
      Conv.QCONV (simpLib.SIMP_CONV ss []) source
  in
    Term.aconv
      (snd (boolSyntax.dest_eq (concl theorem))) target
  end

fun rule_body theorem =
  snd (boolSyntax.strip_forall (concl theorem))

fun rule_has_shape expected_prems expected_conclusion (_, (_, theorem)) =
  let
    val (prems, conclusion) =
      boolSyntax.strip_imp_only (rule_body theorem)
  in
    ListPair.allEq
      (fn (left, right) => Term.aconv left right)
      (prems, expected_prems) andalso
    Term.aconv conclusion expected_conclusion
  end

fun iff_derivation_case
      (name, shape, conditional, proposition, rewrite_target) =
  let
    val theorem = iff_test_theorem conditional proposition
    val (rules, cs, ss) = install_iff name theorem
    val safe = not conditional
    val condition_tail =
      if conditional then [iff_test_condition] else []
    val installed = clasetLib.rules_of cs

    fun has_spec kind (spec, _) =
      same_spec spec {kind = kind, safe = safe, prio = NONE}

    val rules_ok =
      case (shape, rules) of
          (IffShape, [intro, dest]) =>
            has_spec clasetRules.Intro intro andalso
            has_spec clasetRules.Dest dest andalso
            rule_has_shape
              (iff_test_right :: condition_tail)
              iff_test_left intro andalso
            rule_has_shape
              (iff_test_left :: condition_tail)
              iff_test_right dest
        | (NegShape, [elim as (_, (_, theorem))]) =>
            let
              val (prems, conclusion) =
                boolSyntax.strip_imp_only (rule_body theorem)
            in
              has_spec clasetRules.Elim elim andalso
              ListPair.allEq
                (fn (left, right) => Term.aconv left right)
                (prems, iff_test_left :: condition_tail) andalso
              is_var conclusion andalso type_of conclusion = Type.bool
            end
        | (PlainShape, [intro]) =>
            has_spec clasetRules.Intro intro andalso
            rule_has_shape condition_tail iff_test_left intro
        | _ => false
  in
    rules_ok andalso length installed = length rules andalso
    simp_rewrites_to ss iff_test_left rewrite_target
  end

val iff_derivation_cases =
  [("iff-unconditional", IffShape, false,
    boolSyntax.mk_eq (iff_test_left, iff_test_right),
    iff_test_right),
   ("iff-conditional", IffShape, true,
    boolSyntax.mk_eq (iff_test_left, iff_test_right),
    iff_test_right),
   ("neg-unconditional", NegShape, false,
    boolSyntax.mk_neg iff_test_left, boolSyntax.F),
   ("neg-conditional", NegShape, true,
    boolSyntax.mk_neg iff_test_left, boolSyntax.F),
   ("plain-unconditional", PlainShape, false,
    iff_test_left, boolSyntax.T),
   ("plain-conditional", PlainShape, true,
    iff_test_left, boolSyntax.T)]

val _ =
  List.app
    (fn case_info as (name, _, _, _, _) =>
      check
        ("iff decision tree: " ^ name,
         fn () => iff_derivation_case case_info))
    iff_derivation_cases

val has_named_claset_rule = iffTestSupport.has_rule

(* The theory tests probe the persistent views the same way. *)
val has_iff_rewrite = iffTestSupport.rewrite_changes
val has_extension_iff_rewrite = iffTestSupport.extension_rewrite_changes

fun persistent_iff_rule_name name suffix =
  name ^ ".__clasimp_iff_" ^ suffix

val clasimp_iff_attribute_probe_def =
  new_definition
    ("clasimp_iff_attribute_probe_def",
     ``clasimp_iff_attribute_probe (p : bool) = p``)

val _ =
  check
    ("iff settype and attribute are registered without collision",
     fn () =>
       List.exists (equal "iff") (ThmSetData.all_set_types ()) andalso
       ThmAttribute.is_attribute "iff")

val _ =
  check
    ("Theorem [iff] immediately updates and remove_iff retracts both stores",
     fn () =>
       let
         val local_name = "clasimp_iff_attribute_test"
         val persistent_name =
           KernelSig.name_toString (ThmSetData.toKName local_name)
         val theorem = clasimp_iff_attribute_probe_def
         val _ = boolLib.save_thm (local_name ^ "[iff]", theorem)
         val added =
           has_named_claset_rule
             (persistent_iff_rule_name persistent_name "intro") andalso
           has_named_claset_rule
             (persistent_iff_rule_name persistent_name "dest") andalso
           has_iff_rewrite persistent_name (BasicProvers.srw_ss ()) andalso
           has_extension_iff_rewrite persistent_name (clasimpLib.clasimp_ss ())
         val _ = clasimpLib.remove_iff local_name
       in
         added andalso
         not
           (has_named_claset_rule
             (persistent_iff_rule_name persistent_name "intro")) andalso
         not
           (has_named_claset_rule
             (persistent_iff_rule_name persistent_name "dest")) andalso
         not
           (has_iff_rewrite persistent_name (BasicProvers.srw_ss ())) andalso
         not
           (has_extension_iff_rewrite persistent_name
              (clasimpLib.clasimp_ss ()))
       end)

(* [notableau] keeps every rule an [iff] declaration derives out of the
   tableau, which then has nothing that links the two predicates; the
   classical tactics still use them. *)
val _ = new_constant ("notableau_iff_q", ``:'a -> bool``)
val notableau_iff_p_def =
  new_definition
    ("notableau_iff_p_def",
     ``notableau_iff_p (x : 'a) <=> notableau_iff_q x``)
val _ =
  boolLib.save_thm
    ("notableau_iff_rule[iff,notableau]", notableau_iff_p_def)

val _ =
  check
    ("an iff rule declared notableau is not offered to the tableau",
     fn () =>
       let
         val goals =
           [([], ``notableau_iff_q (a : 'a) ==> notableau_iff_p a``),
            ([], ``notableau_iff_p (a : 'a) ==> notableau_iff_q a``)]
       in
         List.all (tactic_fails (tableauLib.BLAST_DEPTH_TAC 4 [])) goals
         andalso
         List.all (closes (classicalLib.CLARIFY_TAC [])) goals andalso
         List.all (closes (clasimpLib.AUTO_TAC [])) goals
       end)

(* Each conjunct of a conjunction declared [iff] is a declaration of its
   own, as Isabelle's mksimps splits one; the classical methods read
   both conjuncts' views, and remove_iff retracts them. *)
val clasimp_iff_conjunction_left_def =
  new_definition
    ("clasimp_iff_conjunction_left_def",
     ``clasimp_iff_conjunction_left (p : bool) = p``)

val clasimp_iff_conjunction_right_def =
  new_definition
    ("clasimp_iff_conjunction_right_def",
     ``clasimp_iff_conjunction_right (p : bool) = ~p``)

val _ =
  check
    ("a conjunction declared [iff] closes what its conjuncts do",
     fn () =>
       let
         val local_name = "clasimp_iff_conjunction_test"
         val conjunction =
           CONJ clasimp_iff_conjunction_left_def
             clasimp_iff_conjunction_right_def
         val reads =
           ([], ``clasimp_iff_conjunction_left a /\
                  clasimp_iff_conjunction_right b ==> a /\ ~b``)
         val builds =
           ([], ``a /\ ~b ==>
                  clasimp_iff_conjunction_left a /\
                  clasimp_iff_conjunction_right b``)
         fun closes_both () =
           List.all (closes (classicalLib.FAST_TAC [])) [reads, builds]
         val undeclared = closes_both ()
         val _ = boolLib.save_thm (local_name ^ "[iff]", conjunction)
         val declared = closes_both ()
         val _ = clasimpLib.remove_iff local_name
       in
         not undeclared andalso declared andalso not (closes_both ())
       end)

val _ =
  check
    ("a conjunction declared [iff,notableau] is not offered to the tableau",
     fn () =>
       let
         val local_name = "clasimp_iff_conjunction_notableau"
         val _ =
           boolLib.save_thm
             (local_name ^ "[iff,notableau]",
              CONJ clasimp_iff_conjunction_left_def
                clasimp_iff_conjunction_right_def)
         val goal =
           ([], ``clasimp_iff_conjunction_left a /\
                  clasimp_iff_conjunction_right b ==> a /\ ~b``)
         val blast_fails = tactic_fails (tableauLib.BLAST_DEPTH_TAC 4 []) goal
         val fast_closes = closes (classicalLib.FAST_TAC []) goal
         val _ = clasimpLib.remove_iff local_name
       in
         blast_fails andalso fast_closes
       end)

val _ =
  check
    ("a rejected remove_iff leaves a colliding claset rule installed",
     fn () =>
       let
         val local_name = "clasimp_absent_iff_test"
         val persistent_name =
           KernelSig.name_toString (ThmSetData.toKName local_name)
         val rule_name = persistent_name ^ "_intro"
         val spec =
           {kind = clasetRules.Intro, safe = false, prio = NONE}
         val theorem =
           ASSUME (mk_var ("clasimp_absent_iff_rule", Type.bool))
         val _ = clasetLib.temp_add_rule spec (rule_name, theorem)
         val rejected =
           (clasimpLib.remove_iff local_name; false)
             handle HOL_ERR _ => true
         val preserved =
           List.exists
             (fn (_, (name, rule)) =>
               name = rule_name andalso same_thm theorem rule)
             (clasetLib.rules_of (clasetLib.the_claset ()))
         val _ = clasetLib.temp_delrule rule_name
       in
         rejected andalso preserved
       end)

(* A name that denotes no installed declaration would be recorded as a
   delta that this theory, and every descendant of it, replays as a silent
   no-op -- and a malformed one would make them fail to load outright. *)
val _ =
  check
    ("remove_iff rejects an unresolvable name before recording a delta",
     fn () =>
       let
         fun deltas () =
           length (ThmSetData.current_data {settype = "iff"})
         val before_delta = deltas ()
         fun rejects name =
           (clasimpLib.remove_iff name; false) handle HOL_ERR _ => true
       in
         rejects "clasimp.absent.iff" andalso
         rejects "clasimp_absent_iff_name" andalso
         deltas () = before_delta
       end)

(* Two declarations may derive the same rule; each still owns its copy, so
   retracting one cannot disarm the other.  Neither is a declaration the
   user could correct, so neither warns. *)
val _ =
  check
    ("a derived iff rule duplicating an installed one is kept, unannounced",
     fn () =>
       let
         val theorem = clasimp_iff_attribute_probe_def
         val {rules = first, ...} =
           clasimpLib.iff_declaration "clasimp_iff_duplicate_first" theorem
         val {rules = second, ...} =
           clasimpLib.iff_declaration "clasimp_iff_duplicate_second" theorem
         val cs = clasimpLib.add_iff_rules first clasetLib.empty_cs
         val warnings = ref ([] : string list)
         val saved = !Feedback.WARNING_outstream
         val _ =
           Feedback.WARNING_outstream :=
             (fn message => warnings := message :: !warnings)
         val cs' =
           clasimpLib.add_iff_rules second cs
             handle e => (Feedback.WARNING_outstream := saved; raise e)
         val _ = Feedback.WARNING_outstream := saved
         val retracted =
           List.foldl
             (fn ((_, (name, _)), current) =>
               clasetLib.remove_rule name current)
             cs' first
         fun installed cs (_, (name, _)) =
           List.exists (fn (_, (name', _)) => name = name')
             (clasetLib.rules_of cs)
       in
         null (!warnings) andalso
         length (clasetLib.rules_of cs') =
           length (clasetLib.rules_of cs) + length second andalso
         List.all (installed cs') second andalso
         List.all (installed retracted) second andalso
         not (List.exists (installed retracted) first)
       end)

(* [iff_bottom_up] is [iff] with its simpset half installed as a
   low-priority reducer, which the traversal reaches only once the rewrites
   and the descent have both left a node alone.  The probe below is the
   shape that distinguishes the two: a declared rule reading its subject
   through [clasimp_bu_wrap], and an ordinary rewrite about a subject whose
   head is [clasimp_bu_step]. *)
val clasimp_bu_wrap_def =
  new_definition
    ("clasimp_bu_wrap_def", ``clasimp_bu_wrap (n:num) = (n = 0)``)

val clasimp_bu_view_def =
  new_definition
    ("clasimp_bu_view_def", ``clasimp_bu_view (n:num) = ~(n = 0)``)

val clasimp_bu_step_def =
  new_definition
    ("clasimp_bu_step_def", ``clasimp_bu_step (n:num) = SUC n``)

val clasimp_bu_rule =
  Tactical.prove
    (``!n. ~clasimp_bu_wrap n <=> clasimp_bu_view n``,
     Rewrite.REWRITE_TAC [clasimp_bu_wrap_def, clasimp_bu_view_def])

val clasimp_bu_head =
  Tactical.prove
    (``!n. clasimp_bu_wrap (clasimp_bu_step n) <=> F``,
     Rewrite.REWRITE_TAC
       [clasimp_bu_wrap_def, clasimp_bu_step_def, numTheory.NOT_SUC])

(* Constants for the test of rules whose premises quantify an unknown,
   below. *)
val force_kA_def = new_definition ("force_kA_def", ``force_kA = T``)
val force_kB_def =
  new_definition ("force_kB_def", ``force_kB (n:num) = T``)
val force_kE_def =
  new_definition ("force_kE_def", ``force_kE (m:num) (n:num) = T``)

(* A set written out, and a rule about it whose left-hand side is not in
   the simpset's normal form, for the test of written-out rules below. *)
val clasimp_pairs_with_def =
  new_definition
    ("clasimp_pairs_with_def",
     ``clasimp_pairs_with (l : ('a # 'b) list) = (\v. ?k. MEM (k,v) l)``)

val clasimp_pairs_with_reverse =
  Tactical.prove
    (``!l : ('a # 'b) list.
         (\v. ?k. MEM (k,v) (REVERSE l)) = clasimp_pairs_with l``,
     Rewrite.REWRITE_TAC [clasimp_pairs_with_def, listTheory.MEM_REVERSE])

fun clasimp_bu_normalise term =
  let
    val ss = simpLib.++
      (BasicProvers.srw_ss (), simpLib.rewrites [clasimp_bu_head])
  in
    boolSyntax.rhs (concl (Conv.QCONV (simpLib.SIMP_CONV ss []) term))
  end

fun clasimp_bu_child_normalise term =
  let
    val ss =
      simpLib.++ (BasicProvers.srw_ss (),
                  simpLib.rewrites [clasimp_bu_head])
  in
    boolSyntax.rhs
      (concl
        (Conv.QCONV
          (simpLib.SIMP_CONV_CHILD_FIRST
             (Traverse.charge_only (fn () => ())) ss []) term))
  end

(* Declared and retracted around the probe, so neither store keeps the
   rule once the check that needs it has run. *)
fun with_declaration (attribute, retract) local_name body =
  let
    val _ = boolLib.save_thm (local_name ^ "[" ^ attribute ^ "]",
                              clasimp_bu_rule)
    val result = body () handle e => (retract local_name; raise e)
    val _ = retract local_name
  in
    result
  end

(* A theory holds each name once, so every declaration takes its own. *)
fun with_bottom_up name body =
  with_declaration ("iff_bottom_up", clasimpLib.remove_iff_bottom_up) name body

fun with_plain_iff name body =
  with_declaration ("iff", clasimpLib.remove_iff) name body

val _ =
  check
    ("Theorem [iff_bottom_up] immediately updates and " ^
     "remove_iff_bottom_up retracts both stores",
     fn () =>
       let
         val local_name = "clasimp_bottom_up_attribute_test"
         val persistent_name =
           KernelSig.name_toString (ThmSetData.toKName local_name)
         val _ =
           boolLib.save_thm (local_name ^ "[iff_bottom_up]", clasimp_bu_rule)
         val added =
           has_named_claset_rule
             (persistent_iff_rule_name persistent_name "intro") andalso
           has_named_claset_rule
             (persistent_iff_rule_name persistent_name "dest") andalso
           has_iff_rewrite persistent_name (BasicProvers.srw_ss ()) andalso
           has_extension_iff_rewrite persistent_name (clasimpLib.clasimp_ss ())
         val _ = clasimpLib.remove_iff_bottom_up local_name
       in
         added andalso
         not
           (has_named_claset_rule
             (persistent_iff_rule_name persistent_name "intro")) andalso
         not
           (has_named_claset_rule
             (persistent_iff_rule_name persistent_name "dest")) andalso
         not
           (has_iff_rewrite persistent_name (BasicProvers.srw_ss ())) andalso
         not
           (has_extension_iff_rewrite persistent_name
              (clasimpLib.clasimp_ss ()))
       end)

(* The same theorem declared [iff] reaches the term first and leaves the
   subject in a form its own rule no longer addresses. *)
val _ =
  check
    ("an [iff_bottom_up] rewrite waits for a rule about the subject",
     fn () =>
       let
         val term = ``~clasimp_bu_wrap (clasimp_bu_step m)``
       in
         aconv
           (with_bottom_up "clasimp_bottom_up_masked"
              (fn () => clasimp_bu_normalise term))
           boolSyntax.T andalso
         aconv
           (with_plain_iff "clasimp_bottom_up_as_iff"
              (fn () => clasimp_bu_normalise term))
           ``clasimp_bu_view (clasimp_bu_step m)``
       end)

val _ =
  check
    ("child-first traversal handles the same subject rewrite",
     fn () =>
       let
         val term = ``~clasimp_bu_wrap (clasimp_bu_step m)``
       in
         aconv
           (with_bottom_up "clasimp_child_bottom_up"
              (fn () => clasimp_bu_child_normalise term))
           boolSyntax.T andalso
         aconv
           (with_plain_iff "clasimp_child_plain_iff"
              (fn () => clasimp_bu_child_normalise term))
           boolSyntax.T
       end)

val _ =
  check
    ("an [iff_bottom_up] rewrite reduces a subject no rule addresses",
     fn () =>
       aconv
         (with_bottom_up "clasimp_bottom_up_bare"
            (fn () => clasimp_bu_normalise ``~clasimp_bu_wrap v``))
         ``clasimp_bu_view v``)

(* The same order for a rewrite a single invocation installs rather than
   a declaration: added plainly it reaches the term first and leaves the
   subject in a form the rule about that subject's head no longer
   addresses. *)
val clasimp_bu_head_ss = simpLib.++
  (BasicProvers.srw_ss (), simpLib.rewrites [clasimp_bu_head])

fun clasimp_bu_reduce_with simp_conv ss term =
  boolSyntax.rhs (concl (Conv.QCONV (simp_conv ss []) term))
val clasimp_bu_reduce = clasimp_bu_reduce_with simpLib.SIMP_CONV
val clasimp_bu_reduce_ext = clasimp_bu_reduce_with simpLib.SIMP_CONV

val _ =
  check
    ("a rewrite installed for one invocation waits the same way",
     fn () =>
       let
         val term = ``~clasimp_bu_wrap (clasimp_bu_step m)``
       in
         aconv
           (clasimp_bu_reduce_ext
              (simpLib.++
                 (clasimp_bu_head_ss,
                  clasimpLib.normalised_subject_fragment [clasimp_bu_rule]))
              term)
           boolSyntax.T andalso
         aconv
           (clasimp_bu_reduce
              (simpLib.++ (clasimp_bu_head_ss,
                                simpLib.rewrites [clasimp_bu_rule]))
              term)
           ``clasimp_bu_view (clasimp_bu_step m)``
       end)

val _ =
  check
    ("a rewrite installed for one invocation reduces a bare subject",
     fn () =>
       aconv
         (clasimp_bu_reduce_ext
            (simpLib.++
               (clasimp_bu_head_ss,
                clasimpLib.normalised_subject_fragment [clasimp_bu_rule]))
            ``~clasimp_bu_wrap v``)
         ``clasimp_bu_view v``)

val _ =
  check
    ("a bottom-up equation uses the available condition depth",
     fn () =>
       let
         val rule = Thm.DISCH ``force_kA`` (Drule.SPEC_ALL force_kB_def)
         val subject = ``force_kB n``
         val layer = clasimpLib.normalised_subject_fragment [rule]
         fun reduce depth facts =
           let val ss = simpLib.++ (boolSimps.bool_ss,layer)
           in
             clasimp_bu_reduce
               (simpLib.set_cond_depth depth
                  (simpLib.++ (ss,simpLib.rewrites facts))) subject
           end
       in
         aconv (reduce 1 [force_kA_def]) boolSyntax.T andalso
         aconv (reduce 0 [force_kA_def]) subject andalso
         aconv (reduce 1 []) subject
       end)

val _ =
  check
    ("bottom-up conditions do not nest under another rewrite condition",
     fn () =>
       let
         val inner = Drule.SPEC_ALL force_kB_def
         val outer = Thm.DISCH ``force_kB 0`` (Drule.SPEC_ALL force_kE_def)
         val subject = ``force_kE 1 2``
         fun reduce rule =
           let
             val base = simpLib.++ (boolSimps.bool_ss,
               simpLib.rewrites [force_kA_def,outer])
             val ss = simpLib.++ (base,
               clasimpLib.normalised_subject_fragment [rule])
           in
             clasimp_bu_reduce (simpLib.set_cond_depth 2 ss) subject
           end
       in
         aconv (reduce (Thm.DISCH ``force_kA`` inner)) subject andalso
         aconv (reduce inner) boolSyntax.T
       end)

val _ =
  check
    ("a repeated condition pays for each use of a counted rewrite",
     fn () =>
       let
         val rule = Thm.DISCH ``force_kA`` (Drule.SPEC_ALL force_kB_def)
         val goal = ``(h:bool -> bool -> bool) (force_kB m) (force_kB n)``
         val expected = ``h T (force_kB n) : bool``
         val once = BoundedRewrites.Once force_kA_def
         fun check_layer layer =
           let
             val base = simpLib.++ (boolSimps.bool_ss,layer)
             val ss = simpLib.set_subgoaler #recurse base
             fun test ss args result =
               leaves_term result (clasimpLib.asm_full_simp ss args) ([],goal)
           in
             test ss [once] expected andalso
             test (simpLib.++ (ss,simpLib.rewrites [once])) [] expected andalso
             test ss [force_kA_def] ``h T T : bool``
           end
       in
         List.all check_layer
           [simpLib.rewrites [rule],
            clasimpLib.normalised_subject_fragment [rule]]
       end)

val _ =
  check
    ("an assumed fragment counts uses inside a rewrite condition",
     fn () =>
       let
         val inner = Thm.DISCH ``force_kA`` (Drule.SPEC_ALL force_kB_def)
         val outer = Thm.DISCH ``force_kB m <=> force_kB n``
                       (Drule.SPEC_ALL force_kE_def)
         val base = simpLib.++ (boolSimps.bool_ss,simpLib.rewrites [inner])
         val layer = clasimpLib.normalised_subject_fragment [outer]
         val ss = simpLib.set_cond_depth 2 (simpLib.++ (base,layer))
         val step = clasimpLib.asm_full_simp
                      (simpLib.set_subgoaler #recurse ss)
         val arg = simpLib.SF (simpLib.named_rewrites "condition_uses"
                     [BoundedRewrites.Once force_kA_def])
         val subject = ``force_kE 1 2``
         val goal = ([concl arg],subject)
       in
         leaves [goal] (step []) goal andalso
         leaves [goal] (step []) ([],boolSyntax.mk_imp (concl arg,subject))
       end)

val _ =
  check
    ("a bottom-up fragment with an invalid rule declines reduction",
     fn () =>
       let
         val term = ``~clasimp_bu_wrap v``
         val fragment = clasimpLib.normalised_subject_fragment
           [clasimp_bu_rule, boolTheory.TRUTH]
         val simpset = simpLib.++ (BasicProvers.srw_ss (), fragment)
       in
         aconv (clasimp_bu_reduce_ext simpset term) term
       end)

(* [simp_bottom_up] is the same order without the claset halves: a law the
   source declares [simp] and not [iff] may not seed the reasoner. *)
fun with_simp_bottom_up name body =
  with_declaration ("simp_bottom_up", clasimpLib.remove_simp_bottom_up)
    name body

val _ =
  check
    ("a [simp_bottom_up] rewrite waits for a rule about the subject",
     fn () =>
       aconv
         (with_simp_bottom_up "clasimp_simp_bottom_up_masked"
            (fn () => clasimp_bu_normalise
                        ``~clasimp_bu_wrap (clasimp_bu_step m)``))
         boolSyntax.T andalso
       aconv
         (with_simp_bottom_up "clasimp_simp_bottom_up_bare"
            (fn () => clasimp_bu_normalise ``~clasimp_bu_wrap v``))
         ``clasimp_bu_view v``)

val _ =
  check
    ("Theorem [simp_bottom_up] declares no claset rule and " ^
     "remove_simp_bottom_up retracts the rewrite",
     fn () =>
       let
         val local_name = "clasimp_simp_bottom_up_attribute_test"
         val persistent_name =
           KernelSig.name_toString (ThmSetData.toKName local_name)
         val _ =
           boolLib.save_thm
             (local_name ^ "[simp_bottom_up]", clasimp_bu_rule)
         val declared =
           has_iff_rewrite persistent_name (BasicProvers.srw_ss ()) andalso
           has_extension_iff_rewrite persistent_name (clasimpLib.clasimp_ss ())
         val claset_rules =
           List.exists
             (fn suffix =>
                has_named_claset_rule
                  (persistent_iff_rule_name persistent_name suffix))
             ["intro", "dest", "elim"]
         val _ = clasimpLib.remove_simp_bottom_up local_name
       in
         declared andalso not claset_rules andalso
         not (has_iff_rewrite persistent_name (BasicProvers.srw_ss ())) andalso
         not (has_extension_iff_rewrite persistent_name
                (clasimpLib.clasimp_ss ()))
       end)

(* [clasimp_simp] is a rewrite of this layer's simpset alone.  The pair
   below is the shape it is for: a membership read as a lookup, and a
   lookup defined by the membership, each the other's reverse. *)
val clasimp_cs_member_def =
  new_definition
    ("clasimp_cs_member_def",
     ``clasimp_cs_member (s : num -> bool) n = s n``)

val clasimp_cs_lookup_def =
  new_definition
    ("clasimp_cs_lookup_def",
     ``clasimp_cs_lookup (s : num -> bool) n =
         if s n then SOME n else NONE``)

val clasimp_cs_reading =
  Tactical.prove
    (``!s n. clasimp_cs_member s n <=> ?m. clasimp_cs_lookup s n = SOME m``,
     bossLib.simp [clasimp_cs_member_def, clasimp_cs_lookup_def])

val clasimp_cs_lookup_member =
  Tactical.prove
    (``!s n. clasimp_cs_lookup s n =
             if clasimp_cs_member s n then SOME n else NONE``,
     Rewrite.REWRITE_TAC [clasimp_cs_member_def, clasimp_cs_lookup_def])

fun with_clasimp_simp name body =
  let
    val _ = boolLib.save_thm (name ^ "[clasimp_simp]", clasimp_cs_reading)
    val result = body () handle e => (clasimpLib.remove_clasimp_simp name;
                                      raise e)
    val _ = clasimpLib.remove_clasimp_simp name
  in
    result
  end

fun clasimp_cs_reads ss =
  aconv
    (boolSyntax.rhs (concl (Conv.QCONV (simpLib.SIMP_CONV ss [])
                   ``clasimp_cs_member s n``)))
    ``?m. clasimp_cs_lookup s n = SOME m``

val _ =
  check
    ("Theorem [clasimp_simp] reaches clasimp_ss and not srw_ss, and " ^
     "remove_clasimp_simp retracts it",
     fn () =>
       let
         val declared =
           with_clasimp_simp "clasimp_cs_attribute_test"
             (fn () =>
                clasimp_cs_reads (clasimpLib.clasimp_ss ()) andalso
                not (clasimp_cs_reads (BasicProvers.srw_ss ())))
       in
         declared andalso
         not (clasimp_cs_reads (clasimpLib.clasimp_ss ()))
       end)

(* A plain simp given the lookup's definition never meets the reading,
   and AUTO given it sets the reading aside, which would undo it. *)
val clasimp_cs_goal : term list * term =
  ([], ``clasimp_cs_lookup s n = SOME m ==> clasimp_cs_member s n``)

val _ =
  check
    ("a [clasimp_simp] rewrite yields to a supplied rewrite it would undo",
     fn () =>
       with_clasimp_simp "clasimp_cs_yields_test"
         (fn () =>
            List.all
              (fn tactic =>
                 (case autoTestTimeout.apply (Time.fromSeconds 20)
                         (fn () => test_valid tactic clasimp_cs_goal) ()
                  of ([], _) => true
                   | _ => false)
                 handle autoTestTimeout.TIMEOUT _ => false | HOL_ERR _ => false)
              [bossLib.simp [clasimp_cs_lookup_member],
               clasimpLib.AUTO_TAC [clasetLib.Simp clasimp_cs_lookup_member],
               clasimpLib.CLARSIMP_TAC
                 [clasetLib.Simp clasimp_cs_lookup_member]]))

(* The rewrites that undo a declaration need not be one supplied rewrite:
   the lookup's definition may be in the context's srw_ss, or supplied as
   a chain of two through a constant of its own. *)
val clasimp_cs_chain_def =
  new_definition
    ("clasimp_cs_chain_def",
     ``clasimp_cs_chain (s : num -> bool) n = clasimp_cs_lookup s n``)

val clasimp_cs_lookup_chain =
  Tactical.prove
    (``!s n. clasimp_cs_lookup s n = clasimp_cs_chain s n``,
     Rewrite.REWRITE_TAC [clasimp_cs_chain_def])

val clasimp_cs_chain_member =
  Tactical.prove
    (``!s n. clasimp_cs_chain s n =
             if clasimp_cs_member s n then SOME n else NONE``,
     Rewrite.REWRITE_TAC [clasimp_cs_chain_def, clasimp_cs_lookup_member])

fun clasimp_cs_closes tactic =
  (case autoTestTimeout.apply (Time.fromSeconds 20)
          (fn () => test_valid tactic clasimp_cs_goal) () of
       ([], _) => true
     | _ => false)
  handle autoTestTimeout.TIMEOUT _ => false | HOL_ERR _ => false

val _ =
  check
    ("a [clasimp_simp] rewrite yields to the context's rewrite that " ^
     "undoes it",
     fn () =>
       with_clasimp_simp "clasimp_cs_ambient_test"
         (fn () =>
            BasicProvers.with_simpset_updates
              (fn ss =>
                 simpLib.++ (ss, simpLib.rewrites [clasimp_cs_lookup_member]))
              (fn () =>
                 clasimp_cs_closes (clasimpLib.AUTO_TAC []) andalso
                 clasimp_cs_closes (clasimpLib.CLARSIMP_TAC []))
              ()))

val _ =
  check
    ("a [clasimp_simp] rewrite yields to a supplied chain that undoes it",
     fn () =>
       with_clasimp_simp "clasimp_cs_chain_test"
         (fn () =>
            List.all
              (fn tactic =>
                 clasimp_cs_closes
                   (tactic
                      [clasetLib.Simp clasimp_cs_lookup_chain,
                       clasetLib.Simp clasimp_cs_chain_member]))
              [clasimpLib.AUTO_TAC, clasimpLib.CLARSIMP_TAC]))

(* The matcher the reducer uses.  A law stated as a higher-order pattern --
   Isabelle's miniscoping laws read a quantifier's body as [P x] -- fires
   on a body that is not literally a variable applied to the bound one only
   if the reducer matches the way the simplifier's own rewrites do. *)
val clasimp_bu_higher_order =
  Tactical.prove
    (``!P Q. (!x:num. P x ==> Q) <=> ((?x:num. P x) ==> Q)``,
     Rewrite.REWRITE_TAC [boolTheory.LEFT_FORALL_IMP_THM])

val _ =
  check
    ("a bottom-up rewrite is matched as a higher-order pattern",
     fn () =>
       aconv
         (clasimp_bu_reduce_ext
            (simpLib.++
               (BasicProvers.srw_ss (),
                clasimpLib.normalised_subject_fragment
                  [clasimp_bu_higher_order]))
            ``!n:num.
                clasimp_bu_wrap (clasimp_bu_step n) ==> clasimp_bu_probe``)
         ``(?n:num. clasimp_bu_wrap (clasimp_bu_step n)) ==>
           clasimp_bu_probe``)

fun tyinfo_named tyop =
  case List.filter
    (fn tyi => #2 (TypeBasePure.ty_name_of tyi) = tyop)
    (TypeBase.elts ()) of
      [tyi] => tyi
    | _ => raise Fail ("missing or ambiguous TypeBase entry for " ^ tyop)

fun rules_named name =
  List.filter
    (fn (_, (name', _)) => name = name')
    (clasetLib.rules_of (clasetLib.the_claset ()))

val constructor_sintro_spec =
  {kind = clasetRules.Intro, safe = true, prio = NONE}

fun constructor_rule_names tyi index =
  let
    val (thy, tyop) = TypeBasePure.ty_name_of tyi
    val base =
      "__claset_tyinfo_" ^ thy ^ "_" ^ tyop ^
      "_inject_" ^ Int.toString index
  in
    {dest = base ^ "_dest", intro = base ^ "_intro"}
  end

fun has_constructor_intro tyi index =
  let
    val {intro, ...} = constructor_rule_names tyi index
  in
    case rules_named intro of
        [(spec, _)] => same_spec spec constructor_sintro_spec
      | _ => false
  end

val hook_tyinfo = tyinfo_named "clasimp_hook_after_load"
val list_tyinfo = tyinfo_named "list"

val _ =
  check
    ("constructor intro arrives through the post-load TypeBase hook",
     fn () => has_constructor_intro hook_tyinfo 0)

val _ =
  check
    ("constructor intro arrives through the TypeBase catch-up sweep",
     fn () => has_constructor_intro list_tyinfo 0)

val _ =
  check
    ("constructor intros do not duplicate TypeBase injectivity rules",
     fn () =>
       let
         val {dest, intro} = constructor_rule_names hook_tyinfo 0
       in
         length (rules_named dest) = 1 andalso
         length (rules_named intro) = 1
       end)

val {intro = hook_intro_name, ...} =
  constructor_rule_names hook_tyinfo 0

val (hook_intro_spec, (_, hook_intro_theorem)) =
  case rules_named hook_intro_name of
      [rule] => rule
    | _ => raise Fail "missing constructor intro"

val component_equality =
  CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES)

val component_equality_cs =
  add_sintros
    [("clasimp-component-equality", component_equality),
     ("clasimp-component-reflexivity", boolTheory.EQ_REFL)]
    clasetLib.empty_cs

val constructor_intro_cs =
  clasetLib.add_rule hook_intro_spec
    (hook_intro_name, hook_intro_theorem) component_equality_cs

val constructor_intro_goal : Abbrev.goal =
  ([],
   ``ClasimpHookAfter (~F) clasimp_hook_b =
     ClasimpHookAfter T clasimp_hook_b``)

fun constructor_safe cs =
  NTactical.DETERM (classicalLib.CS_SAFE_TAC cs)

val _ =
  check
    ("classical search cannot prove constructor equality without the intro",
     fn () =>
       tactic_fails
         (constructor_safe component_equality_cs)
         constructor_intro_goal)

val _ =
  check
    ("classical search proves constructor equality with the new intro",
     fn () =>
       valid_closes
         (constructor_safe constructor_intro_cs)
         constructor_intro_goal)

val _ =
  check
    ("the base claset proves constructor equality with its safe intro",
     fn () =>
       valid_closes
         (constructor_safe (clasetLib.the_claset ()))
         constructor_intro_goal)

val double_negation = #1 (directions (CONJUNCT1 boolTheory.NOT_CLAUSES))

val marker_rule_cases :
    (string * thm * clasetRules.rulespec) list =
  [("SIntro", clasetLib.SIntro boolTheory.AND_INTRO_THM,
    {kind = clasetRules.Intro, safe = true, prio = NONE}),
   ("Intro", clasetLib.Intro boolTheory.AND_INTRO_THM,
    {kind = clasetRules.Intro, safe = false, prio = NONE}),
   ("SElim", clasetLib.SElim boolTheory.OR_ELIM_THM,
    {kind = clasetRules.Elim, safe = true, prio = NONE}),
   ("Elim", clasetLib.Elim boolTheory.OR_ELIM_THM,
    {kind = clasetRules.Elim, safe = false, prio = NONE}),
   ("SDest", clasetLib.SDest double_negation,
    {kind = clasetRules.Dest, safe = true, prio = NONE}),
   ("Dest", clasetLib.Dest double_negation,
    {kind = clasetRules.Dest, safe = false, prio = NONE})]

fun claset_marker_routed (_, marker, expected_spec) =
  let
    fun inspect cs _ simp_args =
      case (clasetLib.rules_of cs, simp_args) of
          ([(spec, _)], []) =>
            if same_spec spec expected_spec then Tactical.ALL_TAC
            else Tactical.NO_TAC
        | _ => Tactical.NO_TAC
    val tactic =
      local_clasimp inspect clasetLib.empty_cs simpLib.empty_ss [marker]
  in
    probe_goal tactic
  end

val _ =
  check
    ("argument processor routes every claset theorem marker",
     fn () => List.all claset_marker_routed marker_rule_cases)

val _ =
  check
    ("argument processor consumes Del in the claset partition",
     fn () =>
       let
         val base =
           add_sintros
             [("clasimp-delete", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         fun inspect cs _ simp_args =
           if null (clasetLib.rules_of cs) andalso null simp_args
           then Tactical.ALL_TAC
           else Tactical.NO_TAC
         val tactic =
           local_clasimp inspect base simpLib.empty_ss
             [clasetLib.Del "clasimp-delete"]
       in
         probe_goal tactic
       end)

val _ =
  check
    ("Simp marker adds its theorem to the invocation simpset",
     fn () =>
       let
         fun simplify _ ss simp_args =
           simpLib.SIMP_TAC ss simp_args
         val tactic =
           local_clasimp simplify clasetLib.empty_cs simpLib.empty_ss
             [clasetLib.Simp
                (CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES))]
       in
         valid_closes tactic ([], ``~F``)
       end)

(* [inj_onD]'s shape.  HOL4's rewrite preparation refuses a bare-variable
   left-hand side and rewrites the conclusion to T instead, existentially
   closing the condition variables the conclusion does not carry
   (src/simp/src/Cond_rewr.sml), so the prepared rewrite matches every
   equation in the goal and nothing determines its condition: the simpset
   is not where this fact can reach a goal.  The invocation declares it as
   an unsafe destruction rule instead. *)
local
  (* [inj_onD]'s own form: the premises are separate, which is what lets a
     destruction rule fire on the first of them. *)
  val undetermined_fact =
    Tactical.prove
      (``!f s t x y.
           INJ f s t ==> x IN s ==> y IN s ==> (f x = f y) ==> (x = y)``,
       Tactical.THEN
         (Rewrite.REWRITE_TAC [pred_setTheory.INJ_DEF],
          Tactical.THEN
            (Tactical.REPEAT Tactic.STRIP_TAC, Tactic.RES_TAC)))
  val undetermined_goal : Abbrev.goal =
    ([``INJ (undetermined_f : 'a -> 'b) undetermined_s undetermined_t``,
      ``(undetermined_x : 'a) IN undetermined_s``,
      ``(undetermined_y : 'a) IN undetermined_s``,
      ``(undetermined_f : 'a -> 'b) undetermined_x =
          undetermined_f undetermined_y``],
     ``(undetermined_x : 'a) = undetermined_y``)
in

(* The rewrite that cannot fire is not merely inert: it matches every
   equation and calls the solver on an existential at each, and the search
   that carries it does not come back, so a regression here stops the
   suite rather than failing a row. *)

val _ =
  check
    ("a simp argument no rewrite of which can fire reaches the search",
     fn () =>
       valid_closes
         (clasimpLib.FORCE_TAC [clasetLib.Simp undetermined_fact])
         undetermined_goal)

(* The argument is what closes it: the ambient context does not. *)
val _ =
  check
    ("the goal that argument closes is not closed without it",
     fn () => tactic_fails (clasimpLib.FORCE_TAC []) undetermined_goal)

end

(* The tableau search runs in slices of a budget, and a slice can end
   while the search retries a split: it must go on from there, and a
   failure must be an HOL_ERR, which a following tactic can take over. *)
val _ = new_constant ("slice_pc", ``:num -> bool``)
val _ =
  check
    ("FORCE_TAC leaves a goal it cannot prove to the next tactic",
     fn () =>
       let
         val goal =
           ([``slice_pc 0``, ``~slice_pc 5``, ``slice_pc 2 \/ slice_pc 3``],
            ``?n. slice_pc n /\ slice_pc (n + 1) /\ n < 3``)
       in
         case residual
                (Tactical.ORELSE (clasimpLib.FORCE_TAC [], Tactical.ALL_TAC))
                goal of
             [left] => same_goal (left, goal)
           | _ => false
       end)

(* Irrelevant assumptions move the end of a slice about the search, and
   the goal must be proved wherever it falls. *)
val _ =
  check
    ("FORCE_TAC proves a goal wherever its tableau search is cut",
     fn () =>
       let
         val goals =
           [“(!y:'a. R c c ==> f z IN {s:'a | s IN B /\ s IN B} /\ z IN A) ==>
             c IN A ==>
             ?x. (x IN A ==> f x IN A) /\ (x IN A ==> z IN A)”,
            “(!y:'a. (z IN B ==> y IN {s | s = z}) <=> y IN B) ==>
             c IN B ==> c IN A ==> c IN A /\ z IN {s | s = c}”]
         val z = mk_var ("z", alpha)
         fun irrelevant i =
           mk_comb (mk_var ("Z" ^ Int.toString i, alpha --> bool), z)
         fun padded n goal = (List.tabulate (n, irrelevant), goal)
         fun proves n =
           List.all (closes (clasimpLib.FORCE_TAC []) o padded n) goals
       in
         List.all proves (List.tabulate (30, fn n => n))
       end)

(* The other half of an undetermined condition variable.  [EVERY2_LENGTH]
   does carry a left-hand side to match -- [LENGTH l1 = LENGTH l2] -- and
   only its relation is undetermined, so the prepared rewrite is one the
   simpset can hold; what it needs is the witness the assumption names.
   [LIST_REL_APPEND_EQ] asks for that length equation as its own
   condition, which is where Isabelle's proof of [list_all2_appendI]
   sends it. *)
local
  val lifted_goal : Abbrev.goal =
    ([], ``!relation a b c d.
             LIST_REL relation a b ==> LIST_REL relation c d ==>
             LIST_REL relation (a ++ c) (b ++ d)``)
  val lifting_arguments =
    [clasetLib.Simp listTheory.LIST_REL_APPEND_EQ,
     clasetLib.Simp listTheory.EVERY2_LENGTH]
in

val _ =
  check
    ("a condition variable the left-hand side leaves open is read off " ^
     "an assumption",
     fn () => valid_closes (clasimpLib.AUTO_TAC lifting_arguments)
                lifted_goal)

(* The arguments are what close it; neither is ambient. *)
val _ =
  check
    ("the goal those arguments close is not closed without them",
     fn () => not (valid_closes (clasimpLib.AUTO_TAC []) lifted_goal))

end

(* The same witness, once the simpset has miniscoped the closure it sits
   in.  The closed condition is a conjunction over the rewrite's premises,
   and Isabelle's [ex_simps] -- ambient there, declared here -- leaves the
   quantifier over the one conjunct its variable occurs in, which is not
   where the assumption naming the witness can be read off.  The law is
   declared below in the form the seeds declare it; neither the goal nor
   the rule is a benchmark entry. *)
local
  val clasimp_pull_p_def =
    new_definition
      ("clasimp_pull_p_def", ``clasimp_pull_p (n:num) <=> (n MOD 2 = 0)``)
  val clasimp_pull_q_def =
    new_definition
      ("clasimp_pull_q_def", ``clasimp_pull_q (n:num) <=> clasimp_pull_p n``)
  val clasimp_pull_link_def =
    new_definition
      ("clasimp_pull_link_def",
       ``clasimp_pull_link (r:num -> num -> bool) x y <=> r x y``)
  (* Two premises, so that the closure is a conjunction, and a relation the
     conclusion does not carry, so that there is a witness to name at all:
     the conclusion determines the subject and nothing else. *)
  val clasimp_pull_fact =
    Tactical.prove
      (``!relation x y.
           (!a b. relation (a:num) (b:num) ==> clasimp_pull_p a) ==>
           clasimp_pull_link relation x y ==> clasimp_pull_q x``,
       Tactical.THEN
         (Rewrite.REWRITE_TAC [clasimp_pull_q_def, clasimp_pull_link_def],
          Tactical.THEN
            (Tactical.REPEAT Tactic.STRIP_TAC,
             Tactical.THEN (Tactic.RES_TAC, Rewrite.ASM_REWRITE_TAC []))))
  (* The assumption that names the witness is the goal's own antecedent, as
     it is in the corpus: the traversal has it in context only once it has
     descended through the quantifiers and the implication, and by then the
     condition has been left to the reducer. *)
  val clasimp_pull_goal : Abbrev.goal =
    ([``!a b. (clasimp_pull_r : num -> num -> bool) a b ==>
              clasimp_pull_p a``],
     ``!x y. clasimp_pull_link clasimp_pull_r x y ==> clasimp_pull_q x``)
  (* A theory holds each name once, so each declaration takes its own. *)
  fun with_miniscoping local_name body =
    let
      val _ =
        boolLib.save_thm
          (local_name ^ "[simp_bottom_up]", boolTheory.RIGHT_EXISTS_AND_THM)
      val result =
        body ()
        handle e => (clasimpLib.remove_simp_bottom_up local_name; raise e)
      val _ = clasimpLib.remove_simp_bottom_up local_name
    in
      result
    end
  fun closes local_name arguments =
    with_miniscoping local_name
      (fn () =>
         valid_closes
           (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) arguments)
           clasimp_pull_goal)
in

val _ =
  check
    ("a witness the simpset has miniscoped out of reach is still read " ^
     "off an assumption",
     fn () => closes "clasimp_pull_supplied" [clasimp_pull_fact])

(* The argument is what closes it: the assumptions alone do not. *)
val _ =
  check
    ("the goal that argument closes is not closed without it",
     fn () => not (closes "clasimp_pull_bare" []))

end

(* How a citation reaches the search.  An implication becomes a rule of
   the invocation claset and is kept out of the assumptions; both routes
   close the goal below, so what the routing changes is how much search
   that takes.  Reached as an assumption, the fact is taken apart a
   quantifier and an implication at a time; reached as a rule it is one
   application.  The work meter is the measurement, not the clock.

   The predicates are defined here and declared nowhere, and neither the
   rule nor the goal is a benchmark entry.  Their heads have to be
   constants: a rule concluding an applied variable is indexed under no
   constant and reaches nothing, which is a fact about the rule net and
   not about the routing. *)
local
  val routing_ord_def =
    new_definition
      ("routing_ord_def", ``routing_ord (r : 'a -> 'a -> bool) <=> T``)
  val routing_srt_def =
    new_definition
      ("routing_srt_def",
       ``routing_srt (r : 'a -> 'a -> bool) (x : 'a) <=> T``)
  val routing_dst_def =
    new_definition ("routing_dst_def", ``routing_dst (x : 'a) <=> T``)
  val routing_same_def =
    new_definition
      ("routing_same_def", ``routing_same (x : 'a) (y : 'a) <=> T``)
  (* Five premises, so that the assumption route has something to peel:
     the rule's own subjects are determined by the premises and not by
     its conclusion. *)
  val routing_fact =
    Tactical.prove
      (``!r x y.
           routing_ord r ==>
           routing_srt r x ==> routing_srt r y ==>
           routing_dst x ==> routing_dst y ==>
           routing_same x y``,
       Rewrite.REWRITE_TAC [routing_same_def])
  val routing_goal : Abbrev.goal =
    ([``routing_ord (routing_le : 'a -> 'a -> bool)``,
      ``routing_srt (routing_le : 'a -> 'a -> bool) (routing_a : 'a)``,
      ``routing_srt (routing_le : 'a -> 'a -> bool) (routing_b : 'a)``,
      ``routing_dst (routing_a : 'a)``,
      ``routing_dst (routing_b : 'a)``],
     ``routing_same (routing_a : 'a) (routing_b : 'a)``)
  fun search tactic =
    searchWork.measure (fn () => valid_closes tactic routing_goal)
in

val _ =
  check
    ("a supplied implication shortens the search it is given to",
     fn () =>
       let
         val (assumed_closed, assumed_work) =
           search
             (Tactical.THEN
                (Tactic.ASSUME_TAC routing_fact, classicalLib.FAST_TAC []))
         val (supplied_closed, supplied_work) =
           search (classicalLib.FAST_TAC [routing_fact])
       in
         assumed_closed andalso supplied_closed andalso
         #expansions supplied_work < #expansions assumed_work
       end)

end

val generic_simp_markers =
  [markerLib.AC boolTheory.AND_CLAUSES boolTheory.OR_CLAUSES,
   markerLib.Cong boolTheory.AND_CLAUSES,
   simpLib.Split boolTheory.OR_CLAUSES,
   markerLib.Excl "clasimp-selftest",
   markerLib.ExclSF "clasimp-selftest",
   markerLib.FRAG "clasimp-selftest",
   markerLib.mk_Req0 boolTheory.TRUTH,
   markerLib.mk_ReqD boolTheory.TRUTH,
   BoundedRewrites.Once boolTheory.TRUTH,
   BoundedRewrites.Ntimes boolTheory.IMP_CLAUSES 2,
   markerLib.NoAsms,
   markerLib.IgnAsm [QUOTE "clasimp_ignored"]]

val _ =
  check
    ("argument processor preserves every generic simp control",
     fn () =>
       let
         fun inspect cs _ simp_args =
           if null (clasetLib.rules_of cs) andalso
              ListPair.allEq (fn (left, right) => same_thm left right)
                (simp_args, generic_simp_markers)
           then Tactical.ALL_TAC
           else Tactical.NO_TAC
         val tactic =
           local_clasimp inspect clasetLib.empty_cs simpLib.empty_ss
             generic_simp_markers
       in
         probe_goal tactic
       end)

val _ =
  check
    ("Once reaches the simp argument list without being unwrapped",
     fn () =>
       let
         val once = BoundedRewrites.Once boolTheory.IMP_CLAUSES
         fun inspect _ _ [theorem] =
               let val (payload, bound) =
                 BoundedRewrites.DEST_BOUNDED theorem
               in
                 if bound = 1 andalso
                    same_thm payload boolTheory.IMP_CLAUSES
                 then Tactical.ALL_TAC
                 else Tactical.NO_TAC
               end
           | inspect _ _ _ = Tactical.NO_TAC
         val tactic =
           local_clasimp inspect clasetLib.empty_cs simpLib.empty_ss [once]
       in
         probe_goal tactic
       end)

val _ =
  check
    ("plain theorems are inserted before the clasimp script",
     fn () =>
       let
         val fact = Thm.REFL ``clasimp_insert_x:'a``
         fun leave_residue _ _ _ = Tactical.ALL_TAC
         val tactic =
           local_clasimp leave_residue clasetLib.empty_cs
             simpLib.empty_ss [fact]
       in
         case residual tactic ([], ``clasimp_insert_goal:bool``) of
             [([assumption], _)] => Term.aconv assumption (concl fact)
           | _ => false
       end)

(* A citation that is an implication takes the other route: it is a rule
   of the claset the script is first handed, and the goal it runs on does
   not carry it as well.  The script leaves the goal open, so the call
   reads it again with the implication assumed, and keeps the first
   residual. *)
val _ =
  check
    ("a supplied implication reaches the script as a rule instead",
     fn () =>
       let
         val p = ``clasimp_insert_p:bool``
         val fact = DISCH p (ASSUME p)
         val seen = ref ~1
         fun leave_residue cs _ _ =
           (if !seen < 0 then seen := length (clasetLib.rules_of cs)
            else ();
            Tactical.ALL_TAC)
         val tactic =
           local_clasimp leave_residue clasetLib.empty_cs
             simpLib.empty_ss [fact]
       in
         case residual tactic ([], ``clasimp_insert_goal:bool``) of
             [([], _)] => !seen = 1
           | _ => false
       end)

val _ =
  check
    ("Iff marker is temporary and solves through a clasimp tactic",
     fn () =>
       let
         val equivalence =
           CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES)
         val (left, right) =
           boolSyntax.dest_eq (concl equivalence)
         val goal = ([right], left)
         fun search cs ss _ =
           clasimpLib.CS_FASTFORCE_TAC cs ss
         fun tactic controls =
           local_clasimp search clasetLib.empty_cs simpLib.empty_ss controls
         val rules_before =
           length (clasetLib.rules_of (clasetLib.the_claset ()))
         val rewrite_before =
           Conv.QCONV
             (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [])
             iff_test_left
         val unavailable_before =
           tactic_fails (tactic []) goal
         val available =
           valid_closes
             (tactic
               [clasetLib.Iff equivalence]) goal
         val rules_after =
           length (clasetLib.rules_of (clasetLib.the_claset ()))
         val rewrite_after =
           Conv.QCONV
             (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [])
             iff_test_left
       in
         unavailable_before andalso available andalso
         tactic_fails (tactic []) goal andalso
         rules_before = rules_after andalso
         Term.aconv (concl rewrite_before) (concl rewrite_after)
       end)

val _ =
  check
    ("argument processor honors Abbr before partitioning",
     fn () =>
       let
         val name = "clasimp_abbreviated"
         val abbreviated = Term.mk_var (name, Type.bool)
         val proposition = ``clasimp_abbreviation_p:bool``
         val goal =
           ([markerSyntax.mk_abbrev (name, proposition), proposition],
            abbreviated)
         fun accept _ _ _ =
           Tactical.FIRST_ASSUM Tactic.ACCEPT_TAC
         fun tactic controls =
           local_clasimp accept clasetLib.empty_cs simpLib.empty_ss controls
       in
         tactic_fails (tactic []) goal andalso
         valid_closes
           (tactic [markerLib.Abbr [QUOTE name]]) goal
       end)

val wrapper_ss =
  simpLib.++
    (simpLib.clear_rules (clasimpLib.clasimp_ss ()),
     simpLib.rewrites
       [CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES)])

val wrapper_goal : Abbrev.goal = ([], ``~F``)

val wrapper_rungs =
  [("add_simp_wrapper reaches the FAST unsafe rung",
    fn cs => NTactical.DETERM (classicalLib.CS_FAST_TAC cs),
    clasimpLib.add_simp_wrapper),
   ("add_simp_wrapper reaches the bounded depth rung",
    fn cs =>
      NTactical.DETERM
        (classicalLib.CS_DEPTH_SOLVE_TAC {dup = false} 1 cs),
    clasimpLib.add_simp_wrapper),
   ("add_safe_simp_wrapper reaches the SAFE rung",
    fn cs => NTactical.DETERM (classicalLib.CS_SAFE_TAC cs),
    clasimpLib.add_safe_simp_wrapper),
   ("add_safe_simp_wrapper reaches the CLARIFY rung",
    fn cs => NTactical.DETERM (classicalLib.CS_CLARIFY_TAC cs),
    clasimpLib.add_safe_simp_wrapper)]

fun wrapper_rung (name, rung, add_wrapper) =
  check
    (name,
     fn () =>
       tactic_fails (rung clasetLib.empty_cs) wrapper_goal andalso
       valid_closes
         (rung (add_wrapper wrapper_ss [] clasetLib.empty_cs))
         wrapper_goal)

val _ = List.app wrapper_rung wrapper_rungs

val wrapper_control_name =
  {Thy = "clasimpSelftest", Name = "wrapper_control"}

val wrapper_spare_name =
  {Thy = "clasimpSelftest", Name = "wrapper_spare"}

(* An atom the empty claset has no rule for, so that only its own rewrite
   can turn it into T. *)
val wrapper_spare_goal : Abbrev.goal =
  ([], ``EMPTY SUBSET (clasimp_wrapper_set : 'a set)``)

val wrapper_control_ss =
  simpLib.++
    (simpLib.clear_rules (clasimpLib.clasimp_ss ()),
     simpLib.named_rewrites_with_names "clasimp-wrapper-control"
       [(wrapper_control_name,
         CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES)),
        (wrapper_spare_name, pred_setTheory.EMPTY_SUBSET)])

(* [clasimpSelftest] names no loaded theory, and that is the point: the
   explicit [ExclX "rule:..."] control excludes the installed source name
   without interpreting its theory part as a loaded ancestor.

   Failing to close the goal is how the search reports both a control that
   took effect and a control the simp step refused -- [NTactical.LIFT]
   turns the refusal into the same "no result" -- so neither direction is
   asserted on its own.  Each name is excluded in turn, and each run must
   still close the other name's goal: a control that raised, or that never
   reached the embedded simp step, could not close one goal while losing
   the other. *)
val _ =
  check
    ("add_simp_wrapper passes controls to its embedded simp step",
     fn () =>
       let
         fun fast controls =
           NTactical.DETERM
             (classicalLib.CS_FAST_TAC
                (clasimpLib.add_simp_wrapper wrapper_control_ss controls
                   clasetLib.empty_cs))
         val without_control =
           [markerLib.ExclX "rule:clasimpSelftest.wrapper_control"]
         val without_spare =
           [markerLib.ExclX "rule:clasimpSelftest.wrapper_spare"]
       in
         valid_closes (fast []) wrapper_goal andalso
         valid_closes (fast []) wrapper_spare_goal andalso
         valid_closes (fast without_control) wrapper_spare_goal andalso
         tactic_fails (fast without_control) wrapper_goal andalso
         valid_closes (fast without_spare) wrapper_goal andalso
         tactic_fails (fast without_spare) wrapper_spare_goal
       end)

val _ =
  check
    ("re-adding a simp wrapper overwrites its named slot",
     fn () =>
       let
         val inert_ss =
           simpLib.clear_rules (clasimpLib.clasimp_ss ())
         val unsafe_cs =
           clasimpLib.add_simp_wrapper inert_ss []
             (clasimpLib.add_simp_wrapper wrapper_ss []
               clasetLib.empty_cs)
         val safe_cs =
           clasimpLib.add_safe_simp_wrapper inert_ss []
             (clasimpLib.add_safe_simp_wrapper wrapper_ss []
               clasetLib.empty_cs)
         val unsafe =
           NTactical.DETERM (classicalLib.CS_FAST_TAC unsafe_cs)
         val safe =
           NTactical.DETERM (classicalLib.CS_SAFE_TAC safe_cs)
       in
         tactic_fails unsafe wrapper_goal andalso
         tactic_fails safe wrapper_goal
       end)

val _ =
  check
    ("safe simp wrapper preserves rigid engine metavariables",
     fn () =>
       let
         val (meta, store) =
           clasetMeta.new_meta {allow = [], ty = Type.bool}
             clasetMeta.empty
         val target = combinSyntax.mk_I meta
         val node =
           clasetGoal.create (Context.snapshot ())
             {goals = [{params = [], asl = [], w = target}],
              store = store, level = 0}
         val ss =
           simpLib.++
             (simpLib.clear_rules (clasimpLib.clasimp_ss ()),
              simpLib.rewrites [combinTheory.I_THM])
         val cs =
           clasimpLib.add_safe_simp_wrapper ss [] clasetLib.empty_cs
       in
         case seq.cases (clasetStep.safe_step_in (Context.snapshot ())
                           cs (node, 1)) of
             NONE => false
           | SOME ((_, next), _) =>
               (case clasetGoal.goals next of
                    [{w, ...}] =>
                      Term.aconv w meta andalso
                      not
                        (null
                          (clasetMeta.metas_of
                            (clasetGoal.store next) w))
                  | _ => false)
       end)

val force_logic_goals : Abbrev.goal list =
  [([], ``((P ==> Q) /\ P) ==> Q``),
   ([], ``(!x:'a. P x ==> Q x) ==> P a ==> Q a``),
   ([], ``(P \/ Q) ==> (P ==> R) ==> (Q ==> R) ==> R``)]

val force_native_goals : Abbrev.goal list =
  [([], ``MEM (x:'a) (x :: xs)``),
   ([], ``THE (SOME (x:'a)) = x``),
   ([],
    ``((x:'a) IN (s UNION t)) =
      (x IN s \/ x IN t)``)]

val force_goals = force_logic_goals @ force_native_goals

val beta_force_goal : Abbrev.goal =
  ([], ``(\proposition. proposition)
          (((P ==> Q) /\ P) ==> Q)``)

val nested_beta_force_goal : Abbrev.goal =
  ([],
   ``((\left : 'a -> 'b option.
         \right : 'a -> 'b option.
         !key value.
           left key = SOME value ==> right key = SOME value)
       (\query. if query = x then NONE else f query)
       f)``)

val force_tactics =
  [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC []),
   ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC []),
   ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC [])]

fun force_battery (name, tactic) =
  check
    (name ^ " solves logical and set/list/option batteries",
     fn () => List.all (valid_closes tactic) force_goals)

val _ = List.app force_battery force_tactics

(* The rule rewrites [stuck_f B] only once its [x] is known, and the goal
   that settles it is another one.  Beside a negated fact the goal the rule
   leaves has a step, which leads back to it by way of [stuck_f B <> _]. *)
val _ =
  let
    val rule = ``!A (x:num). x IN A ==> (stuck_f A = (stuck_g x : num))``
    val member = ``(y:num) IN B``
    val target = ``(stuck_p : num -> bool) (stuck_f (B : num -> bool))``
    fun goal fact = ([rule, member, fact], target)
    val negated =
      ([rule, member, ``~(stuck_p : num -> bool) (stuck_g (y:num))``],
       boolSyntax.mk_neg target)
    fun rewrites (name, tactic) =
      check
        (name ^ " rewrites with an assumption once a sibling settles it",
         fn () =>
           List.all (valid_closes tactic o goal)
             [``(stuck_p : num -> bool) (stuck_g (y:num))``,
              ``(stuck_p : num -> bool)
                  (stuck_g (y:num) + (stuck_f (B : num -> bool) -
                                      stuck_g y))``] andalso
           valid_closes tactic negated andalso
           tactic_fails tactic
             (goal ``(stuck_p : num -> bool) (stuck_g (z:num))``))
  in
    List.app rewrites force_tactics
  end

(* Several parts, each to be rewritten with an assumption by a value that
   another goal settles.  Which goal comes next decides how much a search
   does for such a proof, and the search in the other order of the goals
   finds these. *)
val _ =
  let
    val rule = ``!A (x:num). x IN A ==> (stuck_f A = (stuck_g x : num))``
    fun set i = mk_var ("B" ^ Int.toString i, ``:num -> bool``)
    fun element i = mk_var ("y" ^ Int.toString i, ``:num``)
    fun member i = ``^(element i) IN ^(set i)``
    fun goal relates indices order =
      (rule ::
       (map member indices @
        map (fn i => relates i ``stuck_g ^(element i) : num``) indices),
       boolSyntax.list_mk_conj
         (map (fn i => relates i ``stuck_f ^(set i) : num``) (order indices)))
    fun by_number i tm =
      ``~(stuck_r : num -> num -> bool) ^(numSyntax.term_of_int i) ^tm``
    fun alike _ tm = ``~(stuck_p : num -> bool) ^tm``
    val four = goal by_number [1, 2, 3, 4] I
    val six = goal alike [1, 2, 3, 4, 5, 6] List.rev
    fun rewrites (name, tactic) =
      (check
         (name ^ " rewrites four parts, each by an assumption of its own",
          fn () => valid_closes tactic four);
       check
         (name ^ " rewrites six parts, each by an assumption of its own",
          fn () => valid_closes tactic six))
  in
    List.app rewrites
      [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC []),
       ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC [])]
  end

(* A value of [x] might let a simplification help with [stuck_n x], and the
   goal beside it has solutions without end: the search among them ends. *)
val _ =
  let
    val all_def = new_definition ("stuck_all_def", ``stuck_all (n:num) = T``)
    fun holds goal = Tactical.prove (goal, Rewrite.REWRITE_TAC [all_def])
    val rules =
      map (clasetLib.Intro o holds)
        [``stuck_all 0``, ``!n. stuck_all n ==> stuck_all (SUC n)``]
    fun ends (name, tactic) =
      check
        (name ^ " ends its search beside a stuck goal",
         fn () =>
           autoTestTimeout.apply (Time.fromSeconds 30)
             (fn () =>
                tactic_fails (tactic rules)
                  ([], ``?x. stuck_n x /\ stuck_all x``)) ()
           handle autoTestTimeout.TIMEOUT _ => false)
  in
    List.app ends
      [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
       ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC)]
  end

val _ =
  check
    ("FORCE_TAC restores a beta-normalized target",
     fn () =>
       List.all
         (valid_closes (clasimpLib.FORCE_TAC []))
         [beta_force_goal, nested_beta_force_goal])

val _ =
  check
    ("AUTO_TAC restores an eta-normalized target",
     fn () =>
       case test_valid (clasimpLib.AUTO_TAC [])
              ([], ``(\value : bool. predicate value) = predicate``) of
           ([], validation) => (ignore (validation []); true)
         | _ => false)

(* Isabelle's higher-order patterns are matched modulo eta, so a rewrite
   rule about a partial application fires on a goal spelled as its
   eta-expansion.  HOL4 matches up to alpha and beta only, so the
   clasimpset carries ETA_ss to contract the goal first.  The rule is
   assumed here rather than taken from a seed, and it is handed to the
   simpset rather than to a tactic, because a search that sees the rule
   as an assumption closes such a goal without any eta step -- it is the
   rewriting that stops at the mismatch. *)
val eta_matching_rule =
  Thm.ASSUME
    ``!start count. EVERY eta_matching_p (GENLIST ($+ start) count)``

val eta_matching_goal =
  ``EVERY eta_matching_p (GENLIST (\offset. eta_matching_base + offset) len)``

val _ =
  check
    ("the clasimpset matches a rule across an eta step",
     fn () =>
       let
         val rewritten =
           simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [eta_matching_rule]
             eta_matching_goal
       in
         Term.aconv (boolSyntax.rhs (Thm.concl rewritten)) boolSyntax.T
       end
       handle Conv.UNCHANGED => false)

val transport_p_def =
  new_definition
    ("transport_p_def", ``transport_p (n:num) <=> n = 0``)
val transport_q_def =
  new_definition
    ("transport_q_def", ``transport_q (n:num) <=> n = 0``)
val transport_r_def =
  new_definition
    ("transport_r_def", ``transport_r (n:num) <=> n = 0``)
val transport_s_def =
  new_definition
    ("transport_s_def", ``transport_s (n:num) <=> n = 0``)
val transport_t_def =
  new_definition
    ("transport_t_def", ``transport_t (n:num) <=> n = 0``)
val transport_u_def =
  new_definition
    ("transport_u_def", ``transport_u (n:num) <=> n = 0``)
val transport_v_def =
  new_definition
    ("transport_v_def", ``transport_v (n:num) <=> n = n``)
val transport_bridge =
  Tactical.prove
    (``!n. transport_p n <=> transport_q n``,
     Rewrite.REWRITE_TAC
       [transport_p_def, transport_q_def])
val (transport_fact, transport_safe_intro) =
  directions (Tactical.prove
    (``!n. transport_p n <=> transport_r n``,
     Rewrite.REWRITE_TAC [transport_p_def, transport_r_def]))
val transport_poly_p_def =
  new_definition
    ("transport_poly_p_def",
     ``transport_poly_p (x:'a) <=> (x = x)``)
val transport_poly_q_def =
  new_definition
    ("transport_poly_q_def",
     ``transport_poly_q (x:'a) <=> (x = x)``)
val transport_poly_r_def =
  new_definition
    ("transport_poly_r_def",
     ``transport_poly_r (x:'a) <=> (x = x)``)
val transport_poly_bridge =
  Tactical.prove
    (``!x:'a. transport_poly_p x <=> transport_poly_q x``,
     Rewrite.REWRITE_TAC
       [transport_poly_p_def, transport_poly_q_def])
val transport_poly_fact =
  Tactical.prove
    (``!x:'a. transport_poly_p x ==> transport_poly_r x``,
     Rewrite.REWRITE_TAC
       [transport_poly_p_def, transport_poly_r_def])

val _ =
  check
    ("certified tagged rule view crosses an invocation normal form",
     fn () =>
       let
         val goal =
           ([``transport_q (n:num)``], ``transport_r n``)
       in
         tactic_fails (clasimpLib.AUTO_TAC [transport_fact]) goal andalso
         valid_closes
           (clasimpLib.AUTO_TAC
              [clasetLib.Simp transport_bridge,
               clasetLib.Dest transport_fact])
           goal
       end)

(* Search sees the fact before numeral evaluation, but reads the rule
   after the simplifier has written its small offsets as successors. *)
val _ =
  check
    ("FASTFORCE matches transported successors in unsimplified facts",
     fn () =>
       let
         val rule = Thm.INST_TYPE [``:'a`` |-> ``:num``] transport_poly_fact
         fun matches (body, fact) =
           let
             val bridge = Tactical.prove
               (``!x:num. transport_poly_p x <=> ^body``,
                Rewrite.REWRITE_TAC
                  [transport_poly_p_def, transport_poly_q_def,
                   boolTheory.LET_THM])
             val ss = simpLib.++ (clasimpLib.clasimp_ss (),
                                  simpLib.rewrites [bridge])
           in
             valid_closes
               (clasimpLib.CS_FASTFORCE_USING_TAC
                  (clasetLib.the_claset ()) ss [clasetLib.Dest rule])
               ([fact], ``transport_poly_r (5:num)``)
           end
       in
         List.all matches
           [(``transport_poly_q (x + 1 + 1)``,
             ``transport_poly_q (5 + 2)``),
            (``let n = x + 1 in transport_poly_q n``,
             ``let n = 5 + 1 in transport_poly_q n``),
            (``!y. x < y + 1 ==> transport_poly_q y``,
             ``!y. 5 < y + 1 ==> transport_poly_q y``)]
       end)

val _ =
  check
    ("safe tagged introduction retains its role after transport",
     fn () =>
       let
         val goal =
           ([``transport_r (n:num)``], ``transport_q n``)
         val rules = reversible_intro (transport_safe_intro, transport_fact)
         val without =
           not (valid_closes (clasimpLib.AUTO_TAC rules) goal
                handle Feedback.HOL_ERR _ => false)
         val with_bridge =
           valid_closes
             (clasimpLib.AUTO_TAC (clasetLib.Simp transport_bridge :: rules))
             goal
           handle Feedback.HOL_ERR _ => false
       in
         without andalso with_bridge
       end)

val _ =
  check
    ("persistent destruction rule crosses a supplied normal form",
     fn () =>
       let
         val goal =
           ([``transport_q (n:num)``], ``transport_r n``)
         val cs =
           add_dests
             [("persistent_transport", transport_fact)]
             clasetLib.empty_cs
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites [transport_bridge])
         val without =
           clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
             cs (clasimpLib.clasimp_ss ())
         val public =
           clasetLib.with_claset cs
             (fn () =>
               valid_closes
                 (clasimpLib.AUTO_TAC
                    [clasetLib.Simp transport_bridge]) goal) ()
       in
         tactic_fails without goal andalso
         valid_closes
           (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
              cs ss) goal andalso public
       end)

val _ =
  check
    ("a rule deleted for the call is not transported",
     fn () =>
       let
         val goal =
           ([``transport_q (n:num)``], ``transport_r n``)
         val cs =
           add_dests
             [("deleted_transport", transport_fact)]
             clasetLib.empty_cs
       in
         clasetLib.with_claset cs
           (fn () =>
              tactic_fails
                (clasimpLib.AUTO_TAC
                   [clasetLib.Simp transport_bridge,
                    clasetLib.Del "deleted_transport"]) goal) ()
       end)

val _ =
  check
    ("persistent safe introduction reaches CLARSIMP's normal form",
     fn () =>
       let
         val goal =
           ([``transport_r (n:num)``], ``transport_q n``)
         val cs =
           add_sintros
             [("persistent_safe_transport", transport_safe_intro)]
             (add_dests [("converse", transport_fact)] clasetLib.empty_cs)
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites [transport_bridge])
       in
         tactic_fails
           (clasimpLib.CS_CLARSIMP_TAC cs
              (clasimpLib.clasimp_ss ())) goal andalso
         valid_closes
           (clasimpLib.CS_CLARSIMP_TAC cs ss) goal
       end)

(* The steps of the normalization grow with the square of the list. *)
fun length_rule count =
  let
    val numbers =
      List.tabulate
        (count, fn index => numSyntax.term_of_int (1000 + index))
    val length =
      listSyntax.mk_length (listSyntax.mk_list (numbers, numSyntax.num))
  in
    Tactical.prove
      (``transport_v ^length``, Rewrite.REWRITE_TAC [transport_v_def])
  end
fun length_goal count =
  ([], ``transport_v ^(numSyntax.term_of_int count)``) : goal
fun transports_length count =
  valid_closes (clasimpLib.AUTO_TAC [clasetLib.Intro (length_rule count)])
    (length_goal count)
val _ =
  check
    ("a rule about a list of twenty numbers is transported",
     fn () => transports_length 20)
val _ =
  check
    ("a rule about a list of forty numbers is transported",
     fn () => transports_length 40)

(* The first rule visited can be small but expand to another long list.
   Its private cutoff must not cap the larger rule's view, either fresh
   or when replaying the conversion kept for the opposite order. *)
val _ =
  check
    ("a small expanding neighbour leaves a large rule its size allowance",
     fn () =>
       let
         fun lemma tm = Tactical.prove
           (tm, Rewrite.REWRITE_TAC
             [transport_poly_p_def, transport_poly_q_def, transport_v_def])
         val numbers = List.tabulate
           (20, fn i => numSyntax.term_of_int (2000 + i))
         val len = listSyntax.mk_length (listSyntax.mk_list
           (numbers, numSyntax.num))
         val expand = lemma
           ``!n:num. transport_poly_p n <=> transport_poly_q ^len``
         val ss = simpLib.++ (clasimpLib.clasimp_ss (),
                              simpLib.rewrites [expand])
         val noise = add_dests [("expanding_transport",
           lemma ``!n. transport_poly_p n ==> transport_v n``)]
         fun both count =
           let
             val rule = lemma (boolSyntax.mk_imp
               (concl (length_rule count), ``transport_v 1``))
             val useful = add_dests [("length_transport", rule)]
             val goal = ([#2 (length_goal count)], ``transport_v 1``)
             fun closes add = valid_closes
               (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
                  (add clasetLib.empty_cs) ss) goal
           in
             closes (noise o useful) andalso closes (useful o noise)
             andalso closes (noise o useful)
           end
       in List.all both [20, 40] end)

(* A safe destruction rule consumes its major premise, so it is safe only
   while it consumes all of it.  Here the major premise is a conjunction,
   as in the destruction an [iff] derives from [l1 ++ l2 = m1 ++ m2 /\
   LENGTH l1 = LENGTH m1 <=> l1 = m1 /\ l2 = m2].  Transported through the
   bridge and split, it would consume [transport_q n] alone and leave
   [transport_r n] as a subgoal that has lost it: a provable goal turned
   into a false one.  Closing the goal or reporting no proof both pass;
   only a residual goal without [transport_q n] fails. *)
val _ =
  check
    ("a safe destruction's transported view keeps its major premise whole",
     fn () =>
       let
         val (dest, converse) = directions (Tactical.prove
           (``!n. transport_p n /\ transport_r n <=> transport_s n``,
            Rewrite.REWRITE_TAC
              [transport_p_def, transport_r_def, transport_s_def]))
         val goal = ([``transport_q (n:num)``], ``transport_s n``)
         val cs = add_sdests [("conjoined_major", dest)]
           (add_intros [("converse", converse)] clasetLib.empty_cs)
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (), simpLib.rewrites [transport_bridge])
       in
         case total (test_valid (clasimpLib.CS_CLARSIMP_TAC cs ss))
                goal of
             NONE => true
           | SOME (residuals, _) =>
               List.all
                 (fn (assumptions, _) =>
                    boolSyntax.tmem ``transport_q (n:num)`` assumptions)
                 residuals
       end)

(* Supplied rewrites that cycle between transport_t and transport_u make
   the transport of a rule mentioning them loop.  Such rules keep no view
   and the call goes on, closing the goal with the other rule's view,
   instead of spending the invocation's budget on the loops, however many
   there are. *)
val transport_cycle =
  Tactical.prove
    (``!n. transport_t n <=> transport_u n``,
     Rewrite.REWRITE_TAC [transport_t_def, transport_u_def])
val looping_transport =
  Tactical.prove
    (``!n. transport_t n ==> transport_r n``,
     Rewrite.REWRITE_TAC [transport_t_def, transport_r_def])
fun add_looping_rules count =
  let
    val n = ``n:num``
    fun looping_at index =
      ("looping_transport_" ^ Int.toString index,
       Thm.GEN n
         (Thm.SPEC
            (numSyntax.mk_plus (n, numSyntax.term_of_int index))
            looping_transport))
  in add_dests (List.tabulate (count, looping_at)) end
val looping_ss =
  simpLib.++
    (clasimpLib.clasimp_ss (),
     simpLib.rewrites
       [transport_bridge, transport_cycle, Conv.GSYM transport_cycle])
fun closes_beside_looping_rules cs goal =
  valid_closes (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2} cs looping_ss)
    goal
  handle searchBudget.LimitReached _ => false
fun proves_beside_looping_rules count =
  closes_beside_looping_rules
    (add_dests [("persistent_transport", transport_fact)]
       (add_looping_rules count clasetLib.empty_cs))
    ([``transport_q (n:num)``], ``transport_r n``)
val _ =
  check
    ("a rule whose transport loops keeps no view and the call goes on",
     fn () => proves_beside_looping_rules 1)
val _ =
  check
    ("sixty rules whose transports loop do not spend the call's budget",
     fn () => proves_beside_looping_rules 60)
val _ =
  check
    ("a rule before or after ten whose transports loop is transported",
     fn () =>
       let
         val (_, major) = length_goal 12
         val rule =
           Tactical.prove
             (boolSyntax.mk_imp
                (concl (length_rule 12), ``transport_v 1``),
              Rewrite.REWRITE_TAC [transport_v_def])
         val add_length = add_dests [("length_transport", rule)]
         val add_looping = add_looping_rules 10
         fun closes cs =
           closes_beside_looping_rules cs ([major], ``transport_v 1``)
       in
         closes (add_length (add_looping clasetLib.empty_cs)) andalso
         closes (add_looping (add_length clasetLib.empty_cs))
       end)
val _ =
  check
    ("a long fact whose transport loops does not spend the call's budget",
     fn () =>
       let
         val (f, n) = (``f:num -> num``, ``n:num``)
         val argument =
           Lib.funpow 500 (fn term => mk_comb (f, term)) n
         val long =
           Thm.GENL [f, n] (Thm.SPEC argument looping_transport)
         val rewrites =
           map clasetLib.Simp
             [transport_bridge, transport_cycle,
              Conv.GSYM transport_cycle]
       in
         valid_closes
           (clasimpLib.AUTO_TAC
              (long :: clasetLib.Dest transport_fact :: rewrites))
           ([``transport_q (n:num)``], ``transport_r n``)
         handle searchBudget.LimitReached _ => false
       end)

val _ =
  check
    ("rule transport follows a reverse-ordered chain of rewrite heads",
     fn () =>
       let
         val x = ``x:bool``
         fun define name =
           new_definition
             (name ^ "_def",
              boolSyntax.mk_eq
                (mk_comb (mk_var (name, ``:bool -> bool``), x), boolSyntax.T))
         val definitions = List.tabulate
           (10, fn i => define ("transport_chain_" ^ Int.toString i))
         val terms =
           map (boolSyntax.lhs o snd o boolSyntax.strip_forall o concl)
             definitions
         fun proof term =
           Tactical.prove (boolSyntax.mk_forall (x, term),
                           Rewrite.REWRITE_TAC definitions)
         val bridges =
           ListPair.map (proof o boolSyntax.mk_eq)
             (terms, tl terms)
         val cs = add_sintros
           [("chain_intro", proof (hd terms))] clasetLib.empty_cs
         val base = clasimpLib.clasimp_ss ()
         val ss = simpLib.++ (base, simpLib.rewrites bridges)
         val goal = ([], List.last terms)
         val auto = clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2} cs
       in
         tactic_fails (auto base) goal andalso valid_closes (auto ss) goal
       end)

(* Opening the first link leaves [~P (?i + a)] after AC ordering,
   alongside [P (a + 7)]. If the contradiction cannot settle [?i],
   the search starts opening the remaining links in every order. *)
val _ =
  check
    ("SLOWSIMP settles the offset before following the remaining links",
     fn () =>
       let
         val facts =
           [``P (7 + a : num) : bool``,
            ``!n. P (a + n : num) ==> Q1 n``,
            ``!n:num. Q1 n ==> Q2 n``, ``!n:num. Q2 n ==> Q3 n``,
            ``!n:num. Q3 n ==> Q4 n``]
         val goal = ``?n:num. Q4 n : bool``
         val tactic = clasimpLib.SLOWSIMP_TAC []
       in
         valid_closes tactic (facts, goal) andalso
         valid_closes tactic (rev facts, goal)
       end)

val _ =
  check
    ("AUTO can take a summand from a chain of successors",
     fn () =>
       let
         val facts =
           [``P (SUC (SUC a)) : bool``,
            ``!n. P (a + n : num) ==> Q1 n``,
            ``!n:num. Q1 n ==> Q2 n``, ``!n:num. Q2 n ==> Q3 n``]
         val goal = ``?n:num. Q3 n : bool``
         val tactic = clasimpLib.AUTO_TAC []
       in
         valid_closes tactic (facts, goal) andalso
         valid_closes tactic (rev facts, goal)
       end)

(* The goal names no sets. The rules for its two propositions are where
   the tableau learns the instance of the polymorphic subset theorem. *)
val _ =
  check
    ("AUTO reads finiteness of a subset back through a cited rule",
     fn () =>
       let
         val _ = new_constant ("upper_bound_set", ``:num list -> bool``)
         val _ = new_constant ("lower_bound_set", ``:num list -> bool``)
         val bounds = new_definition
           ("bounded_above_def",
            ``bounded_above = (FINITE upper_bound_set /\
                                lower_bound_set SUBSET upper_bound_set)``)
         val small = new_definition
           ("finite_below_def", ``finite_below = FINITE lower_bound_set``)
         fun intro statement = clasetLib.Intro
           (Tactical.prove
              (statement,
               Tactical.EVERY
                 [Rewrite.REWRITE_TAC [bounds, small], Tactic.STRIP_TAC,
                  Rewrite.ASM_REWRITE_TAC []]))
         val rules =
           [SUBSET_FINITE, intro ``bounded_above ==> FINITE upper_bound_set``,
            intro ``bounded_above ==> lower_bound_set SUBSET upper_bound_set``,
            intro ``FINITE lower_bound_set ==> finite_below``]
       in
         valid_closes (clasimpLib.AUTO_TAC rules)
           ([], ``bounded_above ==> finite_below``)
       end)

(* What a function returns, with the primitive inferences it makes. *)
fun metered run =
  let
    val meter = Count.mk_meter ()
    val result = run () handle e => (Count.counting_thms false; raise e)
    val {prims, ...} = Count.read meter
    val _ = Count.counting_thms false
  in
    (result, prims)
  end

(* The primitive inferences of a call, made once before so that what it
   leaves in memory does not count. *)
fun inferences tactic goal =
  let
    fun run () =
      ignore (test_valid tactic goal) handle Feedback.HOL_ERR _ => ()
  in
    run ();
    #2 (metered run)
  end

(* Doubling the unrelated assumptions should cost a scan of the new
   assumptions, not a simplification of each against all the others. *)
val _ =
  check
    ("FASTFORCE matches one witness for both conjuncts before simplifying",
     fn () =>
       let
         fun idle i = mk_var ("idle" ^ Int.toString i, numSyntax.num)
         fun goal n =
           (List.tabulate (n, fn i => ``G ^(idle i):bool``) @
            [``P (t + 1n):bool``, ``P (c + t:num):bool``, ``Q (c:num):bool``],
            ``?n:num. P (n + t) /\ Q n``)
         val fast = clasimpLib.FASTFORCE_TAC []
       in
         valid_closes fast (goal 100) andalso
         inferences fast (goal 100) < 3 * inferences fast (goal 50) andalso
         tactic_fails fast
           ([``P (a:num):bool``, ``Q (b:num):bool``], ``?x:num. P x /\ Q x``)
       end)

(* Only one index is selected. Prove the two quantified conditions at
   that index rather than opening them for every possible witness. *)
val _ =
  check
    ("BESTSIMP simplifies the other conjunct at the selected index",
     fn () =>
       let
         val _ = new_constant ("holds_at", ``:num -> num -> bool``)
         val _ = new_constant ("meets_at", ``:num -> num -> bool``)
         val _ = new_constant ("chosen_at", ``:num -> bool``)
         val definition = new_definition
           ("all_some_def",
            ``all_some (p:num -> num -> bool) (q:num -> num -> bool) i =
              ((!x. p i x) /\ (?y. q i y))``)
         val indices = rev (List.tabulate (5, numSyntax.term_of_int))
         fun rule i =
           Tactical.prove
             (``(!x. holds_at ^i x) /\ (?y. meets_at ^i y) ==>
                all_some holds_at meets_at ^i``,
              Rewrite.REWRITE_TAC [definition])
         fun given i = [``?y. meets_at ^i y``, ``!x. holds_at ^i x``]
         val goal =
           (``chosen_at 4`` :: List.concat (map given indices),
            ``?i. all_some holds_at meets_at i /\ chosen_at i``)
       in
         valid_closes (clasimpLib.BESTSIMP_TAC (map rule indices)) goal
       end)

(* A call keeps what it made of the claset's rules beside the simpset it
   made it for.  Each of these rules speaks of the goal only once its
   conclusion is simplified, with something that one call has and the calls
   before and after it have not. *)
val kept_p_def =
  new_definition ("kept_p_def", ``kept_p (n:num) <=> (n = n)``)
val kept_r_def =
  new_definition ("kept_r_def", ``kept_r (n:num) <=> (n = n)``)
val kept_c_def = new_definition ("kept_c_def", ``kept_c = 3n``)
val kept_f_def = new_definition ("kept_f_def", ``kept_f (n:num) = n``)
val kept_below =
  Tactical.prove
    (``kept_c < 5``, simpLib.SIMP_TAC bossLib.arith_ss [kept_c_def])
fun kept_rule term =
  Tactical.prove
    (``!x. kept_r x ==> kept_p ^term``,
     Rewrite.REWRITE_TAC [kept_p_def, kept_r_def])
val kept_goal = ([``kept_r (a:num)``], ``kept_p (a:num)``)

fun follows_calls name rules without withit =
  check
    ("transported rules follow " ^ name,
     fn () =>
       ListPair.all
         (fn (plain, within) =>
            let
              fun fails () = tactic_fails plain kept_goal
              fun proves () = within (fn t => valid_closes t kept_goal)
            in
              fails () andalso fails () andalso proves () andalso
              proves () andalso fails ()
            end)
         (without rules, withit rules))

val _ =
  let
    fun claset rules =
      add_intros
        (map (fn (i, theorem) => ("kept_" ^ Int.toString i, theorem))
           (Lib.enumerate 0 rules))
        clasetLib.empty_cs
    val plain = clasimpLib.clasimp_ss ()
    fun tactics ss rules =
      map (fn tactic => tactic (claset rules) ss)
        [clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2},
         clasimpLib.CS_FORCE_TAC, clasimpLib.CS_FASTFORCE_TAC]
    fun here tactic test = test tactic
    val conditional = kept_rule ``if kept_c < 5 then x else SUC x``
  in
    follows_calls "a rewrite added to the simpset" [conditional]
      (tactics plain)
      (map here o
       tactics (simpLib.++ (plain, simpLib.rewrites [kept_below])));
    follows_calls "a rule put in the place of another" [conditional]
      (tactics plain)
      (fn _ => map here (tactics plain [kept_rule ``x + 0``]));
    follows_calls "the [arith] facts of the context"
      [kept_rule ``if x ** 2 <= kept_c ==> x <= kept_c then x else SUC x``]
      (tactics plain)
      (map (fn tactic => fn test => with_arith_fact (fn () => test tactic)) o
       tactics plain)
  end

val _ =
  let
    val saved = Context.snapshot ()
    val tactics =
      [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC]
    fun follows (name, rule, within) =
      (clasetLib.temp_add_rule {kind = clasetRules.Intro, safe = false,
                                prio = NONE} (name, rule);
       follows_calls name [] (fn _ => map (fn tactic => tactic []) tactics)
         (fn _ => map within tactics);
       clasetLib.temp_delrule name)
    fun citing fact tactic test = test (tactic [fact ()])
    fun declared tactic test =
      let
        val outside = Context.snapshot ()
        val _ = BasicProvers.augment_srw_ss [simpLib.rewrites [kept_below]]
      in
        Portable.finally (fn () => Context.restore outside)
          (fn () => test (tactic [])) ()
      end
    fun run () =
      List.app follows
        [("a rewrite declared for a while",
          kept_rule ``if kept_c < 5 then x else SUC x``, declared),
         ("a cited rewrite",
          kept_rule ``if kept_c < 5 then x else SUC x``,
          citing (fn () => kept_below)),
         ("a cited arithmetic fact",
          kept_rule ``if kept_c < 6 then x else SUC x``,
          citing (fn () => kept_below)),
         ("a cited rewrite with a bound",
          kept_rule ``kept_f x``,
          citing (fn () => BoundedRewrites.Once kept_f_def))]
  in Portable.finally (fn () => Context.restore saved) run () end

val _ =
  check
    ("a call converts no claset rule that a call before it converted",
     fn () =>
       let
         fun rule i =
           ("kept_sum_" ^ Int.toString i,
            kept_rule ``0 + x + SUC ^(numSyntax.term_of_int i)``)
         val cs = add_intros (List.tabulate (60, rule)) clasetLib.empty_cs
         val ss = clasimpLib.clasimp_ss ()
         fun cost ss =
           #2 (metered (fn () =>
             tactic_fails (clasimpLib.CS_FORCE_TAC cs ss) kept_goal))
         val first = cost ss
         val again = cost ss
       in
         2 * again < first
       end)

val _ = List.app (fn name => new_constant (name, ``:num``))
  ["kept_d", "kept_e"]
val kept_le_def =
  new_definition ("kept_le_def", ``kept_le (x:num) (y:num) = T``)
val kept_half =
  Tactical.prove
    (``!x. kept_r x <=> kept_p (x + 1)``,
     Rewrite.REWRITE_TAC [kept_p_def, kept_r_def])

(* The kept views where what is cited may reach them. *)
val _ =
  let
    val saved = Context.snapshot ()
    fun declare rules =
      List.app
        (fn (i, rule) =>
          clasetLib.temp_add_rule
            {kind = clasetRules.Intro, safe = false, prio = NONE}
            ("kept_" ^ Int.toString i, rule))
        (Lib.enumerate 0 rules)
    fun with_rules rules (name, test) =
      Portable.finally (fn () => Context.restore saved)
        (fn () => (declare (rules ()); check (name, test))) ()
    fun fact term =
      Tactical.prove (term, Rewrite.REWRITE_TAC [kept_le_def, kept_p_def])
  in
    with_rules
      (fn () =>
        [Tactical.prove
           (``relation$WeakOrder kept_le ==> kept_r x ==>
              kept_p (if kept_le kept_c kept_e then x else SUC x)``,
            Rewrite.REWRITE_TAC [kept_p_def, kept_r_def])])
      ("transported rules follow the facts of an order they assume",
       fn () =>
         let
           val facts =
             [fact ``kept_le kept_c kept_d``, fact ``kept_le kept_d kept_e``]
           val goal =
             (``relation$WeakOrder kept_le`` :: #1 kept_goal, #2 kept_goal)
           fun fails () = tactic_fails (clasimpLib.FORCE_TAC []) goal
           fun proves () = valid_closes (clasimpLib.FORCE_TAC facts) goal
         in
           fails () andalso proves () andalso proves () andalso fails ()
         end);
    (* An implication between closed statements is neither an arithmetic
       fact nor one of an order. *)
    with_rules
      (fn () =>
        List.tabulate (20, fn i =>
          kept_rule
            (Lib.funpow 50 (fn sum => ``0 + ^sum``)
               ``x + SUC ^(numSyntax.term_of_int i)``)))
      ("a cited implication leaves the converted claset rules in use",
       fn () =>
         let
           val implication = fact ``kept_r 0 ==> kept_p 1``
           fun cost () =
             #2 (metered (fn () =>
               tactic_fails (clasimpLib.FORCE_TAC [implication]) kept_goal))
           val first = cost ()
           val again = cost ()
         in
           2 * again < first
         end)
  end

(* A rule that is one direction of a rewrite is converted with a simpset
   that leaves the rewrite out.  A call that finds its view builds none. *)
val _ =
  check
    ("a call builds no simpset for a rule that a call before it converted",
     fn () =>
       let
         val ss =
           simpLib.++ (clasimpLib.clasimp_ss (), simpLib.rewrites [kept_half])
         fun cost rules =
           inferences
             (clasimpLib.CS_FORCE_TAC
                (add_sdests rules clasetLib.empty_cs) ss) kept_goal
         val direction =
           #1 (Thm.EQ_IMP_RULE (Drule.SPEC_ALL kept_half))
       in
         cost [("kept_half", direction)] < 4 * cost []
       end)

(* Both readings simplify alike here. A wrapper that just counts steps
   is opaque to the driver too. Compare the work of the ordinary search
   with that of both searches under an identity wrapper instead. *)
val _ =
  new_constant ("step_r", ``:num -> num -> bool``)
val _ =
  check
    ("a search that would take the steps of one that failed is not made",
     fn () =>
       let
         val goal =
           ([``!x. step_r 0 x ==> ?y. step_r x y``,
             ``!x. step_r 1 x ==> ?y. step_r x y``], ``?z. step_r z 2``)
         val cs = clasetLib.the_claset ()
         val wrapped = clasetLib.add_unsafe_wrapper ("identity", I) cs
         val ss = clasimpLib.clasimp_ss ()
         fun cheaper tactic =
           let val plain = tactic cs ss
               val both = tactic wrapped ss
           in
             tactic_fails plain goal andalso tactic_fails both goal andalso
             inferences plain goal < inferences both goal
           end
       in
         cheaper (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}) andalso
         cheaper clasimpLib.CS_FORCE_TAC
       end)

(* A classical session reports even this one-off wrapper refusal as a
   yield. It isn't a request to refill the engine's turn. *)
val _ =
  check
    ("FORCE passes a wrapper refusal through a resumable search",
     fn () =>
       let
         val goal = ([``!x. step_r 0 x ==> ?y. step_r x y``],
                     ``?z. step_r z 2``)
         val other = searchBudget.create
           {candidates=SOME 0, applications=NONE, normalization=NONE}
         val refused = searchBudget.refused_since other
         fun meter step g ctxt =
           (if isSome (refused ()) then ()
            else searchBudget.charge other searchBudget.Candidate;
            step g ctxt)
         val cs = clasetLib.add_unsafe_wrapper ("meter",meter)
                    (clasetLib.the_claset ())
         fun run () =
           let val tac = clasimpLib.FORCE_TAC_BUDGETED
                           (searchBudget.unbounded ()) []
           in outcome (Tactical.TRY tac) goal end
       in
         case clasetLib.with_claset cs run () of
             Cutoff (searchBudget.Candidate,u) =>
               isSome (refused ()) andalso u = searchBudget.usage other
           | _ => false
       end)

fun transport_auto ss (intros, dests) =
  clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
    (add_dests dests (add_intros intros clasetLib.empty_cs)) ss

(* The inferences of a repeated failing CS_AUTO_TAC with these rules. *)
fun transport_cost ss goal rules = inferences (transport_auto ss rules) goal

(* Those of its first call with these rewrites, which finds no view that
   an earlier call has kept with its simpset. *)
fun first_transport_cost rewrites goal rules =
  let
    val ss =
      simpLib.++ (clasimpLib.clasimp_ss (), simpLib.rewrites rewrites)
  in
    #2 (metered (fn () => tactic_fails (transport_auto ss rules) goal))
  end

val transport_intro =
  Tactical.prove
    (``!n. transport_q n ==> transport_p n``,
     Rewrite.REWRITE_TAC [transport_p_def, transport_q_def])
val transport_dest =
  Tactical.prove
    (``!n. transport_p n ==> transport_q n``,
     Rewrite.REWRITE_TAC [transport_p_def, transport_q_def])

(* Both directions of an equivalence leave out the same rewrite, so they
   are transported in one simpset without it. *)
val _ =
  check
    ("the two directions of an equivalence share one transport simpset",
     fn () =>
       let
         val goal =
           ([``transport_r (n:num)``],
            ``transport_p (n:num) \/ transport_r (SUC n)``)
         val cost = first_transport_cost [transport_bridge] goal
         val none = cost ([], [])
         val one = cost ([("intro", transport_intro)], [])
         val other = cost ([], [("dest", transport_dest)])
         val both =
           cost ([("intro", transport_intro)], [("dest", transport_dest)])
       in
         both - none < (one - none) + (other - none)
       end)

(* Both rewrites bring a conjunction, but [way_z] is not made of what the
   goal's [way_g] is. *)
val _ =
  check
    ("a rule that rewriting cannot bring to the goal is not transported",
     fn () =>
       let
         fun define name =
           new_definition (name ^ "_def",
             boolSyntax.mk_eq
               (mk_comb (mk_var (name, ``:num -> bool``), ``n:num``),
                ``n = 0``))
         val definitions =
           map define
             ["way_g", "way_h", "way_i", "way_z", "way_u", "way_v", "way_k",
              "way_l"]
         fun prove statement =
           Tactical.prove
             (statement, simpLib.SIMP_TAC boolSimps.bool_ss definitions)
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites
                [prove ``!n. way_g n <=> way_h n /\ way_i n``,
                 prove ``!n. way_z n <=> way_u n /\ way_v n``])
         val goal = ([``transport_r (n:num)``], ``way_g (SUC n)``)
         fun cost statement =
           transport_cost ss goal ([("intro", prove statement)], [])
       in
         cost ``!n. way_k n ==> way_z n`` <= cost ``!n. way_k n ==> way_l n``
       end)

(* [tie_r] is what the goal's [tie_j] is rewritten from, but only the other
   rules tie [tie_j] to the goal. *)
val _ =
  let
    fun define (name, body) =
      new_definition (name ^ "_def",
        boolSyntax.mk_eq
          (mk_comb (mk_var (name, ``:num -> bool``), ``n:num``), body))
    val definitions =
      define ("tie_j", ``n <> 0``) ::
      map (fn name => define (name, ``n = 0``))
        ["tie_w", "tie_v", "tie_u", "tie_r", "tie_s", "tie_p"]
    fun prove statement =
      Tactical.prove
        (statement, simpLib.SIMP_TAC boolSimps.bool_ss definitions)
    val goal = ([``tie_w 0``], ``{0:num} SUBSET {n | tie_p n}``)
    fun closes rules () =
      valid_closes
        (clasimpLib.FORCE_TAC
           (clasetLib.Simp (prove ``!n. tie_r n <=> ~tie_j n``) ::
            reversible_dest (directions (prove ``!n. tie_w n <=> tie_v n``)) @
            List.concat (map (reversible_intro o directions o prove) rules)))
        goal
  in
    check
      ("FORCE_TAC simplifies a rule that another rule ties to the goal",
       closes [``!n. ~tie_j n <=> tie_p n``, ``!n. tie_v n <=> tie_r n``]);
    check
      ("FORCE_TAC simplifies a rule that two rules tie to the goal",
       closes
         [``!n. tie_s n <=> tie_p n``, ``!n. ~tie_j n <=> tie_s n``,
          ``!n. tie_u n <=> tie_r n``, ``!n. tie_v n <=> tie_u n``])
  end

(* The rule for set equations applies to a variable set only. *)
val _ =
  check
    ("the rule for set equations connects no set to a goal without sets",
     fn () =>
       let
         fun define name =
           new_definition (name ^ "_def",
             boolSyntax.mk_eq
               (mk_comb (mk_var (name, ``:num -> bool``), ``n:num``),
                ``n = 0``))
         val definitions = map define ["untied_g", "untied_h", "untied_k"]
         val equation =
           Tactical.prove
             (``!s t:'a -> bool. s SUBSET t ==> t SUBSET s ==> (s = t)``,
              Tactical.THEN
                (Rewrite.REWRITE_TAC [boolTheory.AND_IMP_INTRO],
                 Tactic.MATCH_ACCEPT_TAC pred_setTheory.SUBSET_ANTISYM))
         val unrelated =
           Tactical.prove
             (``!n. untied_k n ==> {n} SUBSET {0:num}``,
              simpLib.SIMP_TAC (clasimpLib.clasimp_ss ()) definitions)
         val goal = ([``untied_h (n:num)``], ``untied_g (n:num)``)
         fun cost rules =
           transport_cost (clasimpLib.clasimp_ss ()) goal (rules, [])
       in
         cost [("equation", equation), ("unrelated", unrelated)] <=
           cost [("unrelated", unrelated)]
       end)

(* The simpset curries the first rule and writes its [?!x. transport_q x]
   as [$?! transport_q], as the search itself reads them. *)
val _ =
  check
    ("a rule the simpset only spells differently costs no second search",
     fn () =>
       let
         fun rule statement =
           Tactical.prove
             (statement,
              Tactical.THEN
                (Rewrite.REWRITE_TAC [transport_p_def, transport_s_def],
                 BasicProvers.PROVE_TAC []))
         val conjoined =
           rule ``!n. (?!x. transport_q x) /\ transport_s n ==> transport_p n``
         val curried =
           rule ``!n. $?! transport_q ==> transport_s n ==> transport_p n``
         val goal =
           ([``!x:num. force_r x (force_f x) \/ force_r (force_f x) x``],
            ``transport_p (n:num)``)
         val converse = Tactical.prove
           (``!n. transport_p n ==> (?!x. transport_q x) /\ transport_s n``,
            Tactical.THEN
              (Rewrite.REWRITE_TAC [transport_p_def, transport_s_def,
                 transport_q_def, boolTheory.EXISTS_UNIQUE_THM],
               BasicProvers.PROVE_TAC []))
         val base = add_dests [("converse", converse)] clasetLib.empty_cs
         fun cost rules =
           inferences (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
             (add_sintros rules base) (clasimpLib.clasimp_ss ())) goal
         val none = cost []
         val one = cost [("intro", curried)]
         val other = cost [("intro", conjoined)]
       in
         10 * (other - one) < one - none
       end)

(* The search matches neither [Q (FST (x,y))] nor [(\u v. R v u) x y] with
   what the simpset makes of it. *)
val transport_pair_def =
  new_definition
    ("transport_pair_def",
     ``transport_pair (p:num # num) <=> FST p = 0 \/ SND p = 0``)
val transport_rel_def =
  new_definition
    ("transport_rel_def", ``transport_rel (m:num) (n:num) <=> n = 0``)
val _ = Datatype.Datatype
  `transport_record = <| transport_left : num; transport_right : num |>`

val _ =
  check
    ("a claset rule that only the simpset can reduce is used reduced",
     fn () =>
       let
         fun rule statement =
           Tactical.prove
             (statement,
              simpLib.SIMP_TAC (BasicProvers.srw_ss ())
                [transport_p_def, transport_q_def, transport_r_def,
                 transport_pair_def, transport_rel_def])
         val first =
           clasetLib.Dest
             (rule ``!x y. transport_q (FST (x,y)) ==> transport_pair (x,y)``)
         val second =
           clasetLib.Dest
             (rule ``!x y. transport_q (SND (x,y)) ==> transport_pair (x,y)``)
         val both =
           clasetLib.Dest
             (rule ``!x y. transport_q (FST (x,y)) /\
                           transport_r (SND (x,y)) ==> transport_pair (x,y)``)
         val field =
           clasetLib.Dest
             (rule ``!x y. transport_q (<| transport_left := x;
                                           transport_right := y
                                        |>.transport_left) ==>
                           transport_p x``)
         val swapped =
           clasetLib.Dest
             (rule ``!x y. (\u v. transport_rel v u) x y ==> transport_p x``)
         val for_all =
           clasetLib.Dest
             (rule ``!x. (!y. (\u v. transport_rel v u) x y) ==>
                         transport_p x``)
         val introduced =
           clasetLib.Intro
             (rule ``!x y. transport_rel y x ==> transport_q (FST (x,y))``)
         val eliminated =
           clasetLib.Elim
             (rule ``!x y w. transport_q (FST (x,y)) ==>
                             (transport_pair (x,y) ==> w) ==> w``)
         val pair = ``transport_pair (a,b)``
         val calls =
           [(first, ([``transport_q (FST (a:num,b:num))``], pair)),
            (first, ([``transport_q a``], pair)),
            (first, ([``transport_q a``], ``?y. transport_pair (a,y)``)),
            (second, ([``transport_q b``], pair)),
            (both, ([``transport_q a``, ``transport_r b``], pair)),
            (field, ([``transport_q a``], ``transport_p a``)),
            (swapped, ([``transport_rel b a``], ``transport_p a``)),
            (for_all, ([``!y. transport_rel y a``], ``transport_p a``)),
            (introduced, ([``transport_rel b a``], ``transport_q a``)),
            (eliminated, ([``transport_q a``], pair))]
         fun proved (fact, goal) tactic =
           Lib.can Tactical.TAC_PROOF (goal, tactic [fact])
       in
         List.all
           (fn call =>
             List.all (proved call)
               [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
                clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC,
                clasimpLib.BESTSIMP_TAC])
           calls
       end)

(* FORCE tries the goal without the simpset's views and with them, which
   the tableau does not use. *)
val _ =
  check
    ("FORCE does not repeat a tableau search that found no proof",
     fn () =>
       let
         val goal =
           ([``!x:num. force_r x (force_f x) \/ force_r (force_f x) x``],
            ``force_s (n:num) : bool``)
         fun candidates search =
           let
             val budget =
               searchBudget.create
                 {candidates = NONE, applications = NONE,
                  normalization = NONE}
           in
             search budget; #candidates (searchBudget.usage budget)
           end
         val tableau =
           candidates (fn budget =>
             ignore
               (tableauLib.CS_BLAST_DEPTH_RESUMABLE budget
                  (clasetLib.the_claset ()) 8 goal (Context.snapshot ())))
         val call =
           candidates (fn budget =>
             ignore
               (tactic_fails (clasimpLib.FORCE_TAC_BUDGETED budget []) goal))
       in
         2 * call < 3 * tableau
       end)

(* A cited theorem is read as a rule and then as a premise.  The tableau
   comes to no end on this goal, with the theorem or without. *)
val _ =
  check
    ("FORCE's tableau has one allowance for all readings of a fact",
     fn () =>
       let
         val theorem = pred_setTheory.FINITE_ISO_NUM
         val goal =
           ([], #2 (boolSyntax.strip_imp
                      (#2 (boolSyntax.strip_forall (concl theorem)))))
         fun turns theorems =
           let
             val seen = ref 0
             fun count message =
               if String.isSubstring "FORCE tableau" message then
                 seen := !seen + 1
               else ()
             val saved = HOLFlags.current_trace "clasimp.trace"
             val _ = HOLFlags.set_trace "clasimp.trace" 1
             val _ =
               Portable.finally
                 (fn () => HOLFlags.set_trace "clasimp.trace" saved)
                 (Lib.with_flag (Feedback.MESG_outstream, count)
                    (tactic_fails (clasimpLib.FORCE_TAC theorems)))
                 goal
           in
             !seen
           end
         val alone = turns []
       in
         0 < alone andalso turns [theorem] <= alone
       end)

(* A new rewrite that decision procedures may read anywhere leaves no
   view of the last simpset of use.  A call with it derives them again,
   which costs about as much as five copies of the simpset, but makes no
   copy to compare it with the simpsets before. *)
val _ =
  check
    ("a call with a new simpset builds none to compare it with others",
     fn () =>
       let
         val cs = add_dests [("fact", transport_fact)] clasetLib.empty_cs
         fun costs i =
           let
             val instance =
               Thm.SPEC (numSyntax.term_of_int i) transport_bridge
             val ss =
               simpLib.++
                 (clasimpLib.clasimp_ss (),
                  simpLib.rewrites [transport_bridge, instance])
             fun prims run = #2 (metered run)
           in
             (prims (fn () =>
                valid_closes
                  (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2} cs ss)
                  ([``transport_q (n:num)``], ``transport_r (n:num)``)),
              prims (fn () => simpLib.remove_ssfrags ["ORDER"] ss))
           end
       in
         List.all (fn (call, copy) => 2 * call < 11 * copy)
           (List.tabulate (4, costs))
       end)

(* The cited equation turns a declared rewrite round, which the call then
   leaves out.  The views that neither touches are those of the last call,
   so this costs two or three copies of the simpset; deriving all of them
   again made it six. *)
val _ =
  check
    ("a cited equation against a declared one keeps the other views",
     fn () =>
       let
         fun call facts =
           outcome (clasimpLib.AUTO_TAC facts) ([], ``transport_r (n:num)``)
         val _ = call []
         val (_, cost) =
           metered (fn () => call [Conv.GSYM pred_setTheory.IMAGE_UNION])
         val (_, copy) =
           metered (fn () =>
             simpLib.remove_ssfrags ["ORDER"] (clasimpLib.clasimp_ss ()))
       in
         2 * cost < 7 * copy
       end)

(* Each of these rules leaves out a rewrite of its own.  Those of the first
   kind can share a simpset; one of the second is rewritten with all that
   the later ones leave out, so each needs a simpset of its own. *)
val _ =
  let
    val count = 80
    fun instance i = Thm.SPEC (numSyntax.term_of_int i) transport_bridge
    fun link i =
      let
        val definition =
          boolLib.new_definition
            ("transport_link_" ^ Int.toString i ^ "_def",
             ``^(mk_var ("transport_link_" ^ Int.toString i, ``:num -> bool``))
                 n <=> (n = n)``)
      in (#1 (boolSyntax.strip_comb (boolSyntax.lhs
                (#2 (boolSyntax.strip_forall (concl definition))))),
          definition)
      end
    val links = List.tabulate (count + 1, link)
    fun next i =
      let
        val (this, this_def) = List.nth (links, i)
        val (that, that_def) = List.nth (links, i + 1)
      in
        Tactical.prove
          (``!n. ^this n <=> ^that n``,
           Rewrite.REWRITE_TAC [this_def, that_def])
      end
    fun bounded (kind, rewrites) =
      check
        ("FORCE builds no more transport simpsets than its budget pays for: "
         ^ kind,
         fn () =>
           let
             fun intro (i, rewrite) =
               ("own_simpset_" ^ Int.toString i,
                Drule.GEN_ALL
                  (#2 (Thm.EQ_IMP_RULE (Drule.SPEC_ALL rewrite))))
             val cs =
               add_dests [("needed", transport_fact)]
                 (add_sintros (Lib.enumerate 0 rewrites |> map intro)
                    clasetLib.empty_cs)
             val ss =
               simpLib.++
                 (clasimpLib.clasimp_ss (),
                  simpLib.rewrites (transport_bridge :: rewrites))
             val tactic = clasimpLib.CS_FORCE_TAC cs ss
             val (failed, cost) =
               metered
                 (fn () =>
                    tactic_fails tactic
                      ([``transport_r (n:num)``], ``transport_q (SUC n)``))
           in
             failed andalso cost < 250000 andalso
             valid_closes tactic
               ([``transport_q (n:num)``], ``transport_r n``)
           end)
  in
    List.app bounded
      [("rules apart", List.tabulate (count, instance)),
       ("rules in a chain", List.tabulate (count, next))]
  end

(* Each of these rules leaves out a rewrite of its own, which applies to
   no term of the others. *)
val _ =
  check
    ("rules that leave out different rewrites share one transport simpset",
     fn () =>
       let
         val define = boolLib.new_definition
         val predicates =
           List.tabulate (8, fn i =>
             let
               val name = "transport_own_" ^ Int.toString i
               val predicate = mk_var (name, ``:num -> bool``)
               val number = numSyntax.term_of_int i
             in
               define (name ^ "_def",
                 ``^predicate n <=> transport_p (n + ^number)``)
             end)
         fun intro definition =
           Drule.GEN_ALL
             (#2 (Thm.EQ_IMP_RULE (Drule.SPEC_ALL definition)))
         val rules =
           Lib.mapi (fn i => fn definition =>
             ("own_" ^ Int.toString i, intro definition)) predicates
         val goal = ([``transport_r (n:num)``], ``transport_p (n:num)``)
         val cost = first_transport_cost predicates goal
         val none = cost ([], [])
         val one = cost ([hd rules], []) - none
         val all = cost (rules, []) - none
       in
         all < 3 * one
       end)

(* A rewrite that one rule leaves out still rewrites the others, also
   where it applies only to a term another rewrite makes or to a side
   condition. *)
val _ =
  let
    val q_s =
      Tactical.prove
        (``!n. transport_q n <=> transport_s n``,
         Rewrite.REWRITE_TAC [transport_q_def, transport_s_def])
    val s_q =
      Tactical.prove
        (``!n. transport_s n ==> transport_q n``,
         Rewrite.REWRITE_TAC [transport_q_def, transport_s_def])
    val always_def =
      boolLib.new_definition
        ("transport_always_def", ``transport_always (n:num) <=> n = n``)
    val condition =
      Tactical.prove
        (``!n. transport_always n``, Rewrite.REWRITE_TAC [always_def])
    val conditional =
      Tactical.prove
        (``!n. transport_always n ==> (transport_p n <=> transport_s n)``,
         Rewrite.REWRITE_TAC [transport_p_def, transport_s_def])
    fun agree (name, rewrites, rule, goal) =
      check
        ("a rule another leaves its rewrite out for keeps its view: " ^ name,
         fn () =>
           let
             val ss =
               simpLib.++ (clasimpLib.clasimp_ss (), simpLib.rewrites rewrites)
             fun closes sintros =
               valid_closes
                 (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
                    (add_dests [("fact", transport_fact)]
                       (add_sintros sintros clasetLib.empty_cs)) ss) goal
           in
             closes [] andalso closes [("other", rule)]
           end)
    val goal = ([``transport_s (n:num)``], ``transport_r (n:num)``)
  in
    List.app agree
      [("a term that arises", [transport_bridge, q_s], s_q, goal),
       ("a side condition", [conditional, condition], condition, goal),
       ("used once", map BoundedRewrites.Once [transport_bridge, q_s], s_q,
        goal)]
  end

(* The second rule leaves out a rewrite that applies to the first once
   the bridge has, so the first is converted again; the work done twice
   is charged once. *)
val _ =
  check
    ("a call is not charged for a rule's repeated conversion",
     fn () =>
       let
         val q_s =
           Tactical.prove
             (``!n. transport_q n <=> transport_s n``,
              Rewrite.REWRITE_TAC [transport_q_def, transport_s_def])
         val s_q =
           Tactical.prove
             (``!n. transport_s n ==> transport_q n``,
              Rewrite.REWRITE_TAC [transport_q_def, transport_s_def])
         val cs =
           add_sdests [("fact", transport_fact)]
             (add_sintros [("other", s_q)]
                (add_intros [("converse", transport_safe_intro)]
                   clasetLib.empty_cs))
         fun tactic budget goal _ =
           clasetLib.with_claset cs
             (fn () =>
                clasimpLib.CLARSIMP_TAC_BUDGETED budget
                  (map clasetLib.Simp [transport_bridge, q_s]) goal
                  (Context.snapshot ())) ()
       in
         case replayed_charge tactic
                ([``transport_s (n:num)``], ``transport_r (n:num)``) of
             SOME (Leaves [], _) => true
           | _ => false
       end)

val _ =
  check
    ("contextual FORCE uses a persistent rule's certified view",
     fn () =>
       let
         val goal =
           ([``transport_q (n:num)``], ``transport_r n``)
         val cs =
           add_dests
             [("force_persistent_transport", transport_fact)]
             clasetLib.empty_cs
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites [transport_bridge])
         val saved = !clasimpLib.force_schedule
         val best_only =
           {best = #best saved, tableau = #tableau saved,
            depth = #depth saved, blast_depth = 0,
            classical_depth = 0}
       in
         Lib.with_flag (clasimpLib.force_schedule, best_only)
           (fn () =>
             tactic_fails
               (clasimpLib.CS_FORCE_TAC cs
                  (clasimpLib.clasimp_ss ())) goal andalso
             valid_closes (clasimpLib.CS_FORCE_TAC cs ss) goal) ()
       end)

val _ =
  check
    ("persistent rule transport is independent of the carrier type",
     fn () =>
       let
         val cs =
           add_dests
             [("polymorphic_persistent_transport",
               transport_poly_fact)]
             clasetLib.empty_cs
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites [transport_poly_bridge])
         val goals =
           [([``transport_poly_q (n:num)``],
             ``transport_poly_r (n:num)``),
            ([``transport_poly_q (b:bool)``],
             ``transport_poly_r (b:bool)``)]
       in
         tactic_fails
           (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
              cs (clasimpLib.clasimp_ss ()))
           (hd goals) andalso
         List.all
           (valid_closes
              (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
                 cs ss)) goals
       end)

(* The bytecode interpreter takes over 2 seconds here. *)
val own_source_budget_seconds =
  if Systeml.ML_SYSNAME = "mosml" then 40 else 5

val _ =
  check
    ("an iff-derived rule cannot normalize using its own source",
     fn () =>
       let
         val source =
           CONJUNCT2 (CONJUNCT2 boolTheory.NOT_CLAUSES)
         val cs =
           List.foldl
             (fn ((spec, named), current) =>
               clasetLib.add_derived_rule spec named current)
             clasetLib.empty_cs
             (clasetLib.iff_rules "transport_iff_source"
                source)
         val ss =
           simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites [source])
       in
         Lib.total
           (autoTestTimeout.apply
              (Time.fromSeconds (Int.toLarge own_source_budget_seconds))
              (tactic_fails
                 (clasimpLib.CS_AUTO_TAC {blast = 2, depth = 1}
                    cs ss)))
           ([], ``unrelated_transport_goal:bool``) = SOME true
       end)

(* The same mismatch one spelling further on.  Isabelle normalises the
   numeral 1 to [Suc 0] -- One_nat_def is simp there -- so a rule stated
   on SUC fires against a goal that spells the number as a numeral.
   HOL4 normalises the other way, and the clasimpset carries
   SUC_FILTER_ss to derive the numeral-matching variant of a SUC rule as
   it enters.  The rule is assumed and handed to the simpset for the
   same reason as the eta case above. *)
val suc_matching_rule =
  Thm.ASSUME ``!count. suc_matching_f (SUC count) = suc_matching_g count``

val suc_matching_goal = ``suc_matching_f 3 = suc_matching_g 2``

val _ =
  check
    ("the clasimpset matches a rule across a numeral and SUC",
     fn () =>
       let
         val rewritten =
           simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [suc_matching_rule]
             suc_matching_goal
       in
         Term.aconv (boolSyntax.rhs (Thm.concl rewritten)) boolSyntax.T
       end
       handle Conv.UNCHANGED => false)

val extensional_search_goals : Abbrev.goal list =
  [([],
    ``(\value : 'a. left value /\ right value) =
      (\value. right value /\ left value)``),
   ([],
    ``(\first : 'a. \second : 'b.
          relation first second /\ guard first second) =
      (\first. \second.
          guard first second /\ relation first second)``)]

val _ =
  check
    ("AUTO and FORCE normalize nested function equality once",
     fn () =>
       List.all
         (valid_closes (clasimpLib.AUTO_TAC []))
         extensional_search_goals andalso
       List.all
         (valid_closes (clasimpLib.FORCE_TAC []))
         extensional_search_goals)

val context_force_tactics =
  [("CS_FASTFORCE_TAC", clasimpLib.CS_FASTFORCE_TAC),
   ("CS_SLOWSIMP_TAC", clasimpLib.CS_SLOWSIMP_TAC),
   ("CS_BESTSIMP_TAC", clasimpLib.CS_BESTSIMP_TAC)]

fun context_force_battery (name, tactic) =
  check
    (name ^ " uses the supplied claset and simpset",
     fn () =>
       List.all
         (valid_closes
            (tactic (clasetLib.the_claset ())
              (clasimpLib.clasimp_ss ())))
         force_logic_goals)

val _ = List.app context_force_battery context_force_tactics

val force_negative_goal : Abbrev.goal =
  ([], ``clasimp_force_unprovable:bool``)

fun force_must_close (name, tactic) =
  check
    (name ^ " fails instead of returning an open residue",
     fn () => tactic_fails tactic force_negative_goal)

val _ = List.app force_must_close force_tactics

val _ =
  List.app
    (fn (name, tactic) =>
      force_must_close
        (name,
         tactic (clasetLib.the_claset ())
           (clasimpLib.clasimp_ss ())))
    context_force_tactics

val _ =
  check
    ("CLARSIMP_TAC returns an exact non-closing residue",
     fn () =>
       let
         val goal = ([], ``clasimp_p ==> clasimp_q``)
         val expected =
           [([], ``clasimp_q:bool``)]
         val actual =
           residual (clasimpLib.CLARSIMP_TAC []) goal
       in
         same_goals actual expected
       end)

val _ =
  check
    ("CS_CLARSIMP_TAC uses the supplied claset and simpset",
     fn () =>
       valid_closes
         (clasimpLib.CS_CLARSIMP_TAC
            (clasetLib.the_claset ())
            (clasimpLib.clasimp_ss ()))
         ([], ``THE (SOME (clasimp_cs_x:'a)) =
                clasimp_cs_x``))

val _ =
  check
    ("CLARSIMP_TAC accepts simplification-only progress",
     fn () =>
       let
         val goal =
           ([], ``T /\ clasimp_simp_residue``)
         val expected =
           [([], ``clasimp_simp_residue:bool``)]
       in
         same_goals
           (residual (clasimpLib.CLARSIMP_TAC []) goal)
           expected
       end)

val _ =
  check
    ("CLARSIMP_TAC solves set/list/option simplification goals",
     fn () =>
       List.all
         (valid_closes (clasimpLib.CLARSIMP_TAC []))
         force_native_goals)

val _ =
  check
    ("CLARSIMP_TAC fails exactly when its script changes nothing",
     fn () =>
       tactic_fails
         (clasimpLib.CLARSIMP_TAC [])
         ([], ``clasimp_clarsimp_unchanged:bool``))

val _ =
  check
    ("CS_CLARSIMP_TAC fails exactly when its script changes nothing",
     fn () =>
       tactic_fails
         (clasimpLib.CS_CLARSIMP_TAC
            (clasetLib.the_claset ())
            (clasimpLib.clasimp_ss ()))
         ([], ``clasimp_cs_clarsimp_unchanged:bool``))

val _ =
  check
    ("CLARSIMP_TAC still splits a conditional assumption",
     fn () =>
       let
         val goal =
           ([``P (if b then x:'a else y) : bool``],
            ``clasimp_split_residue:bool``)
         val residues =
           residual (clasimpLib.CLARSIMP_TAC []) goal
         fun clean (assumptions, conclusion) =
           not
             (List.exists
                (can (find_term boolSyntax.is_cond))
                (conclusion :: assumptions))
       in
         length residues = 2 andalso List.all clean residues
       end)

val auto_logic_goals : Abbrev.goal list =
  [([], ``((P ==> Q) /\ P) ==> Q``),
   ([], ``(!x:'a. P x ==> Q x) ==> P a ==> Q a``),
   ([], ``(P \/ Q) ==> (P ==> R) ==> (Q ==> R) ==> R``),
   ([], ``(~P ==> P) ==> P``)]

val auto_native_goals : Abbrev.goal list =
  [([], ``MEM (x:'a) (x :: xs)``),
   ([], ``THE (SOME (x:'a)) = x``),
   ([],
    ``((x:'a) IN (s UNION t)) =
      (x IN s \/ x IN t)``)]

val auto_goals = auto_logic_goals @ auto_native_goals

val _ =
  check
    ("AUTO_TAC solves translated auto regressions and HOL4 goals",
     fn () =>
       List.all
         (valid_closes (clasimpLib.AUTO_TAC []))
         auto_goals)

(* A commuting assumption applied in the direction the term order does
   not take downwards.  Read schematically the rule is permutative and is
   refused; with its condition discharged from the goal's own assumption
   the terms it speaks of are local constants to matching, and what is
   left is an ordinary rewrite at one redex.  Only after it has fired
   does the conditional assumption close the goal -- the condition holds
   of [clasimp_perm_a], which the commutation moves into the argument
   that assumption reads.  Dropping the condition's assumption takes the
   instance away and nothing else closes the goal, which is what says the
   rewrite is doing the work.  Nothing here is a benchmark entry. *)
val permutation_rule =
  ``!x y : num. clasimp_perm_R x y ==> (x - y = y - x)``

val permutation_condition =
  ``clasimp_perm_R (clasimp_perm_a : num) (clasimp_perm_b : num) : bool``

val permutation_context =
  [``EVEN (clasimp_perm_a : num)``,
   ``!x y : num. EVEN y ==> EVEN (x - y)``]

val permutation_target =
  ``EVEN ((clasimp_perm_a : num) - (clasimp_perm_b : num))``

val _ =
  check
    ("AUTO_TAC commutes an assumption at the redex its condition pins",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC [])
         (permutation_rule :: permutation_condition :: permutation_context,
          permutation_target))

val _ =
  check
    ("AUTO_TAC leaves a commuting assumption alone with nothing to pin it",
     fn () =>
       let
         val goal = (permutation_rule :: permutation_context,
                     permutation_target)
       in
         tactic_fails (clasimpLib.AUTO_TAC []) goal orelse
         not (valid_closes (clasimpLib.AUTO_TAC []) goal)
       end)

val _ =
  check
    ("AUTO_TAC instantiates commuting rules for a constant at two types",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC [])
         ([``!x y : num. cache_num_R x y ==> ((x, y) = (y, x))``,
           ``!x y : bool. cache_bool_R x y ==> ((x, y) = (y, x))``,
           ``cache_num_R (a : num) (b : num) : bool``,
           ``cache_bool_R (c : bool) (d : bool) : bool``,
           ``cache_num_P ((b : num), (a : num)) : bool``,
           ``cache_bool_P ((d : bool), (c : bool)) : bool``],
          ``cache_num_P ((a : num), (b : num)) /\
            cache_bool_P ((c : bool), (d : bool))``))

val _ =
  check
    ("AUTO_TAC instantiates one commuting assumption at distinct redexes",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC [])
         (permutation_rule :: permutation_condition :: permutation_context @
          [``clasimp_perm_R (clasimp_perm_e : num)
                            (clasimp_perm_f : num) : bool``,
           ``EVEN (clasimp_perm_e : num)``,
           ``(clasimp_perm_Q : num -> bool)
              ((clasimp_perm_c : num) - (clasimp_perm_d : num))``],
          boolSyntax.mk_conj
            (permutation_target,
             ``EVEN ((clasimp_perm_e : num) - (clasimp_perm_f : num))``)))

(* The same instance where the goal closes without it: the condition's
   assumption now holds of [clasimp_perm_b], which the redex as written
   already puts in the argument the conditional assumption reads.
   Isabelle's search makes an instance in the branch that takes it, and
   its simplifier leaves this goal as written; commuted everywhere, the
   redex would ask the conditional assumption about [clasimp_perm_a]
   instead, and nothing would close it. *)
val _ =
  check
    ("a commuting assumption is not applied where the goal closes without it",
     fn () =>
       let
         val goal =
           (permutation_rule :: permutation_condition ::
            [``EVEN (clasimp_perm_b : num)``, List.last permutation_context],
            permutation_target)
       in
         valid_closes (clasimpLib.AUTO_TAC []) goal andalso
         valid_closes (clasimpLib.FORCE_TAC []) goal
       end)

(* Where a later step needs the commuted redex -- a witness the context
   states commuted, an assumption that has to be instantiated at it -- the
   commutation closes nothing by itself.  A search takes the commuted goal
   as a step where its other steps run out, as Isabelle's search takes the
   step that makes the instance, and auto runs its method on the commuted
   goal where it makes no progress on the goal as written.  Nothing here
   is a benchmark entry. *)
val commuted_witness_goals : (string * Abbrev.goal) list =
  [("a witness stated commuted",
    ([``SS (cc : num) (clasimp_perm_b - clasimp_perm_a : num) : bool``],
     ``?w : num. SS w (clasimp_perm_a - clasimp_perm_b : num)``)),
   ("a witness of a commuted goal",
    ([``SS (cc : num) (clasimp_perm_a - clasimp_perm_b : num) : bool``],
     ``?w : num. SS w (clasimp_perm_b - clasimp_perm_a : num)``)),
   ("an assumption instantiated at the commuted redex",
    ([``!z : num. TT z ==> SS z (clasimp_perm_b - clasimp_perm_a : num)``,
      ``TT (cc : num) : bool``],
     ``?w : num. SS w (clasimp_perm_a - clasimp_perm_b : num)``)),
   ("a conjunct on the redex as written beside one needing it commuted",
    (``SS (cc : num) (clasimp_perm_b - clasimp_perm_a : num) : bool`` ::
     permutation_context,
     boolSyntax.mk_conj
       (permutation_target,
        ``?w : num. SS w (clasimp_perm_a - clasimp_perm_b : num)``)))]

val _ =
  List.app
    (fn (name, (assumptions, target)) =>
       check
         ("AUTO_TAC, FORCE_TAC and FASTFORCE_TAC close " ^ name,
          fn () =>
            let
              val goal =
                (permutation_rule :: permutation_condition :: assumptions,
                 target)
            in
              List.all (fn tactic => valid_closes tactic goal)
                [clasimpLib.AUTO_TAC [], clasimpLib.FORCE_TAC [],
                 clasimpLib.FASTFORCE_TAC []]
            end))
    commuted_witness_goals

(* Where nothing else applies, auto commutes the redex and leaves what
   remains, as Isabelle's simplifier, which commutes it in one direction,
   does there; it does not fail for want of progress.  Not a benchmark
   entry. *)
val _ =
  check
    ("AUTO_TAC leaves the commuted goal where nothing else applies",
     fn () =>
       case residual (clasimpLib.AUTO_TAC [])
              ([permutation_rule, permutation_condition],
               ``(clasimp_perm_Q : num -> bool)
                   ((clasimp_perm_a : num) - (clasimp_perm_b : num))``) of
           [(_, conclusion)] =>
             aconv conclusion
               ``(clasimp_perm_Q : num -> bool)
                   ((clasimp_perm_b : num) - (clasimp_perm_a : num))``
         | _ => false)

(* The one-shot simplification takes a commuting instance where
   commuting makes the goal meet its context, also where the goal does
   not close: [clasimp_perm_P (a - b)] commuted is an assumption, and
   [x = y] is left.  Not a benchmark entry. *)
val _ =
  check
    ("asm_full_simp commutes where the goal meets its context and stays",
     fn () =>
       case residual
              (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) [])
              ([permutation_rule, permutation_condition,
                ``(clasimp_perm_P : num -> bool)
                    ((clasimp_perm_b : num) - (clasimp_perm_a : num))``],
               ``(clasimp_perm_P : num -> bool)
                   ((clasimp_perm_a : num) - (clasimp_perm_b : num)) /\
                 (x : num) + 0 = y``) of
           [(_, conclusion)] => aconv conclusion ``(x : num) = y``
         | _ => false)

(* Two rules stating the permutation under two conditions give one
   instance, and auto treats it as it treats the instance one rule
   gives: in the branch of [clasimp_perm_W] the commuted conjunct meets
   nothing and is left as written.  Not a benchmark entry. *)
val _ =
  check
    ("AUTO_TAC takes an instance two rules give as the one it is",
     fn () =>
       let
         val second_rule =
           ``!x y : num. clasimp_perm_S x y ==> (x - y = y - x)``
         val second_condition =
           ``clasimp_perm_S (clasimp_perm_a : num) (clasimp_perm_b : num)
               : bool``
         val context =
           [``(clasimp_perm_P : num -> bool)
                ((clasimp_perm_b : num) - (clasimp_perm_a : num)) \/
              clasimp_perm_W``]
         val conclusion =
           ``(clasimp_perm_P : num -> bool)
               ((clasimp_perm_a : num) - (clasimp_perm_b : num)) /\
             (x : num) + 0 = y``
         fun left assumptions =
           map #2
             (residual (clasimpLib.AUTO_TAC [])
                (assumptions @ context, conclusion))
       in
         ListPair.allEq (uncurry aconv)
           (left [permutation_rule, second_rule, permutation_condition,
                  second_condition],
            left [permutation_rule, permutation_condition])
       end)

val auto_linarith_rewrite =
  hd (Drule.CONJUNCTS arithmeticTheory.MIN_EQ_LE)

val auto_linarith_tactic =
  clasimpLib.AUTO_TAC
    [clasetLib.Simp auto_linarith_rewrite]

val auto_linarith_goal : Abbrev.goal =
  ([``(x:num) <= y``, ``y <= z``], ``MIN x z = x``)

val _ =
  check
    ("AUTO_TAC discharges a linear-arithmetic rewrite condition",
     fn () => valid_closes auto_linarith_tactic auto_linarith_goal)

val auto_arith_fact_goal : Abbrev.goal =
  ([``(x:num) ** 2 <= y``], ``MIN x y = x``)

val _ =
  check
    ("AUTO_TAC reads [arith] facts dynamically and leaves the set clean",
     fn () =>
       tactic_fails auto_linarith_tactic auto_arith_fact_goal andalso
       with_arith_fact
         (fn () =>
           valid_closes auto_linarith_tactic auto_arith_fact_goal) andalso
       tactic_fails auto_linarith_tactic auto_arith_fact_goal)

fun unbudgeted_in ctxt =
  simpLib.ASM_SIMP_TAC (clasimpLib.clasimp_ss_of ctxt)
    [auto_linarith_rewrite]

val _ =
  check
    ("the unbudgeted clasimp simpset reads the [arith] set of its context",
     fn () => follows_arith_context unbudgeted_in
                 auto_arith_fact_goal)

val _ =
  check
    ("AUTO_TAC reads the [arith] set of its context",
     fn () => follows_arith_context (fn _ => auto_linarith_tactic)
                 auto_arith_fact_goal)

(* A proof's clasimp.trace setting is that of the context its tactic is
   applied in, which here differs from the ambient one both ways.  Only
   the stage that solves the goal reports, so a goal no stage solves
   reports nothing. *)
fun auto_trace_messages ambient level goal =
  let
    val messages = ref ([] : string list)
    val ctxt =
      HOLFlags.set_flagC (traceUtil.flag clasimpLib.tracer, level)
        (Context.snapshot ())
    fun run () =
      SOME (#1 (Tactical.VALID (clasimpLib.AUTO_TAC []) goal ctxt))
      handle HOL_ERR _ => NONE
    val residues =
      HOLFlags.with_flags [(traceUtil.flag clasimpLib.tracer, ambient)]
        (Lib.with_flag (Feedback.MESG_outstream,
           fn message => messages := message :: !messages)
           (Context.in_proof run)) ()
  in
    (residues,
     List.filter (String.isSubstring "search solved at stage")
       (!messages))
  end

val _ =
  check
    ("AUTO_TAC traces at the level of the context it is applied in",
     fn () =>
       let
         val witnessed =
           ([], ``(?x:'a. P x) /\ (!x. P x ==> Q x) ==> ?x. Q x``)
         val unwitnessed = ([], ``?x:'a. P x``)
       in
         (case auto_trace_messages 0 1 witnessed of
              (SOME [], [_]) => true
            | _ => false) andalso
         (case auto_trace_messages 1 0 witnessed of
              (SOME [], []) => true
            | _ => false) andalso
         (case auto_trace_messages 0 1 unwitnessed of
              (NONE, []) => true
            | _ => false)
       end)

(* Isabelle's arithmetic simprocs answer an atom wherever the traversal
   meets one, so the layer's simpset carries a decision procedure beside
   its rewrites.  An implication between two bounds is a rewrite for
   nothing: only that procedure closes it. *)
val auto_arith_atom = ``~((m:num) < n) ==> ~(SUC m < n)``

val _ =
  check
    ("the simpset decides an arithmetic atom rewriting leaves standing",
     fn () =>
       aconv
         (boolSyntax.rhs (concl
            (Conv.QCONV
              (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [])
              auto_arith_atom)))
         boolSyntax.T)

(* The other half of that layer: deciding an atom is not normalising a
   term, and two spellings of one sum must not be left side by side for
   the search to rediscover. *)
val auto_arith_spellings =
  (``(x:num) + (y + z)``, ``(z:num) + (y + x)``)

val _ =
  check
    ("the simpset gives two spellings of a sum one normal form",
     fn () =>
       let
         fun normal_form tm =
           boolSyntax.rhs (concl
             (Conv.QCONV
               (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) []) tm))
       in
         aconv (normal_form (fst auto_arith_spellings))
               (normal_form (snd auto_arith_spellings))
       end)

val _ =
  check
    ("CS_AUTO_TAC uses the supplied claset and simpset",
     fn () =>
       List.all
         (valid_closes
            (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
              (clasetLib.the_claset ())
              (clasimpLib.clasimp_ss ())))
         auto_logic_goals)

val _ =
  check
    ("AUTO_DEPTH_TAC accepts explicit blast and depth bounds",
     fn () =>
       let
         val x = mk_var ("clasimp_auto_depth_x", Type.ind)
         val y = mk_var ("clasimp_auto_depth_y", Type.ind)
         val body =
           boolSyntax.mk_conj
             (boolSyntax.mk_eq (x, x), boolSyntax.mk_eq (y, y))
         val goal =
           ([], boolSyntax.mk_exists
             (x, boolSyntax.mk_exists (y, body)))
         fun auto blast =
           clasimpLib.CS_AUTO_TAC {blast = blast, depth = 0}
             (clasetLib.the_claset ()) simpLib.empty_ss
         val witness = mk_var ("clasimp_auto_witness", Type.ind)
         val constant = mk_var ("clasimp_auto_constant", Type.ind)
         val predicate =
           mk_var
             ("clasimp_auto_predicate", Type.ind --> Type.bool)
         val fact = mk_comb (predicate, constant)
         val depth_goal =
           ([fact], boolSyntax.mk_exists
             (witness, mk_comb (predicate, witness)))
         fun depth_auto depth =
           clasimpLib.CS_AUTO_TAC {blast = 0, depth = depth}
             (clasetLib.the_claset ()) simpLib.empty_ss
       in
         tactic_fails (auto 0) goal andalso
         valid_closes (auto 2) goal andalso
         tactic_fails (depth_auto 0) depth_goal andalso
         valid_closes (depth_auto 1) depth_goal andalso
         valid_closes
           (clasimpLib.AUTO_DEPTH_TAC {blast = 4, depth = 2} [])
           ([], ``(~clasimp_auto_bound_p ==>
                    clasimp_auto_bound_p) ==>
                   clasimp_auto_bound_p``)
       end)

val _ =
  check
    ("AUTO_TAC returns an exact non-closing residue",
     fn () =>
       let
         val goal =
           ([], ``clasimp_auto_p ==> clasimp_auto_q``)
         val expected =
           [([], ``clasimp_auto_q:bool``)]
       in
         same_goals
           (residual (clasimpLib.AUTO_TAC []) goal)
           expected
       end)

val _ =
  check
    ("AUTO_TAC fails exactly when its script changes nothing",
     fn () =>
       tactic_fails
         (clasimpLib.AUTO_TAC [])
         ([], ``clasimp_auto_unchanged:bool``))

val _ =
  check
    ("CS_AUTO_TAC fails exactly when its script changes nothing",
     fn () =>
       tactic_fails
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            (clasetLib.the_claset ())
            (clasimpLib.clasimp_ss ()))
         ([], ``clasimp_cs_auto_unchanged:bool``))

val auto_idempotence_goals : Abbrev.goal list =
  [([], ``T /\ clasimp_auto_stable_a``),
   ([], ``clasimp_auto_stable_b ==> clasimp_auto_stable_c``),
   ([``P (if clasimp_auto_stable_b then x:'a else y) : bool``],
    ``clasimp_auto_stable_d:bool``)]

val _ =
  check
    ("AUTO_TAC residues are idempotent without blast instantiations",
     fn () =>
       List.all
         (fn goal =>
           let
             val residues =
               residual (clasimpLib.AUTO_TAC []) goal
           in
             not (null residues) andalso
             List.all
               (tactic_fails (clasimpLib.AUTO_TAC []))
               residues
           end)
         auto_idempotence_goals)

fun goal_has_cond (assumptions, conclusion) =
  List.exists
    (can (find_term boolSyntax.is_cond))
    (conclusion :: assumptions)

val _ =
  check
    ("AUTO_TAC splits if where srw_ss simplification does not",
     fn () =>
       let
         val goal =
           ([``P (if clasimp_auto_split_b then
                    clasimp_auto_split_x:'a
                  else clasimp_auto_split_y) : bool``],
            ``clasimp_auto_split_result:bool``)
         val plain =
           residual
             (simpLib.SIMP_TAC (BasicProvers.srw_ss ()) [])
             goal
         val automatic =
           residual (clasimpLib.AUTO_TAC []) goal
       in
         case plain of
             [residue] =>
               goal_has_cond residue andalso
               length automatic = 2 andalso
               not (List.exists goal_has_cond automatic)
           | _ => false
       end)

val _ =
  check
    ("AUTO_TAC splits datatype cases where srw_ss does not",
     fn () =>
       let
         val goal =
           ([``P (case xs:'a list of
                    [] => clasimp_auto_case_x
                  | h::t => clasimp_auto_case_y) : bool``],
            ``clasimp_auto_case_result:bool``)
         val plain =
           residual
             (simpLib.SIMP_TAC (BasicProvers.srw_ss ()) [])
             goal
         val automatic =
           residual (clasimpLib.AUTO_TAC []) goal
         fun has_case (assumptions, conclusion) =
           List.exists
             (can (find_term TypeBase.is_case))
             (conclusion :: assumptions)
       in
         case plain of
             [residue] =>
               has_case residue andalso
               length automatic = 2 andalso
               not (List.exists has_case automatic)
           | _ => false
       end)

(* Assumed for the second reading, the induction rule rewrites without
   end.  That reading may only close the goal, so the goal the first
   leaves is the call's answer when the second spends the budget. *)
val _ =
  check
    ("AUTO_TAC leaves the goal it reached when a fact's second reading \
     \spends the budget",
     fn () =>
       leaves [([], ``spent_p 3:bool``)]
         (clasimpLib.AUTO_TAC [FINITE_INDUCT])
         ([], ``p ==> p /\ spent_p 3``))

val _ =
  check
    ("FORCE proves two dependent complete inductions from a cold start",
     fn () =>
       (linarithLib.clear_linarith_caches ();
        valid_closes
          (clasimpLib.FORCE_TAC [arithmeticTheory.COMPLETE_INDUCTION])
          ([``!n. (!m. m < n ==> (Q:num->bool) m) ==> Q n``,
            ``!n. (!m. m < n ==> (P:num->bool) m) /\ (Q:num->bool) n
                  ==> P n``],
           ``(P:num->bool) k``)))

val _ =
  check
    ("FORCE uses a complete induction beside a successor step",
     fn () =>
       (linarithLib.clear_linarith_caches ();
        valid_closes
          (clasimpLib.FORCE_TAC
             [clasetLib.Intro arithmeticTheory.COMPLETE_INDUCTION])
          ([``(D:num->bool) 0``, ``!n. D n ==> D (SUC n)``,
            ``!n. (!m. m < n ==> (D:num->bool) m) ==> D n``,
            ``B:bool``, ``(H:num->bool) c``],
           ``(!n. (D:num->bool) n) /\ B``)))

val _ =
  check
    ("FORCE uses dependent inductions in a conditional guard",
     fn () =>
       (linarithLib.clear_linarith_caches ();
        valid_closes
          (clasimpLib.FORCE_TAC [arithmeticTheory.COMPLETE_INDUCTION])
          ([``(A:num->bool) a``,
            ``!n. (!m. m < n ==> (Q:num->bool) m) ==> Q n``,
            ``!n. (!m. m < n ==> (P:num->bool) m) /\ (Q:num->bool) n
                  ==> P n``],
           ``(A:num->bool) (if (P:num->bool) k then a else b)``)))

(* Simplifying the step before the base case can invoke the same
   induction again on the statements about sets in its own step. *)
val _ =
  check
    ("a failing premise need not start the induction step again",
     fn () =>
       List.all
         (fn rule =>
            let val goal = ([], boolSyntax.mk_imp (``p:bool``, concl rule))
            in
              valid_closes (clasimpLib.AUTO_TAC [rule]) goal andalso
              valid_closes (clasimpLib.CLARSIMP_TAC [rule]) goal
            end)
         [FINITE_INDUCT, FINITE_INDUCT_STRONG])

val _ =
  check
    ("AUTO derives reflexivity from the two implication axioms and detachment",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC [])
         ([], ``(!x y. (pred : 'a -> bool) (impf x (impf y x))) ==>
                (!x y z. pred (impf (impf x (impf y z))
                                   (impf (impf x y) (impf x z)))) ==>
                (!x y. pred (impf x y) /\ pred x ==> pred y) ==>
                !x. pred (impf x x)``))

(* The whole condition may still have a proof when neither conjunct
   can be proved by itself. *)
val premise_p_def =
  new_definition ("premise_p_def", ``premise_p (n:num) = T``)
val premise_q_def =
  new_definition ("premise_q_def", ``premise_q (n:num) = T``)
val premise_r_def =
  new_definition ("premise_r_def", ``premise_r (n:num) = T``)
val premise_c_def =
  new_definition ("premise_c_def", ``premise_c (n:num) = T``)
val premise_link_def =
  new_definition ("premise_link_def", ``premise_link (n:num) (m:num) = T``)
val premise_also_def =
  new_definition ("premise_also_def", ``premise_also (n:num) (b:bool) = b``)
fun premise_rule statement =
  clasetLib.Simp
    (Tactical.prove
       (statement,
        Rewrite.REWRITE_TAC
          [premise_p_def, premise_q_def, premise_r_def, premise_c_def,
           premise_link_def, premise_also_def]))
val premises_rule =
  premise_rule ``!n. premise_p n /\ premise_q n ==> premise_c n``
fun premises_prove facts assumptions =
  List.all
    (fn tactic =>
       valid_closes (tactic facts) (assumptions, ``premise_c (a:num)``))
    [clasimpLib.CLARSIMP_TAC, clasimpLib.AUTO_TAC, clasimpLib.FASTFORCE_TAC]

val _ =
  check
    ("a cited or assumed rewrite can take the whole condition",
     fn () =>
       List.all
         (fn (statement, assumption) =>
            premises_prove [premises_rule, premise_rule statement]
              [assumption] andalso
            premises_prove [premises_rule] [statement, assumption])
         [(``!n. premise_p n /\ premise_q n <=> premise_r n``,
           ``premise_r (a:num)``),
          (``!b n. b /\ premise_q n <=> premise_also n b``,
           ``premise_also a (premise_p a)``)])

val _ =
  check
    ("a retained assumption filter can prove the whole conjunction",
     fn () =>
       let
         val fact = ``premise_r 0``
         val result = Tactical.prove
           (``premise_r 0 ==> premise_p 0 /\ premise_q 0``,
            Rewrite.REWRITE_TAC [premise_r_def,premise_p_def,premise_q_def])
         val whole = Drule.EQT_INTRO (Thm.MP result (Thm.ASSUME fact))
         fun expand (item as (th,control)) =
           if boolSyntax.tmem fact (hyp th) andalso
              aconv (concl th) (boolSyntax.mk_eq (fact,boolSyntax.T)) then
             [item, (whole,control)]
           else [item]
         val fragment = simpLib.SSFRAG
           {name=NONE,convs=[],rewrs=[],ac=[],congs=[],dprocs=[],
            filter=SOME expand}
         val ss = simpLib.clear_rules
           (simpLib.++ (pureSimps.pure_ss,fragment))
       in
         valid_closes
           (clasimpLib.CS_CLARSIMP_USING_TAC clasetLib.empty_cs ss
              [premises_rule]) ([fact], ``premise_c 0``)
       end)

val _ =
  check
    ("a witness can let a rewrite prove a conjunction as a whole",
     fn () =>
       premises_prove
         [premises_rule,
          premise_rule
            ``!n m. premise_link n m ==>
                    (premise_p n /\ premise_q n <=> premise_r m)``]
         [``premise_link a b``, ``premise_r (b:num)``])

val _ =
  check
    ("arithmetic proves a conjunct of a rule's condition",
     fn () =>
       List.all
         (fn statement =>
            premises_prove [premise_rule statement]
              [``premise_p (a:num)``, ``a < 3n``])
         [``!n. n < 5 /\ premise_p n ==> premise_c n``,
          ``!n. premise_p n /\ n < 5 /\ n < 5 ==> premise_c n``])

val _ =
  check
    ("a single true conjunct does not establish a rule's condition",
     fn () =>
       List.all
         (fn assumption =>
            tactic_fails (clasimpLib.CLARSIMP_TAC [premises_rule])
              ([assumption], ``premise_c (a:num)``))
         [``premise_p (a:num)``, ``premise_q (a:num)``])

val _ =
  check
    ("FORCE_TAC solves translated force regressions and HOL4 goals",
     fn () =>
       List.all
         (valid_closes (clasimpLib.FORCE_TAC []))
         force_goals)

val _ =
  check
    ("CS_FORCE_TAC uses the supplied claset and simpset",
     fn () =>
       List.all
         (valid_closes
            (clasimpLib.CS_FORCE_TAC
              (clasetLib.the_claset ())
              (clasimpLib.clasimp_ss ())))
         force_goals)

val _ =
  check
    ("FORCE_TAC and CS_FORCE_TAC fail unless they close the goal",
     fn () =>
       tactic_fails
         (clasimpLib.FORCE_TAC [])
         force_negative_goal andalso
       tactic_fails
         (clasimpLib.CS_FORCE_TAC
            (clasetLib.the_claset ())
            (clasimpLib.clasimp_ss ()))
         force_negative_goal)

(* Symmetry never reaches [force_spent_R b a] from [force_spent_R a c],
   and instantiating the symmetry rule has no end, so FORCE's search runs
   until its own work budget is spent.  A depth-first search proves
   [spent_qq a] from [spent_qq (spent_ff a)], and that from
   [spent_qq (spent_ff (spent_ff a))], without end, so it too runs until
   the tactic's own budget is spent. *)
val _ = new_constant ("spent_qq", ``:num -> bool``)
val spent_ff_def =
  new_definition ("spent_ff_def", ``spent_ff (x:num) = x``)
val spent_rule =
  Tactical.prove
    (``!x. spent_qq (spent_ff x) ==> spent_qq x``,
     Rewrite.REWRITE_TAC [spent_ff_def])

val _ =
  check
    ("clasimp tactics fail when their work budget is spent",
     fn () =>
       let
         val symmetric : Abbrev.goal =
           ([],
            ``(!x y : num. force_spent_R x y ==> force_spent_R y x) /\
              force_spent_R a c ==> force_spent_R (b : num) a``)
         val growing : Abbrev.goal = ([], ``spent_qq a``)
         val rules = [clasetLib.Intro spent_rule]
         val cs =
           clasetLib.add_rule
             {kind = clasetRules.Intro, safe = false, prio = NONE}
             ("spent_rule", spent_rule) (clasetLib.the_claset ())
         val ss = clasimpLib.clasimp_ss ()
       in
         tactic_fails (clasimpLib.FORCE_TAC []) symmetric andalso
         tactic_fails
           (clasimpLib.CS_FORCE_TAC (clasetLib.the_claset ()) ss)
           symmetric andalso
         tactic_fails (clasimpLib.FASTFORCE_TAC rules) growing andalso
         tactic_fails (clasimpLib.CS_FASTFORCE_TAC cs ss) growing andalso
         tactic_fails (clasimpLib.SLOWSIMP_TAC rules) growing
       end)

(* Each application of the rule takes a premise that the rule rewrites in
   turn, so the nested subject doubles the work at every level and spends
   the budget the simplifying tactics allocate for themselves. *)
val costly_f_def = new_definition ("costly_f_def", ``costly_f (x:num) = x``)
val costly_p_def = new_definition ("costly_p_def", ``costly_p (x:num) = T``)
val costly_rule =
  Tactical.prove
    (``!x. costly_p x ==> (costly_f x = x)``,
     Rewrite.REWRITE_TAC [costly_f_def])
val costly_subject =
  mk_comb (``costly_p``, funpow 18 (curry mk_comb ``costly_f``) ``a:num``)

val _ =
  check
    ("a simplification that spends its budget fails within TRY and ORELSE",
     fn () =>
       let
         val goal : Abbrev.goal = ([], costly_subject)
         fun kept simplify =
           let val tactic = simplify boolSimps.bool_ss [costly_rule]
           in
             leaves [goal] (Tactical.TRY tactic) goal andalso
             leaves [goal] (Tactical.ORELSE (tactic, Tactical.ALL_TAC)) goal
           end
         fun in_a_search ss theorems =
           let
             val {simplify, whole, ...} =
               clasimpLib.search_simp
                 {cascade = false, anew = true,
                  budgets = clasimpLib.whole_budgets (),
                  pieces = Lib.K [], spent = fn () => ()} ss theorems
           in
             Tactical.ORELSE (simplify, whole)
           end
       in
         kept clasimpLib.asm_full_simp andalso
         kept clasimpLib.safe_asm_full_simp andalso
         kept in_a_search
       end)

(* Only the wrapper's step fails; the search takes its others. *)
val _ =
  check
    ("FAST goes on when a simp wrapper's step spends its budget",
     fn () =>
       closes
         (NTactical.DETERM
            (classicalLib.CS_FAST_TAC
               (clasimpLib.add_simp_wrapper boolSimps.bool_ss [costly_rule]
                  (clasetLib.the_claset ()))))
         ([costly_subject, ``costly_q (a:num) : bool``],
          ``?x:num. costly_q x``))

(* A _BUDGETED tactic charges its caller's budget, and a budget that
   runs out is the caller's to see, wherever in the tactic it runs out:
   in the simplification that takes a goal's commuting instance too, and
   at the last charge.  The review of 2026-12-21 found that one swallowed
   there, and that a later charge raised it again (R5). *)
val _ =
  check
    ("a _BUDGETED tactic raises LimitReached wherever its budget runs out",
     fn () =>
       let
         val goal : Abbrev.goal =
           ([permutation_rule, permutation_condition],
            ``(clasimp_perm_Q : num -> bool)
                ((clasimp_perm_a : num) - (clasimp_perm_b : num))``)
         fun run budget tactic =
           ignore (test_valid (tactic budget []) goal)
           handle Feedback.HOL_ERR _ => ()
         fun normalization limit =
           searchBudget.create
             {candidates = NONE, applications = NONE,
              normalization = SOME limit}
         fun spent tactic limit =
           (run (normalization limit) tactic; false)
           handle searchBudget.LimitReached _ => true
         (* What a call costs once earlier runs have filled the caches, so
            that one unit less than it is refused at the very last charge.
            The first runs cost more, and how many do depends on the
            tests before this one. *)
         fun settled tactic previous =
           let
             val funded = searchBudget.unbounded ()
             val _ = run funded tactic
             val needed = #normalization (searchBudget.usage funded)
           in
             if needed = previous then needed else settled tactic needed
           end
         fun short tactic =
           let
             val needed = settled tactic 0
           in
             List.all (spent tactic) [0, needed div 2, needed - 1]
           end
       in
         short clasimpLib.CLARSIMP_TAC_BUDGETED andalso
         short clasimpLib.FORCE_TAC_BUDGETED
       end)

(* One implication is needed as a premise, for its own premise to be
   proved, and the other as a rewrite, at a type that the goal does not
   name: a rule brings it in, or a rewrite of the simpset. *)
val _ =
  let
    fun proved (rules, term) =
      Tactical.prove (term, Rewrite.REWRITE_TAC rules)
    val given = new_definition ("both_given_def",
      ``both_given (s:'a) = T``)
    val wanted = new_definition ("both_wanted_def",
      ``both_wanted (s:'a) = T``)
    val holds = new_definition ("both_holds_def",
      ``both_holds (x:'a) = T``)
    val left = new_definition ("both_left_def",
      ``both_left (x:'a) = x``)
    val right = new_definition ("both_right_def",
      ``both_right (x:'a) = x``)
    val closed = new_definition ("both_closed_def", ``both_closed = T``)
    val facts =
      [proved ([wanted], ``!s:'a. both_given s ==> both_wanted s``),
       proved ([left, right],
         ``!x:'a. both_holds x ==> (both_left x = both_right x)``),
       clasetLib.Intro (proved ([given], ``!s:num set. both_given s``))]
    val by_rule =
      proved ([closed], ``both_holds (both_left T) ==> both_closed``)
    val by_rewrites =
      [proved ([closed, holds], ``both_closed = both_holds (both_left T)``),
       proved ([holds], ``both_holds (both_right T) = T``),
       proved ([holds], ``both_holds T = T``)]
    val target = ``both_wanted {3} /\ both_closed``
  in
    check
      ("FASTFORCE_TAC rewrites by a fact at a type a rule brings in",
       fn () =>
         closes (clasimpLib.FASTFORCE_TAC (clasetLib.Intro by_rule :: facts))
           ([``both_holds (both_right T)``, ``both_holds T``], target));
    check
      ("FASTFORCE_TAC rewrites by a fact at a type a rewrite brings in",
       fn () =>
         closes
           (clasimpLib.FASTFORCE_TAC (map clasetLib.Simp by_rewrites @ facts))
           ([], target))
  end

(* The cases of the first two implications need different witnesses, and
   both premises of the third share the one of their case. *)
val _ =
  let
    fun proved (definition, term) =
      Tactical.prove (term, Rewrite.REWRITE_TAC [definition])
    val part = new_definition ("case_part_def", ``case_part (x:num) = T``)
    val done = new_definition ("case_done_def", ``case_done = T``)
    val facts =
      [proved (part, ``p ==> case_part a``),
       proved (part, ``q ==> case_part b``),
       proved (done, ``!x. case_part x /\ fine x ==> case_done``)]
  in
    check
      ("AUTO_TAC closes each case of the cited implications",
       fn () =>
         closes (clasimpLib.AUTO_TAC facts)
           ([``fine (a:num) : bool``, ``fine (b:num) : bool``,
             ``p \/ q``], ``case_done``))
  end

(* The simplifier takes a charge refused while it proves a condition for
   a condition it cannot prove, and goes on. *)
val limited_g_def =
  new_definition ("limited_g_def", ``limited_g (c:'a) (x:'a) = T``)
val limited_rule =
  Tactical.prove
    (``!x:'a c. (x = c ==> limited_r c) ==> limited_g c x``,
     Rewrite.REWRITE_TAC [limited_g_def])

val _ =
  check
    ("a _BUDGETED tactic raises a LimitReached met in a rule's condition",
     fn () =>
       let
         val goal : Abbrev.goal =
           ([], ``limited_r (d:'a) ==> ?x. limited_g c x /\ x = d``)
         fun spent limit =
           (ignore
              (test_valid
                 (clasimpLib.CLARSIMP_TAC_BUDGETED
                    (searchBudget.create
                       {candidates = NONE, applications = limit,
                        normalization = NONE}) [limited_rule]) goal);
            false)
           handle searchBudget.LimitReached _ => true
       in
         spent (SOME 0) andalso spent (SOME 1) andalso not (spent NONE)
       end)

(* Allow insertion of limited_rule; a zero allowance would stop there,
   before the simplifier tries the condition. *)
val _ =
  check
    ("a refusal in a condition stays visible through a caller's child",
     fn () =>
       let
         val root = searchBudget.create
           {candidates=NONE, applications=SOME 1, normalization=NONE}
         val child = searchBudget.child root
           {candidates=NONE, applications=NONE, normalization=NONE}
         val refused = searchBudget.refused_since root
         val goal = ([], ``limited_r (d:'a) ==> ?x. limited_g c x /\ x = d``)
         val tac = clasimpLib.CLARSIMP_TAC_BUDGETED child [limited_rule]
       in
         case (outcome (Tactical.TRY tac) goal, refused ()) of
             (Cutoff (searchBudget.Application, used),
              SOME (searchBudget.LimitReached
                      (searchBudget.Application, u))) =>
               #applications used = 1 andalso used = u
           | _ => false
       end)

val force_witness_goals : (string * tactic * Abbrev.goal) list =
  [("complement",
    clasimpLib.FORCE_TAC [],
    ([``value = COMPL (candidate : 'a set)``],
     ``?witness : 'a set. value = COMPL witness``)),
   ("option case",
    clasimpLib.FORCE_TAC [],
    ([],
     ``(if flag then NONE else SOME (value : 'a)) = NONE \/
       ?witness.
         (if flag then NONE else SOME value) = SOME witness``))]

val _ =
  List.app
    (fn (name, tactic, goal) =>
      check
        ("FORCE synthesizes a " ^ name ^ " witness",
         fn () => valid_closes tactic goal))
    force_witness_goals

(* Isabelle's force_tac ends in first_best_tac alone: the method carries
   no tableau leg at all (src/Provers/clasimp.ML:167 @ Isabelle2025-2).
   Ours keeps one, taking bounded turns with best-first, so it cannot
   spend the budget before the leg that carries the parity runs.  The
   goal below is a partial map read at two points -- the shape Isabelle
   closes with force and with nothing weaker, neither simp nor fastforce
   nor blast.  Best-first closes it; the tableau does not return on it.
   The bound is what makes a regression a failure rather than a hang. *)
val force_partial_map_goal : Abbrev.goal =
  ([``(force_m : 'a -> 'b option) force_x = SOME force_e``,
    ``(force_m : 'a -> 'b option) force_a = NONE``],
   ``?k. (k = force_a ==> force_b = force_e) /\
         (k <> force_a ==> (force_m : 'a -> 'b option) k = SOME force_e)``)

val _ =
  check
    ("FORCE closes a partial-map goal its tableau leg does not return on",
     fn () =>
       Lib.total
         (autoTestTimeout.apply (Time.fromSeconds 30)
            (valid_closes (clasimpLib.FORCE_TAC [])))
         force_partial_map_goal = SOME true)

(* Problems 34 and 38 of Pelletier's.  Each has a short tableau proof,
   which the classical engines' turns are not to keep from its own. *)
val _ =
  check
    ("FORCE's tableau comes to its turn beside the classical engines",
     fn () =>
       List.all
         (fn goal =>
           Lib.total
             (autoTestTimeout.apply
                (Time.fromSeconds
                   (if Systeml.ML_SYSNAME = "mosml" then 120 else 30))
                (valid_closes (clasimpLib.FORCE_TAC []))) goal = SOME true)
         [([], ``((?x. !y. force_p (x:num) <=> force_p y) <=>
                  ((?x. force_q (x:num)) <=> (!y. force_q y))) <=>
                 ((?x. !y. force_q x <=> force_q y) <=>
                  ((?x. force_p x) <=> (!y. force_p y)))``),
          ([], ``(!x:num. force_p a /\ (force_p x ==>
                          (?y. force_p y /\ force_r x y)) ==>
                    (?z w. force_p z /\ force_r x w /\ force_r w z)) <=>
                 (!x. (~force_p a \/ force_p x \/
                       (?z w. force_p z /\ force_r x w /\ force_r w z)) /\
                      (~force_p a \/ ~(?y. force_p y /\ force_r x y) \/
                       (?z w. force_p z /\ force_r x w /\ force_r w z)))``)])

(* The tableau proves each copy with a part of its allowance, but not all
   of them with one. *)
val _ =
  check
    ("FORCE's tableau has its allowance for each goal it proves",
     fn () =>
       let
         val problem =
           ``(!x:num. force_p a /\ (force_p x ==>
                      (?y. force_p y /\ force_r x y)) ==>
                (?z w. force_p z /\ force_r x w /\ force_r w z)) <=>
             (!x. (~force_p a \/ force_p x \/
                   (?z w. force_p z /\ force_r x w /\ force_r w z)) /\
                  (~force_p a \/ ~(?y. force_p y /\ force_r x y) \/
                   (?z w. force_p z /\ force_r x w /\ force_r w z)))``
         fun copy n =
           Term.subst
             (map (fn v =>
                 let val (name, ty) = Term.dest_var v
                 in v |-> Term.mk_var (name ^ Int.toString n, ty) end)
                (Term.free_vars problem))
             problem
       in
         Lib.total
           (autoTestTimeout.apply
              (Time.fromSeconds
                 (if Systeml.ML_SYSNAME = "mosml" then 600 else 60))
              (valid_closes (clasimpLib.FORCE_TAC [])))
           ([], boolSyntax.list_mk_conj (List.tabulate (5, copy))) = SOME true
       end)

val _ =
  check
    ("FORCE preserves first-best expansions across small turns",
     fn () =>
       let
         val saved = !clasimpLib.force_schedule
         val small =
           {candidates = 1, applications = 1,
            normalization = 1}
         val large =
           {candidates = 5000, applications = 500,
            normalization = 5000}
         fun run slice =
           let
             val budget = searchBudget.unbounded ()
             val _ =
               clasimpLib.force_schedule :=
                 {best = slice, tableau = slice, depth = slice,
                  blast_depth = 0, classical_depth = 0}
             val closed =
               valid_closes
                 (clasimpLib.FORCE_TAC_BUDGETED budget [])
                 force_partial_map_goal
           in
             (closed, searchBudget.usage budget)
           end
         val ((small_closed, small_used),
              (large_closed, large_used)) =
           (run small, run large)
           handle exn =>
             (clasimpLib.force_schedule := saved; raise exn)
         val _ = clasimpLib.force_schedule := saved
       in
         small_closed andalso large_closed andalso
         #applications small_used > 1 andalso
         #applications small_used = #applications large_used
       end)

val force_maze_def = new_definition
  ("force_maze_def", ``force_maze (level:num) (x:num) = T``)
val force_exit_def = new_definition
  ("force_exit_def", ``force_exit (x:num) = T``)
val force_door_def = new_definition
  ("force_door_def", ``force_door (x:num) = force_exit x``)
val force_left_def = new_definition
  ("force_left_def", ``force_left (x:num) = x``)
val force_right_def = new_definition
  ("force_right_def", ``force_right (x:num) = x``)

(* Four choices of a way, and only the simplifier sees that one row
   of ways leads to the exit.  A classical search finds that; the tableau
   does not, and its first turn is as long as it may ever be. *)
val _ =
  check
    ("FORCE's tableau leaves the classical engines the call's budget",
     fn () =>
       let
         val num = numSyntax.term_of_int
         fun rule tm =
           clasetLib.Intro
             (Tactical.prove
                (tm, Rewrite.REWRITE_TAC
                       [force_maze_def, force_exit_def, force_door_def]))
         fun ways level =
           map (fn way =>
                  rule ``!x. force_maze ^(num (level + 1)) (^way x) ==>
                             force_maze ^(num level) x``)
             [``force_left``, ``force_right``]
         val saved = !clasimpLib.force_schedule
         val {best, depth, blast_depth, classical_depth, ...} = saved
         val long =
           {candidates = 1000000, applications = 10000,
            normalization = 100000}
       in
         Portable.finally
           (fn () => clasimpLib.force_schedule := saved)
           (fn () =>
             (clasimpLib.force_schedule :=
                {best = best, tableau = long, depth = depth,
                 blast_depth = blast_depth,
                 classical_depth = classical_depth};
              autoTestTimeout.apply
                (Time.fromSeconds
                   (if Systeml.ML_SYSNAME = "mosml" then 300 else 30))
                (valid_closes
                   (clasimpLib.FORCE_TAC
                      (clasetLib.Simp force_door_def ::
                       rule ``!x. force_door x ==> force_maze 4 x`` ::
                       List.concat (List.tabulate (4, ways)))))
                ([``force_exit (force_left (force_right
                      (force_left (force_right a))))``],
                 ``force_maze 0 a``)))
           ()
       end)

val chain_r_def = new_definition
  ("chain_r_def", ``chain_r (x:num) (y:num) = T``)
val chain_p_def = new_definition ("chain_p_def", ``chain_p (x:num) = T``)
val chain_q_def = new_definition ("chain_q_def", ``chain_q (x:num) = T``)
val chain_s_def = new_definition ("chain_s_def", ``chain_s (x:num) = T``)
val chain_t_def = new_definition
  ("chain_t_def", ``chain_t (x:num) (y:num) <=> chain_r x y``)

(* The tableau spends a level on each assumption the transitivity is used
   on, also where that does not help, so the depth a proof needs depends
   on the order of the assumptions. *)
val _ =
  check
    ("AUTO uses a transitivity whatever the assumptions' order",
     fn () =>
       let
         val transitive =
           Tactical.prove
             (``!x y z. chain_r x y ==> chain_r y z ==> chain_r x z``,
              Rewrite.REWRITE_TAC [chain_r_def])
         fun num n = mk_var ("n" ^ Int.toString n, numSyntax.num)
         fun link (m, n) =
           list_mk_comb (``chain_r``, [num m, num n])
         fun chain length =
           List.tabulate (length, fn n => link (n, n + 1)) @
           [mk_comb (``chain_p``, num 0), mk_comb (``chain_q``, num length)]
         val (two, three) = (chain 2, chain 3)
         val goal = ``?x y. chain_r x y /\ chain_p x /\ chain_q y``
         val open_goal = ``?x y. chain_r x y /\ chain_p x /\ chain_s y``
         val (other, another) = (link (10, 11), link (12, 13))
         fun insert n =
           List.take (two, n) @ [other] @ List.drop (two, n)
         fun proves_with theorems goal =
           autoTestTimeout.apply
             (Time.fromSeconds
                (if Systeml.ML_SYSNAME = "mosml" then 300 else 30))
             (valid_closes (clasimpLib.AUTO_TAC theorems)) goal
         fun proves rule = proves_with [rule]
         fun closes rule assumptions = proves rule (assumptions, goal)
         (* The goal with [assumptions], on variables of its own. *)
         fun numbered assumptions n =
           let
             val statement =
               boolSyntax.mk_imp (boolSyntax.list_mk_conj assumptions, goal)
             fun rename v =
               v |-> mk_var (#1 (dest_var v) ^ "_" ^ Int.toString n,
                             numSyntax.num)
           in
             Term.subst (map rename (Term.free_vars statement)) statement
           end
         fun leaves_one_with theorems goal =
           case clasimpLib.AUTO_TAC theorems goal (Context.snapshot ()) of
               ([_], _) => true
             | _ => false
         (* What the search for the one goal spends is not missed by the
            other, whichever comes first. *)
         fun leaves_one rule conclusion =
           leaves_one_with [rule] (three, conclusion)
         fun works rule =
           List.all (closes rule)
             (List.tabulate (length two + 1, insert) @
              [other :: another :: two, two @ [other, another], three,
               three @ [other, another]]) andalso
           leaves_one rule (boolSyntax.mk_conj (goal, open_goal)) andalso
           leaves_one rule (boolSyntax.mk_conj (open_goal, goal))
       in
         List.all works [transitive, clasetLib.Dest transitive] andalso
         (* The search stops at its limit in the first view, and goes on
            in the second. *)
         closes transitive (other :: another :: chain 4) andalso
         (* The searches that prove their goals use up nothing: together
            these need more than one call may spend on goals it leaves,
            where each needs half of what a search is given. *)
         proves transitive ([], numbered (other :: another :: three) 1) andalso
         proves transitive
           ([], boolSyntax.list_mk_conj
                  (List.tabulate
                     (40, numbered (other :: another :: three)))) andalso
         (* The simplifier rewrites the rule's relation, so the rule in the
            form that is of use comes to a goal already searched.  The goal
            then has a search as if it were new, whatever a goal without a
            proof has used up in between. *)
         let
           val stated = Term.subst [``chain_r`` |-> ``chain_t``]
           val restated =
             Rewrite.PURE_REWRITE_RULE
               [Conv.GSYM chain_t_def] transitive
           val theorems =
             [clasetLib.Simp chain_t_def, clasetLib.Dest restated]
           val (first, second) = (link (0, 1), link (1, 2))
           val (start, finish) =
             (mk_comb (``chain_p``, num 0), mk_comb (``chain_q``, num 2))
         in
           proves_with theorems (map stated (two @ [other]), stated goal)
           andalso
           leaves_one_with theorems
             ([], stated (boolSyntax.mk_conj
                    (numbered [second, start, finish, other, first] 1,
                     numbered [other, first, second, start] 2)))
         end
       end)

fun scripted_force_engine name calls outcomes =
  let
    val pending = ref outcomes
  in
    fn () =>
      (calls := !calls @ [name];
       case !pending of
           [] => forceScheduler.Exhausted
         | outcome :: rest =>
             (pending := rest; outcome))
  end

val _ =
  check
    ("FORCE scheduler gives yielding engines one turn per round",
     fn () =>
       let
         val calls = ref []
         val best =
           scripted_force_engine "best" calls
             [forceScheduler.Yielded, forceScheduler.Yielded]
         val tableau =
           scripted_force_engine "tableau" calls
             [forceScheduler.Yielded, forceScheduler.Proved 7]
         val depth =
           scripted_force_engine "depth" calls
             [forceScheduler.Yielded]
       in
         forceScheduler.run [best, tableau, depth] = SOME 7 andalso
         !calls = ["best", "tableau", "depth", "best", "tableau"]
       end)

val _ =
  check
    ("each FORCE engine can be the sole scripted finisher",
     fn () =>
       let
         val names = ["best", "tableau", "depth"]
         fun winner name =
           let
             val calls = ref []
             fun engine candidate =
               scripted_force_engine candidate calls
                 [forceScheduler.Yielded,
                  if candidate = name then forceScheduler.Proved candidate
                  else forceScheduler.Exhausted]
           in
             forceScheduler.run (map engine names) = SOME name andalso
             List.take (!calls, 3) = names
           end
       in
         List.all winner names
       end)

val _ =
  check
    ("FORCE scheduler observes exhaustion of every engine",
     fn () =>
       let
         val calls = ref []
         fun exhausted name =
           scripted_force_engine name calls [forceScheduler.Exhausted]
       in
         forceScheduler.run
           [exhausted "best", exhausted "tableau", exhausted "depth"] =
           NONE andalso
         !calls = ["best", "tableau", "depth"]
       end)

val _ =
  check
    ("FORCE scheduler propagates a shared limit after fair turns",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = NONE, applications = SOME 3,
              normalization = NONE}
         val calls = ref []
         fun yielding name () =
           (calls := !calls @ [name];
            searchBudget.charge budget searchBudget.Application;
            forceScheduler.Yielded)
         val limited =
           ((ignore (forceScheduler.run
              [yielding "best", yielding "tableau", yielding "depth"]);
             false)
            handle searchBudget.LimitReached
                     (searchBudget.Application, usage) =>
                     #applications usage = 3
                 | _ => false)
       in
         limited andalso
         !calls = ["best", "tableau", "depth", "best"]
       end)

val _ =
  check
    ("FORCE reports a shared candidate limit before search",
     fn () =>
       let
         val budget =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
       in
         ((ignore
             (test_valid
                (clasimpLib.FORCE_TAC_BUDGETED budget [])
                force_partial_map_goal);
           false)
          handle searchBudget.LimitReached
                   (searchBudget.Candidate, used) =>
                   #candidates used = 0
               | _ => false)
       end)

val _ =
  check
    ("FORCE rejects an invalid schedule before simplification",
     fn () =>
       let
         val saved = !clasimpLib.force_schedule
         val invalid =
           {best =
              {candidates = 0, applications = 1,
               normalization = 1},
            tableau = #tableau saved, depth = #depth saved,
            blast_depth = #blast_depth saved,
            classical_depth = #classical_depth saved}
         fun rejects args t =
           (ignore (test_valid (clasimpLib.FORCE_TAC args) ([], t)); false)
           handle HOL_ERR e => Feedback.message_of e = "invalid FORCE schedule"
         fun run () =
           (clasimpLib.force_schedule := invalid;
            rejects [] ``T`` andalso
            rejects [listTheory.MEM_APPEND_lemma] ``P y ==> P y``)
         val rejected =
           run ()
           handle exn =>
             (clasimpLib.force_schedule := saved; raise exn)
         val _ = clasimpLib.force_schedule := saved
       in
         rejected
       end)

val staged_branch_goal : Abbrev.goal =
  ([``branch_a1 \/ branch_b1``,
    ``branch_a2 \/ branch_b2``,
    ``branch_a3 \/ branch_b3``,
    ``branch_a4 \/ branch_b4``,
    ``decision ==> result``, ``~decision ==> result``],
   ``result:bool``)

val _ =
  check
    ("staged AUTO and FORCE bypass irrelevant satisfiable branches",
     fn () =>
       valid_closes (clasimpLib.AUTO_TAC []) staged_branch_goal andalso
       valid_closes (clasimpLib.FORCE_TAC []) staged_branch_goal)

val _ =
  check
    ("AUTO_TAC arguments are temporary and leave no state behind",
     fn () =>
       let
         val lhs = ``clasimp_temporary_lhs:'a``
         val goal =
           ([], ``clasimp_temporary_goal:bool``)
         val rules_before =
           length (clasetLib.rules_of (clasetLib.the_claset ()))
         val before_conv =
           Conv.QCONV
             (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [])
             lhs
         val failed =
           tactic_fails
             (clasimpLib.AUTO_TAC
               [clasetLib.Simp boolTheory.IMP_CLAUSES])
             goal
         val after_conv =
           Conv.QCONV
             (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [])
             lhs
         val rules_after =
           length (clasetLib.rules_of (clasetLib.the_claset ()))
       in
         failed andalso rules_before = rules_after andalso
         aconv (concl before_conv) (concl after_conv)
       end)

(* An assumption the safe cascade has just stripped must not be rebuilt
   into the conclusion.  The cascade's negation introduction turns a
   goal [~p] into [p |- F], and a simplification that re-forms [p ==> F]
   as [~p] hands the two steps a cycle; safe saturation repeats while
   any step applies, so it never leaves that cycle.  The goal below is
   unprovable -- what is asserted is that the tactic returns at all. *)
val cascade_cycle_goal : goal =
  ([] : term list, ``!x. cycle_q (x:'a) ==> ~cycle_p x``)

val _ =
  check
    ("safe simplification does not undo the cascade's negation step",
     fn () =>
       let
         fun run () =
           (ignore (clasimpLib.AUTO_TAC [] cascade_cycle_goal); true)
           handle HOL_ERR _ => true
       in
         autoTestTimeout.apply (Time.fromSeconds 30) run ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* The order procedure is in the stack.  This goal is closed by
   chaining two steps the assumptions state through an order the goal
   itself supplies, and nothing else in the stack chains: HOL4 carries
   no order reasoning ambiently, and the premise gives the axioms
   rather than the step.  It is not a benchmark entry. *)
val order_chaining_goal : goal =
  ([] : term list,
   ``!le a b c.
       relation$WeakLinearOrder le ==> le a b ==> le b c ==> le a c``)

val _ =
  check
    ("AUTO_TAC chains a step in an order the goal supplies",
     fn () => valid_closes (clasimpLib.AUTO_TAC []) order_chaining_goal)

val _ =
  check
    ("CLARSIMP charges nested order to its invocation",
     fn () =>
       let
         val funded = searchBudget.unbounded ()
         val closed =
           valid_closes
             (clasimpLib.CLARSIMP_TAC_BUDGETED funded [])
             order_chaining_goal
         val used = searchBudget.usage funded
         val zero =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         val cutoff =
           ((ignore
               (test_valid
                 (clasimpLib.CLARSIMP_TAC_BUDGETED zero [])
                 order_chaining_goal);
             false)
            handle searchBudget.LimitReached
                     (searchBudget.Candidate, usage) =>
                     #candidates usage = 0
                 | _ => false)
       in
         closed andalso #candidates used > 0 andalso cutoff
       end)

(* The second position the same procedure is asked about: the rewrite
   in the assumptions fires on the conclusion only once its order
   premise is discharged, and the chain that discharges it is the one
   above.  A side condition is simplified with this simpset, so the
   decision procedure reaches it and no separate solver is wired. *)
val order_condition_goal : goal =
  ([] : term list,
   ``!le a b c.
       relation$WeakLinearOrder le ==>
       (!x y. le x y ==> (clasimp_order_f x y <=> T)) ==>
       le a b ==> le b c ==> clasimp_order_f a c``)

val _ =
  check
    ("a conditional rewrite's order premise is discharged",
     fn () => valid_closes (clasimpLib.AUTO_TAC []) order_condition_goal)

(* What the exclusion drops is a cancellation step the source's simpset
   also takes, so the layer runs HOL4's procedure and respells what it
   returns.  None of the terms below is a benchmark entry. *)
fun simplifies term =
  SOME (boolSyntax.rhs
          (Thm.concl (simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()) [] term)))
  handle Conv.UNCHANGED => NONE

val _ =
  check
    ("the layer does not renest an append the way HOL4 does",
     fn () =>
       let
         val term = ``(as:'a list) ++ (bs ++ cs)``
         fun renests simp_conv ss =
           (ignore (simp_conv ss [] term); true)
           handle Conv.UNCHANGED => false
       in
         renests simpLib.SIMP_CONV (BasicProvers.srw_ss ()) andalso
         not (renests simpLib.SIMP_CONV (clasimpLib.clasimp_ss ()))
       end)

val _ =
  check
    ("an equation with nothing to cancel is left as it stands",
     fn () =>
       not (isSome (simplifies ``(as:'a list) ++ (bs ++ cs) = ds``)))

(* A common prefix cancels by APPEND_11, which is ambient; matching two
   equations up by their last element is the procedure's own step and
   no rewrite reaches it. *)
val _ =
  check
    ("two equations are still matched up by their last element",
     fn () =>
       case simplifies ``(xs:'a list) ++ [x] = ys ++ [y]`` of
           SOME result =>
             aconv result ``(xs:'a list) = ys /\ (x:'a) = y``
         | NONE => false)

(* The cancellation is HOL4's and leaves what it returns left-nested;
   what this asserts is the respelling that follows it. *)
val _ =
  check
    ("what cancelling leaves is spelled the way the source states it",
     fn () =>
       case simplifies
              ``((as:'a list) ++ (bs ++ cs)) ++ [x] = ds ++ [y]`` of
           SOME result =>
             aconv result
               ``((as:'a list) ++ (bs ++ cs) = ds) /\ (x:'a) = y``
         | NONE => false)

(* One statement written twice.  The HOL4 result answering an Isabelle
   one states the same fact in its own conjunct order and on its own
   side of an equation, and the residual is then an equivalence between
   a term and a permutation of itself.  The decision closes it; it does
   not reorder anything, which is what the two assertions above depend
   on.  None of the terms below is a benchmark entry. *)
val _ =
  check
    ("an equivalence between two permutations of one statement closes",
     fn () =>
       List.all
         (fn term =>
           case simplifies term of
               SOME result => aconv result boolSyntax.T
             | NONE => false)
         [``(clasimp_perm_y = clasimp_perm_x) /\ 0 < clasimp_perm_n <=>
            (clasimp_perm_x = clasimp_perm_y) /\ 0 < clasimp_perm_n``,
          ``0 < clasimp_perm_n /\ clasimp_perm_p clasimp_perm_a <=>
            clasimp_perm_p clasimp_perm_a /\ 0 < clasimp_perm_n``,
          ``(?value.
               clasimp_perm_opt = SOME value /\
               clasimp_perm_y = clasimp_perm_f value) <=>
            ?value.
              clasimp_perm_opt = SOME value /\
              clasimp_perm_f value = clasimp_perm_y``])

val _ =
  check
    ("an equivalence that is not a permutation is left alone",
     fn () =>
       not (isSome (simplifies
         ``(clasimp_perm_p /\ clasimp_perm_q) <=>
           (clasimp_perm_p \/ clasimp_perm_q)``)))

(* src/HOL/HOL.thy declares [disj_not1] simp and HOL4 declares nothing
   in either direction, so a negated existential arrives at a source
   rule as a disjunction where the source states it as an implication.
   The rule below is hypothetical rather than proved: what is under
   test is the shape the simplifier hands its condition solver, and the
   goal is not a benchmark entry. *)
val membership_condition_rule =
  Thm.ASSUME
    ``!xs. (!i. MEM i xs ==> q i) ==> walk (xs:'a list) = xs``

val _ =
  check
    ("a negated existential premise reads as an implication",
     fn () =>
       case simplifies ``~(?i. MEM i (xs:'a list) /\ P i)`` of
           SOME result =>
             aconv result ``!i. MEM i (xs:'a list) ==> ~P i``
         | NONE => false)

val _ =
  check
    ("a side condition is discharged from a negated existential",
     fn () =>
       let
         val (subgoals, _) =
           clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
             [membership_condition_rule]
             ([``~(?i. MEM i (as:'a list) /\ ~q i)``],
              ``walk (as:'a list) = as``)
             (Context.snapshot())
       in
         null subgoals
       end)

(* HOL4's simplifier rewrites outermost-first and Isabelle's the other way
   round, and the two differ wherever an ambient rule matches a whole term
   whose subterm the context has already settled.  Below the context
   settles [TAKE n l] to the empty list while the ambient identity matches
   the whole [TAKE n l ++ DROP n l]: taken outermost-first the inserted
   instance collapses to T and the goal loses the equation that would
   close it.  The simpset carries the identity and the empty append and
   nothing else, so no case analysis on the assumption stands in for the
   equation, and the goal is not a benchmark entry. *)
val traversal_ss =
  simpLib.++
    (simpLib.empty_ss,
     simpLib.rewrites [listTheory.TAKE_DROP, CONJUNCT1 listTheory.APPEND])

val traversal_goal : Abbrev.goal =
  ([``TAKE n (l:'a list) ++ DROP n l = l``, ``TAKE n (l:'a list) = []``],
   ``DROP n (l:'a list) = l``)

val _ =
  check
    ("a context equation refines a term the ambient rule would collapse",
     fn () =>
       valid_closes
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            clasetLib.empty_cs traversal_ss)
         traversal_goal)

(* The same divergence the other way round: here the redex the ambient
   rule swallows is one a rule the invocation named would have refined.
   [MEM x (REPLICATE n a)] is a membership the ambient decomposition
   matches whole, and [set (REPLICATE n a)] -- what the rule below is
   stated on -- is a subterm of it, so outermost-first the rule never
   fires and the [if] it would have built is never there to split.  With
   it built the case split carries [n = 0] across the whole goal, which
   is what settles the disjunct on the other side of it.  The goal is
   not a benchmark entry. *)
val replicate_set_rule =
  Tactical.prove
    (``!n (value : 'a).
         LIST_TO_SET (REPLICATE n value) =
         if n = 0 then {} else {value}``,
     Tactical.THEN
       (bossLib.Induct,
        Tactical.THEN
          (BasicProvers.SRW_TAC []
             [rich_listTheory.REPLICATE, pred_setTheory.EXTENSION],
           bossLib.metis_tac [])))

val supplied_subterm_goal : Abbrev.goal =
  ([], ``(!clasimp_replicate_x.
            MEM clasimp_replicate_x
                (REPLICATE clasimp_replicate_n (clasimp_replicate_a : 'a)) ==>
            clasimp_replicate_P clasimp_replicate_x) ==>
         clasimp_replicate_n = 0 \/
         clasimp_replicate_P clasimp_replicate_a``)

val _ =
  check
    ("a supplied rewrite refines a subterm the ambient rule would swallow",
     fn () =>
       let
         val (subgoals, _) =
           clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
             [replicate_set_rule] supplied_subterm_goal
             (Context.snapshot())
       in
         null subgoals
       end)

(* A tactic that reports no proof has come back, which is what the bound
   below is about; only the timeout distinguishes the two outcomes. *)
fun terminates_within seconds tactic goal =
  (autoTestTimeout.apply (Time.fromSeconds seconds)
     (fn () => (ignore (test_valid tactic goal) handle HOL_ERR _ => ()))
     ();
   true)
  handle autoTestTimeout.TIMEOUT _ => false

fun closes_within seconds tactic goal =
  autoTestTimeout.apply (Time.fromSeconds seconds)
    (fn () => null (#1 (test_valid tactic goal)) handle HOL_ERR _ => false) ()
  handle autoTestTimeout.TIMEOUT _ => false

fun in_new_theory name run () =
  let val saved = Context.snapshot ()
  in
    Portable.finally (fn () => Context.restore saved)
      (fn () => (Theory.new_theory name; run ())) ()
  end

(* A yielded first-best session has no result this turn, not a proof
   that the next reading will fail. Both turns share one budget. *)
val _ =
  check
    ("AUTO lets a wrapper resume on the same goal in the next reading",
     in_new_theory "wrapperTurnFixture" (fn () =>
       let
         val def = new_definition ("turn_u_def", ``turn_u (x:bool) = T``)
         val th = Tactical.prove (``!x. turn_u x``, Rewrite.REWRITE_TAC [def])
         val goal : Abbrev.goal = ([], ``turn_u a``)
         val budget = searchBudget.create
           {candidates = SOME 64, applications = SOME 32,
            normalization = SOME 32}
         val inner = add_intros [("u", th)] clasetLib.empty_cs
         val session = classicalLib.CS_FIRST_BEST_SESSION budget inner goal
                         (Context.snapshot ())
         fun turn g ctxt =
           if not (boolSyntax.goal_eq g goal) then Tactical.NO_TAC g ctxt
           else
             case searchBudget.with_at_most budget searchBudget.Candidate 2
                    classicalLib.RESUME_FIRST_BEST_SESSION session of
                 classicalLib.BudgetYielded
                   {kind=searchBudget.Candidate,...} => Tactical.NO_TAC g ctxt
               | classicalLib.BudgetProved {result,...} => result
               | _ => raise Fail "unexpected first-best outcome"
         fun wrapper step = NTactical.NORELSE (NTactical.LIFT turn, step)
         val cs = clasetLib.add_unsafe_wrapper ("turn", wrapper)
                    clasetLib.empty_cs
         val auto = clasimpLib.CS_AUTO_TAC {blast=0,depth=1}
                      cs boolSimps.bool_ss
       in
         case test_valid auto goal of
             ([], validate) =>
               let val proof = validate []
               in null (hyp proof) andalso aconv (concl proof) (#2 goal) end
           | _ => false
       end))

val _ =
  check
    ("a transported direction ignores binder names but respects deletion",
     in_new_theory "directionNamesFixture" (fn () =>
       let
         val defs = map new_definition
           [("via_d_def", ``via_d (x:num) <=> x = 0``),
            ("via_p_def", ``via_p (x:num) <=> x = 0``),
            ("via_k_def", ``via_k (x:num) <=> x = 0``)]
         fun law tm = Tactical.prove (tm, Rewrite.REWRITE_TAC defs)
         val dp = law ``!x. via_d x <=> via_p x``
         val dk = law ``!x. via_d x <=> via_k x``
         val renamed = law ``!y. via_d y ==> via_k y``
         val (forward,back) = directions dk
         val given = ``H (x:num) : bool``
         val fixed = Drule.ADD_ASSUM given (Thm.SPEC ``x:num`` forward)
         val goal = ([``via_p a``], ``via_k a``)
         val base = clasimpLib.clasimp_ss ()
         val ss = simpLib.++ (base,simpLib.rewrites [dk,dp])
         fun uses rule = valid_closes (clasimpLib.CS_FORCE_TAC
           (add_dests [("forward",rule)] clasetLib.empty_cs) ss) goal
         val (cs,_) = clasetLib.process_claset_tags
           [clasetLib.Dest forward] clasetLib.empty_cs
         val (_, (name,_)) = hd (clasetLib.rules_of cs)
         val without = clasimpLib.CS_FORCE_USING_TAC cs base
           [clasetLib.Del name,clasetLib.Dest back,clasetLib.Simp dp]
       in
         uses renamed andalso uses forward andalso tactic_fails without goal
         andalso valid_closes (clasimpLib.CS_FORCE_TAC
           (add_dests [("fixed",fixed)] clasetLib.empty_cs) ss)
           ([given,``via_p x``], ``via_k x``)
       end))

(* A destruction rule uses a permission which the surrounding
   conjunction supplies. The search can reach the result before
   deriving the permission, or meet it at a different spelling. *)
val _ =
  check
    ("AUTO discharges a rule's hypothesis inside its own branch",
     in_new_theory "branchPermission" (fn () =>
       let
         val _ = new_constant ("owner", ``:num``)
         val _ = new_constant ("observed", ``:num -> bool``)
         val _ = new_constant ("granted", ``:num -> bool``)
         val auth = new_definition ("authorized_def",
           ``authorized n <=> granted n``)
         val stored = new_definition ("stored_def",
           ``stored n <=> (granted owner ==> observed n)``)
         val grant = Tactical.prove (``!x. granted x ==> authorized x``,
           Rewrite.REWRITE_TAC [auth])
         fun read h =
           let val rule = Tactical.prove
                 (``^h ==> !x. stored x ==> observed x``,
                  Tactical.EVERY
                    [Rewrite.REWRITE_TAC [auth,stored,arithmeticTheory.ADD_0],
                     Tactic.DISCH_TAC, Rewrite.ASM_REWRITE_TAC []])
           in clasetLib.Dest (Thm.MP rule (Thm.ASSUME h)) end
         val shifted = ``authorized (owner + 0)``
         fun follows marker = valid_closes
           (clasimpLib.AUTO_TAC [read ``authorized owner``, marker grant])
           ([], ``stored a /\ granted owner ==> observed a``)
       in
         valid_closes (clasimpLib.AUTO_TAC [read shifted])
           ([], ``stored a /\ ^shifted ==> observed a``) andalso
         List.all follows [clasetLib.Intro,clasetLib.Dest,clasetLib.Simp]
       end))

(* A case analysis on a walk leaves an equation that reproduces its own
   left-hand side among the assumptions.  Read as the invocation's own
   simpset reads it the pass stands it down, the canonicalisation
   recognising a rewrite that would loop; read raw -- an empty simpset
   keeps an assumption as it finds it -- the same equation rewrites
   forever.  The goal is not a benchmark entry and what is asserted is
   that the tactic comes back at all. *)
val self_referential_goal : Abbrev.goal =
  ([``(clasimp_walk_P : 'a -> bool) clasimp_walk_x``,
    ``(clasimp_walk_xs : 'a list) =
        takeWhile ($~ o clasimp_walk_P) clasimp_walk_xs ++
        clasimp_walk_x::clasimp_walk_rest``],
   ``?clasimp_walk_value.
       MEM clasimp_walk_value (clasimp_walk_xs : 'a list) /\
       clasimp_walk_P clasimp_walk_value``)

val _ =
  check
    ("a context equation that reproduces itself does not rewrite forever",
     fn () =>
       terminates_within 30
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            clasetLib.empty_cs (clasimpLib.clasimp_ss ()))
         self_referential_goal)

(* The library states [FUNPOW f 0 x = x] where the source states
   [f ^^ 0 = id], so the goal below and the rule that settles it are the
   same fact at different arities and no rewrite brings them together.
   Neither goal is a benchmark entry.  The first is put to simplification
   alone, which is the method the source's own [simp] names; the search
   tactics reach the same goal through their own root-only
   normalisation, so it says nothing about them. *)
val extensional_goal : Abbrev.goal =
  ([], ``FUNPOW SUC 0 = (I : num -> num)``)

val _ =
  check
    ("an equation between functions meets the applied law that settles it",
     fn () =>
       valid_closes
         (clasimpLib.with_extensionality (clasimpLib.clasimp_ss ())
            (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ()) []))
         extensional_goal)

(* Simplification leaves the equation under whatever quantifiers and
   implications the goal carried, so the step is looked for there and
   not only at the conclusion's root.  The goal below arrives as neither
   -- it is a quantified implication, which the root-only normalisation
   the search tactics run first declines -- and the equation appears
   only once simplification has stripped it. *)
val nested_extensional_goal : Abbrev.goal =
  ([], ``!clasimp_ext_k.
           (!n. (clasimp_ext_f : num -> num -> num) clasimp_ext_k n =
                clasimp_ext_g clasimp_ext_k n) ==>
           clasimp_ext_f clasimp_ext_k = clasimp_ext_g clasimp_ext_k``)

val _ =
  check
    ("the equation is found under the quantifiers the goal carries",
     fn () =>
       valid_closes
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            clasetLib.empty_cs (clasimpLib.clasimp_ss ()))
         nested_extensional_goal)

(* HOL4 states its set and list facts on [x IN s] -- [x IN set l] is
   [MEM x l] itself -- while an equation taken pointwise as an application
   produces [set (FILTER P xs) x], which none of those facts meet.  Neither
   reading below is a benchmark entry.  The first is put to simplification
   alone, which is the method the source's own [simp] names; the second
   reaches the same reading through the root-only normalisation the search
   tactics run first.  MEM_FILTER is named because it is not ambient in the
   bare simpset the layer's own tests run against; what is under test is
   the reading the equation is given, not which membership facts are
   declared. *)
val membership_goal : Abbrev.goal =
  ([], ``(\clasimp_member. clasimp_ext_p clasimp_member /\
                           MEM clasimp_member clasimp_ext_xs) =
         set (FILTER clasimp_ext_p clasimp_ext_xs)``)

val membership_ss =
  simpLib.++ (BasicProvers.srw_ss (),
              simpLib.rewrites [listTheory.MEM_FILTER])

val _ =
  check
    ("membership inventory reads quantified conjunctive rewrites",
     fn () =>
       let
         val guard = Term.mk_var ("membership_guard", Type.bool)
         val source = Thm.GEN guard
           (Thm.CONJ (Thm.DISCH guard IN_UNION)
              (Thm.CONJ NOT_IN_EMPTY IN_INTER))
         val ss = simpLib.++
           (pureSimps.pure_ss, simpLib.rewrites [source])
         val reads = clasimpLib.reads_as_membership ss
       in
         reads ``(s UNION t : num -> bool) = u`` andalso
         reads ``(EMPTY : num -> bool) = u`` andalso
         reads ``(s INTER t : num -> bool) = u`` andalso
         not (reads ``(s DIFF t : num -> bool) = u``) andalso
         not (reads ``(s : num -> bool) = u``)
       end)

val _ =
  check
    ("conclusion_conv reaches the conclusion and no antecedent",
     fn () =>
       let
         val goal = ``!x : num. x = 1 /\ T ==> x = 1 /\ T``
         val result =
           clasimpLib.conclusion_conv (Rewrite.REWRITE_CONV []) goal
       in
         aconv (boolSyntax.rhs (Thm.concl result))
           ``!x : num. x = 1 /\ T ==> x = 1``
       end)

val _ =
  check
    ("an equation between sets meets the rules stated on membership",
     fn () =>
       valid_closes
         (clasimpLib.with_extensionality membership_ss
            (clasimpLib.asm_full_simp membership_ss []))
         membership_goal)

val _ =
  check
    ("the search tactics reach the membership reading as well",
     fn () =>
       valid_closes
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            clasetLib.empty_cs membership_ss)
         membership_goal)

(* The other side of the same choice: where neither side of the equation
   is a set HOL4 states facts about, the applied reading is the one the
   goal's own context is in.  The goal is not a benchmark entry; the
   source's [Collect_cong] is the shape it stands for. *)
val applied_goal : Abbrev.goal =
  ([``!clasimp_ext_element.
        clasimp_ext_p clasimp_ext_element <=>
        clasimp_ext_q clasimp_ext_element /\
        clasimp_ext_r clasimp_ext_element``],
   ``(clasimp_ext_p : 'a -> bool) =
     \clasimp_member.
       clasimp_ext_q clasimp_member /\ clasimp_ext_r clasimp_member``)

val _ =
  check
    ("an equation between predicates keeps the reading its context has",
     fn () =>
       valid_closes
         (clasimpLib.with_extensionality (BasicProvers.srw_ss ())
            (clasimpLib.asm_full_simp (BasicProvers.srw_ss ()) []))
         applied_goal)

(* The reading is this layer's default and not the invocation's.
   [EVERY clasimp_ext_p] is constant-headed at [-> bool] and is no set:
   it is a predicate short of an argument, and every fact about it is
   stated applied, so the default membership reading leaves
   [clasimp_member IN EVERY clasimp_ext_p], which nothing meets.  The
   rewrites below are what a method naming [fun_eq_iff] and
   [list_all_iff] supplies, and they say which reading the equation is
   to be taken in; taken first, the default would put the equation out
   of their reach for good.  Neither the goal nor the rewrites are a
   benchmark entry. *)
val supplied_reading_goal : Abbrev.goal =
  ([], ``EVERY (clasimp_ext_p : 'a -> bool) =
         \clasimp_member.
           !clasimp_element.
             MEM clasimp_element clasimp_member ==>
             clasimp_ext_p clasimp_element``)

val supplied_reading_ss =
  simpLib.++ (BasicProvers.srw_ss (),
              simpLib.rewrites
                [boolTheory.FUN_EQ_THM, listTheory.EVERY_MEM])

val _ =
  check
    ("a supplied rewrite decides the reading of an equation",
     fn () =>
       let
         val target = snd supplied_reading_goal
         val rewrites = [Thm.CONJ listTheory.EVERY_MEM boolTheory.FUN_EQ_THM]
       in
         clasimpLib.reads_as_supplied rewrites target andalso
         not (clasimpLib.reads_as_supplied rewrites (boolSyntax.mk_eq
           (boolSyntax.T, boolSyntax.F))) andalso
         valid_closes
           (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
              clasetLib.empty_cs supplied_reading_ss)
           supplied_reading_goal
       end)

(* Which reading the default takes is decided by the head, not by the
   head being a constant.  [EVERY clasimp_ext_q] is constant-headed at
   [-> bool] and is no set: the simpset states no membership fact about
   it -- no rewrite of its own has [_ IN EVERY ...] for a left-hand side
   -- and every fact it does state is applied, so read as a membership
   the equation meets none of them.  The rewrite below is what a method
   naming [list_all_iff] supplies, and it says nothing about the
   reading; the applied one has to be the default's own choice.  Neither
   the goal nor the rewrite is a benchmark entry. *)
val predicate_reading_goal : Abbrev.goal =
  ([], ``EVERY (clasimp_ext_q : 'a -> bool) =
         \clasimp_subject.
           !clasimp_item.
             MEM clasimp_item clasimp_subject ==>
             clasimp_ext_q clasimp_item``)

val predicate_reading_ss =
  simpLib.++ (BasicProvers.srw_ss (),
              simpLib.rewrites [listTheory.EVERY_MEM])

val _ =
  check
    ("a predicate short of an argument is read applied, not as a set",
     fn () =>
       valid_closes
         (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
            clasetLib.empty_cs predicate_reading_ss)
         predicate_reading_goal)

(* Private opaque rules isolate the atomic wrapper from other engines. *)
fun force_atomic_fixture body =
  let
    val saved_context = Context.snapshot ()
    val saved_schedule = !clasimpLib.force_schedule
    fun restore () =
      (clasimpLib.force_schedule := saved_schedule;
       Context.restore saved_context)
    fun run () =
      let
        val _ = Theory.new_theory "forceAtomicFixture"
        val q_def =
          new_definition
            ("fixture_q_def", ``fixture_q (xs:num list) = T``)
        val r_def =
          new_definition ("fixture_r_def", ``fixture_r = T``)
        val c_def =
          new_definition ("fixture_c_def", ``fixture_c = (0:num)``)
        val q =
          fst (strip_comb (boolSyntax.lhs (concl (Drule.SPEC_ALL q_def))))
        val r = boolSyntax.lhs (concl r_def)
        val c = boolSyntax.lhs (concl c_def)
        val values =
          listSyntax.mk_list
            (c :: List.tabulate (399, fn _ => ``0:num``), numSyntax.num)
        val premise = mk_comb (q, values)
        val intro =
          Tactical.prove
            (boolSyntax.mk_imp (premise, r),
             Rewrite.REWRITE_TAC [q_def, r_def])
        val calls = ref 0
        val counting =
          simpLib.name_ss "FORCE_ATOMIC_FIXTURE"
          (simpLib.std_conv_ss
            {name = "FORCE_ATOMIC_FIXTURE", pats = [c],
             conv = fn tm =>
               (calls := !calls + 1; Conv.REWR_CONV c_def tm)})
        val small =
          {candidates = 5000, applications = 500, normalization = 200}
        val _ =
          clasimpLib.force_schedule :=
            {best = small, tableau = small, depth = small,
             blast_depth = 0, classical_depth = 0}
        fun apply budget =
          test_valid
            (clasimpLib.FORCE_TAC_BUDGETED budget
               [clasetLib.Intro intro, q_def, simpLib.SF counting])
            ([], r)
      in
        body (calls, apply, r)
      end
  in
    Portable.finally restore run ()
  end;

val _ =
  check
    ("an atomic FORCE wrapper respects the invocation limit",
     fn () =>
       force_atomic_fixture
         (fn (calls, apply, _) =>
           let
             val budget =
               searchBudget.create
                 {candidates = NONE, applications = NONE,
                  normalization = SOME 2000}
             val stopped =
               ((apply budget; false)
                handle searchBudget.LimitReached
                         (searchBudget.Normalization, used) =>
                  #normalization used = 2000)
           in
             stopped andalso !calls > 0 andalso
             #normalization (searchBudget.usage budget) = 2000
           end))

val _ =
  check
    ("an atomic FORCE wrapper runs once across a slice",
     fn () =>
       force_atomic_fixture
         (fn (calls, apply, target) =>
           let
             val budget = searchBudget.unbounded ()
             val (remaining, validate) = apply budget
             val theorem = validate []
           in
             null remaining andalso aconv (concl theorem) target andalso
             null (hyp theorem) andalso !calls = 1 andalso
             #normalization (searchBudget.usage budget) > 200
           end))

(* Generic abstraction rules consume arguments at distinct positions. *)
fun eta_rule_fixture body =
  let
    open boolLib
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "etaRuleFixture"
        val c_def =
          new_definition
            ("eta_c_def", ``eta_c (f:'a -> 'b) (x:'a) = f x``)
        val d_def =
          new_definition
            ("eta_d_def",
             ``eta_d (f:'a -> 'b) (g:'b -> 'c) (x:'a) = g (f x)``)
        val _ = new_constant ("eta_p", Type.bool --> Type.bool)
        val _ = new_constant ("eta_q", Type.bool --> Type.bool)
        val _ = new_constant ("eta_x", Type.bool)
        fun prove_local target =
          Tactical.prove
            (target,
             Tactical.EVERY
               [Rewrite.REWRITE_TAC [c_def, d_def], Tactic.BETA_TAC,
                Rewrite.REWRITE_TAC []])
        val rule =
          prove_local ``!(P:'a -> 'b) x. eta_c (\v. P v) x = P x``
        val target = ``eta_c (\v. eta_p v) eta_x = eta_p eta_x``
        val double_rule =
          prove_local
            ``!(P:'a -> 'b) (Q:'b -> 'c) x.
                eta_d (\v. P v) (\v. Q v) x = Q (P x)``
        val double_target =
          ``eta_d (\v. eta_p v) (\v. eta_q v) eta_x =
            eta_q (eta_p eta_x)``
        fun checked tactic target =
          let
            val (remaining, validate) = test_valid tactic ([], target)
            val proofs =
              map
                (fn residual =>
                  Tactical.prove_goal
                    (residual,
                     Tactical.EVERY
                       [Tactic.RULE_ASSUM_TAC
                          (Rewrite.REWRITE_RULE [c_def, d_def]),
                        Rewrite.ASM_REWRITE_TAC [c_def, d_def],
                        Tactic.BETA_TAC, Rewrite.ASM_REWRITE_TAC []]))
                remaining
            val theorem = validate proofs
            val _ =
              if aconv (concl theorem) target andalso null (hyp theorem)
              then () else raise Fail "eta fixture validation"
          in remaining end
        val base = clasimpLib.clasimp_ss ()
        fun apply_at ss rules = checked (clasimpLib.asm_full_simp ss rules)
        val apply = apply_at base
        val named =
          simpLib.++
            (base, simpLib.named_rewrites "eta_fixture_fragment" [rule])
        val removed = simpLib.remove_ssfrags ["eta_fixture_fragment"] named
        val filtered = simpLib.filter_rewrites
          (fn (_, th) => not (aconv (concl th) (concl rule))) named
        val plain = ``eta_c eta_p eta_x = eta_p eta_x``
        fun contracted result =
          case result of [([], tm)] => aconv tm plain | _ => false
        val specific_rule = Drule.ISPEC ``eta_p`` rule
        val proper_rule = prove_local
          ``!P x. eta_c (\v:bool. P (~v)) x = P (~x)``
        fun controls () =
          let
            (* With [specific_rule] the raw pass only contracts the
               concrete lambda; the viewed retry matches the rule's
               certified reduced-LHS view and closes the goal. *)
            val scope_results =
              [null (apply_at named [] target),
               contracted (apply_at removed [] target),
               contracted (apply_at filtered [] target),
               contracted (apply_at named
                 [simpLib.ExclSF "eta_fixture_fragment"] target),
               contracted (apply [proper_rule] target),
               null (apply [specific_rule] target)]
            val scope_checks = List.all I scope_results
            val no_result : NTactical.ntactic = fn _ => fn _ => seq.empty
            val public_checks =
              List.all
                (fn tactic =>
                  null (checked (tactic [clasetLib.Simp rule]) target))
                [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC,
                 clasimpLib.CLARSIMP_TAC] andalso
              List.all
                (fn tactic => null (checked tactic target))
                [clasimpLib.CS_AUTO_TAC {blast=4, depth=2}
                   (clasetLib.the_claset ()) named,
                 clasimpLib.CS_FORCE_TAC (clasetLib.the_claset ()) named,
                 clasimpLib.CS_CLARSIMP_TAC (clasetLib.the_claset ()) named,
                 clasimpLib.safe_asm_full_simp named []] andalso
              List.all
                (fn tactic => null (checked tactic target))
                [NTactical.DETERM
                   (clasetLib.app_unsafe_wrappers
                      (clasimpLib.add_simp_wrapper base [rule]
                         clasetLib.empty_cs) no_result),
                 NTactical.DETERM
                   (clasetLib.app_safe_wrappers
                      (clasimpLib.add_safe_simp_wrapper base [rule]
                         clasetLib.empty_cs) no_result)]
            fun budget_run () =
              let
                val budget = searchBudget.unbounded ()
                val result = checked
                  (clasimpLib.CLARSIMP_TAC_BUDGETED budget
                     [clasetLib.Simp rule]) target
              in
                (null result, searchBudget.usage budget)
              end
            val (first_closed, first_work) = budget_run ()
            val (second_closed, second_work) = budget_run ()
            val zero = searchBudget.create
              {candidates=NONE, applications=NONE, normalization=SOME 0}
            val cutoff =
              ((ignore (checked
                  (clasimpLib.CLARSIMP_TAC_BUDGETED zero
                     [clasetLib.Simp rule]) target); false)
               handle searchBudget.LimitReached
                 (searchBudget.Normalization, _) => true)
            val budget_checks =
              first_closed andalso second_closed andalso
              first_work = second_work andalso #normalization first_work > 0
              andalso cutoff andalso
              #normalization (searchBudget.usage zero) = 0
          in scope_checks andalso public_checks andalso budget_checks end
      in
        body (apply, rule, target, double_rule, double_target,
              controls)
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end;

val eta_fixture_result =
  eta_rule_fixture
    (fn (apply, rule, target, double_rule, double_target, controls) =>
      let
        val absent = apply [] target
        val installed = apply [rule] target
        val double_absent = apply [] double_target
        val double_installed = apply [double_rule] double_target
      in
        not (null absent) andalso null installed andalso
        not (null double_absent) andalso null double_installed andalso
        controls ()
      end);

val _ =
  (tprint "an installed generic abstraction rule retains its argument";
   if eta_fixture_result then OK ()
   else die "generic abstraction rule lost to eta");

(* A restored context may reuse a name for a different constant identity. *)
fun eta_identity_fixture () =
  let
    open boolLib
    val saved = Context.snapshot ()
    fun declaration () =
      (Theory.new_theory "etaIdentityFixture";
       new_definition
         ("identity_c_def", ``identity_c (f:'a -> 'b) (x:'a) = f x``))
    fun head definition =
      fst (strip_comb (lhs (concl (Drule.SPEC_ALL definition))))
    val (old_head, old_ss) =
      Portable.finally (fn () => Context.restore saved)
        (fn () =>
          let
            val definition = declaration ()
            val rule = Tactical.prove
              (``!P x. identity_c (\v. P v) x = P x``,
               Rewrite.REWRITE_TAC [definition] THEN Tactic.BETA_TAC THEN
               Rewrite.REWRITE_TAC [])
            val ss = simpLib.++
              (simpLib.++ (boolSimps.bool_ss, boolSimps.ETA_ss),
               simpLib.rewrites [rule])
          in (head definition, ss) end) ()
    fun run () =
      let
        val definition = declaration ()
        val _ = new_constant ("identity_p", bool --> bool)
        val new_head = head definition
        val {Thy=old_thy, Name=old_name, ...} = dest_thy_const old_head
        val {Thy=new_thy, Name=new_name, ...} = dest_thy_const new_head
        val distinct = old_thy = new_thy andalso old_name = new_name
                       andalso not (same_const old_head new_head)
        val target =
          ``identity_c (\v. identity_p v) = identity_c identity_p``
        fun checked tactic =
          let
            val (remaining, validate) = test_valid tactic ([], target)
            val proofs = map
              (fn residual => Tactical.prove_goal
                (residual,
                 Tactic.CONV_TAC
                   (Conv.QCONV (Conv.REDEPTH_CONV Drule.ETA_CONV)) THEN
                 Tactic.REFL_TAC)) remaining
            val theorem = validate proofs
            val _ = if null (hyp theorem) andalso
                       aconv (concl theorem) target then ()
                    else raise Fail "identity fixture validation"
          in null remaining end
        val parent = checked (simpLib.SIMP_TAC old_ss [])
        val child = checked (clasimpLib.asm_full_simp old_ss [])
      in distinct andalso parent andalso child end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ =
  (tprint "abstraction positions distinguish reused constant names";
   if eta_identity_fixture () then OK ()
   else die "abstraction positions conflate retired constants");

(* LHS views through the public simplifier.  A rewrite [c (g x) = k x]
   whose argument the simpset reduces, [g x = h x], also rewrites
   [c (h a)]: its view [c (h x) = k x].  [p (c (h a))] shows whether the
   view exists: it becomes [p (k a)] through the view only.  Each
   fixture states, for a history of simpsets, which hold the view; each
   simpset gives what the same simpset built afresh gives, so what
   earlier invocations derived never decides it. *)
fun follows_views probe viewed history =
  List.all
    (fn (ss, fresh, holds) =>
       let
         val tactic = clasimpLib.asm_full_simp
         val result = outcome (tactic ss []) ([], probe)
       in
         same_outcome
           (result, Leaves [([], if holds then viewed else probe)]) andalso
         same_outcome (result, outcome (tactic (fresh ()) []) ([], probe))
       end)
    history

fun named_rewrite name theorem ss =
  simpLib.++ (ss, simpLib.name_ss name (simpLib.rewrites_with_names
    [({Thy = Theory.current_theory (), Name = name}, theorem)]))

(* The view depends on a failed condition's reducers: a rewrite blocks
   the reducer's condition, so the rule has no view, and once the block
   is removed it has one.  No view is made where a rewrite of the right
   side joins it back to its left side -- the view would loop -- or
   where nothing reduces the argument. *)
fun lhs_dependency_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "viewDependencyFixture"
        val g = new_definition ("dep_g_def", ``dep_g (x:bool) = T``)
        val h = new_definition ("dep_h_def", ``dep_h (x:bool) = T``)
        val c = new_definition ("dep_c_def", ``dep_c (x:bool) = T``)
        val k = new_definition ("dep_k_def", ``dep_k (x:bool) = T``)
        val q = new_definition ("dep_q_def", ``dep_q = T``)
        val opaque = new_definition ("dep_opaque_def", ``dep_opaque = T``)
        val _ = new_constant ("dep_p", bool --> bool)
        fun proof tm = Tactical.prove
          (tm, Rewrite.REWRITE_TAC [g,h,c,k,q,opaque])
        val source = proof ``!x. dep_c (dep_g x) = dep_k x``
        val reducer = proof ``!x. dep_q ==> (dep_g x = dep_h x)``
        val bridge = proof ``!x. dep_k x = dep_c (dep_h x)``
        val blocks = proof ``dep_q = dep_opaque``
        val permits = proof ``dep_q = T``
        val named = named_rewrite
        fun bare () = named "dep_source" source simpLib.empty_ss
        fun reducing () =
          named "dep_reduce" reducer (named "dep_permit" permits (bare ()))
        val reducing_ss = reducing ()
        val blocked = named "dep_block" blocks reducing_ss
      in
        follows_views ``dep_p (dep_c (dep_h a))`` ``dep_p (dep_k a)``
          [(blocked, fn () => named "dep_block" blocks (reducing ()),
            false),
           (simpLib.remove_simps ["dep_block"] blocked, reducing, true),
           (named "dep_bridge" bridge reducing_ss,
            fn () => named "dep_bridge" bridge (reducing ()), false),
           (bare (), bare, false)] andalso
        leaves_term ``dep_p (dep_k a)``
          (clasimpLib.asm_full_simp (bare ()) [])
          ([], ``dep_p (dep_c (dep_g a))``)
      end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ =
  (tprint "LHS view dependencies include failed conditional attempts";
   if lhs_dependency_fixture () then OK ()
   else die "LHS view dependency inventory or rejection is incomplete");

(* Views across changes of the simpset: rewrites added, removed,
   filtered and suspended, conditions blocked and unblocked, keyed and
   keyless conversions, a changed condition depth, AC and congruence
   fragments, an abstraction consumer, and decision procedures that read
   the simpset's rewrites. *)
fun lhs_cache_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "viewCacheFixture"
        val g = new_definition ("cache_g_def", ``cache_g (x:bool) = T``)
        val h = new_definition ("cache_h_def", ``cache_h (x:bool) = T``)
        val c = new_definition ("cache_c_def", ``cache_c (x:bool) = T``)
        val k = new_definition ("cache_k_def", ``cache_k (x:bool) = T``)
        val u = new_definition ("cache_u_def", ``cache_u (x:bool) = T``)
        val v = new_definition ("cache_v_def", ``cache_v (x:bool) = T``)
        val q = new_definition ("cache_q_def", ``cache_q = T``)
        val opaque = new_definition ("cache_opaque_def", ``cache_opaque = T``)
        val _ = new_constant ("cache_p", bool --> bool)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC [g,h,c,k,u,v,q,opaque])
        val original = proof ``!x. cache_c (cache_g x) = cache_k x``
        val reducer = proof ``!x. cache_g x = cache_h x``
        val unrelated = proof ``!x. cache_u x = cache_v x``
        val bridge = proof ``!x. cache_k x = cache_c (cache_h x)``
        val conditional = proof ``!x. cache_q ==> (cache_g x = cache_h x)``
        val permits = proof ``cache_q = T``
        val blocks = proof ``cache_q = cache_opaque``
        val unread = proof ``!x. cache_v x = T``
        val named = named_rewrite
        fun bare () = named "cache_source" original simpLib.empty_ss
        fun reducing () = named "cache_reduce" reducer (bare ())
        fun joined () = named "cache_bridge" bridge (reducing ())
        fun guarded () =
          named "cache_conditional" conditional
            (named "cache_permit" permits (bare ()))
        fun converter key = simpLib.conv_ss
          {name="cache_keyed",key=key,trace=100,
           conv=fn _ => fn _ => Conv.REWR_CONV (Drule.SPEC_ALL reducer)}
        fun keyed () =
          simpLib.++ (bare (),converter (SOME ([],``cache_g (x:bool)``)))
        val op_def = new_definition
          ("cache_op_def", ``cache_op (x:bool) (y:bool) = T``)
        val comm = Tactical.prove
          (``!x y. cache_op x y = cache_op y x``,
           Rewrite.REWRITE_TAC [op_def])
        val assoc = Tactical.prove
          (``!x y z. cache_op (cache_op x y) z = cache_op x (cache_op y z)``,
           Rewrite.REWRITE_TAC [op_def])
        val congruence = Tactical.prove
          (``!x y. (x = y) ==> (cache_g x = cache_g y)``,
           Rewrite.REWRITE_TAC [g])
        fun with_congruence ss = simpLib.++ (ss,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],filter=NONE,dprocs=[],
           congs=[congruence]})
        val app_def = new_definition
          ("cache_app_def", ``cache_app (f:bool -> bool) x = f x``)
        val consumes_abstraction = Tactical.prove
          (``!P x. cache_app (\v. P v) x = P x``,
           Tactical.EVERY
             [Rewrite.REWRITE_TAC [app_def],Tactic.BETA_TAC,
              Rewrite.REWRITE_TAC []])
        (* A procedure that reads the rewrites: once one about
           [cache_u] is among them, it rewrites [cache_g x] to
           [cache_h x], so the source gets a view. *)
        exception FixtureContext of thm list
        val unrelated_head = fst (strip_comb ``cache_u (x:bool)``)
        fun has_trigger th =
          aconv (fst (strip_comb (boolSyntax.lhs
            (#2 (boolSyntax.strip_forall (concl th)))))) unrelated_head
          handle HOL_ERR _ => false
        val decision = Traverse.CONTEXT_REDUCER
          {name=SOME "cache context",initial=FixtureContext [],
           addcontext=fn (FixtureContext old,added) =>
             FixtureContext (added @ old) | _ => raise Fail "fixture context",
           apply=fn {context,...} =>
             case context of
                 FixtureContext rules =>
                   (fn tm => if List.exists has_trigger rules then
                       Conv.REWR_CONV (Drule.SPEC_ALL reducer) tm
                     else raise Conv.UNCHANGED)
               | _ => raise Fail "fixture context"}
        fun opaque_ss () = named "cache_source" original
          (simpLib.++ (simpLib.empty_ss,simpLib.dproc_ss decision))
        (* A named procedure fragment sees the rewrites added after it,
           as it does at goal time. *)
        fun context_ss () = named "cache_source" original
          (simpLib.++ (simpLib.empty_ss,simpLib.name_ss "cache_context"
                                          (simpLib.dproc_ss decision)))
        (* One that declares what it reads: a rewrite it does not read
           leaves the view out, one it reads brings it in. *)
        val _ = clasimpLib.declare_context_reads ("cache_declared",
          fn th => if has_trigger th then [([],``cache_g (x:bool)``)]
                   else [])
        fun declared_ss () = named "cache_source" original
          (simpLib.++ (simpLib.empty_ss,simpLib.name_ss "cache_declared"
                                          (simpLib.dproc_ss decision)))
        (* A relational procedure reads the theorems of its relation
           only. *)
        fun relational_ss () = named "cache_source" original
          (simpLib.++ (simpLib.empty_ss,numSimps.MOD_ss))
        fun source_named ss prefix = valOf (List.find
          (fn source => Option.getOpt
            (Option.map (String.isPrefix prefix o #Name)
              (#1 (simpLib.source_rewrite source)),false))
          (simpLib.rewrite_source_handles ss))
        fun suspended prefix ss =
          simpLib.suspend_rewrite_sources [source_named ss prefix] ss
        val bare_ss = bare ()
        val reducing_ss = named "cache_reduce" reducer bare_ss
        val extended = named "cache_unrelated" unrelated reducing_ss
        val joined_ss = named "cache_bridge" bridge reducing_ss
        val guarded_ss =
          named "cache_conditional" conditional
            (named "cache_permit" permits bare_ss)
        val blocked_ss = named "cache_block" blocks guarded_ss
        val keyed_ss =
          simpLib.++ (bare_ss,converter (SOME ([],``cache_g (x:bool)``)))
        val opaque_initial = opaque_ss ()
        val context_initial = context_ss ()
        val declared_initial = declared_ss ()
        val relational_initial = relational_ss ()
        val opaque_extended = named "cache_unrelated" unrelated opaque_initial
        fun also name theorem make () = named name theorem (make ())
      in
        follows_views ``cache_p (cache_c (cache_h a))`` ``cache_p (cache_k a)``
          [(bare_ss,bare,false),
           (reducing_ss,reducing,true),
           (extended,also "cache_unrelated" unrelated reducing,true),
           (simpLib.remove_ssfrags ["cache_reduce"] extended,
            also "cache_unrelated" unrelated bare,false),
           (joined_ss,joined,false),
           (simpLib.remove_simps ["cache_bridge"] joined_ss,reducing,true),
           (simpLib.filter_rewrites
              (fn (_,th) => not (aconv (concl th) (concl reducer)))
              reducing_ss,bare,false),
           (blocked_ss,also "cache_block" blocks guarded,false),
           (simpLib.remove_simps ["cache_block"] blocked_ss,guarded,true),
           (keyed_ss,keyed,true),
           (simpLib.remove_simps ["cache_keyed"] keyed_ss,bare,false),
           (simpLib.++ (bare_ss,converter NONE),
            fn () => simpLib.++ (bare (),converter NONE),true),
           (simpLib.set_cond_depth 2 reducing_ss,
            fn () => simpLib.set_cond_depth 2 (reducing ()),true),
           (simpLib.++ (bare_ss,converter (SOME ([],``x:bool``))),
            fn () => simpLib.++ (bare (),converter (SOME ([],``x:bool``))),
            true),
           (simpLib.++ (reducing_ss,simpLib.empty_ssfrag),reducing,true),
           (simpLib.++ (reducing_ss,simpLib.ac_ss [(comm,assoc)]),
            fn () => simpLib.++ (reducing (),simpLib.ac_ss [(comm,assoc)]),
            true),
           (with_congruence reducing_ss,
            fn () => with_congruence (reducing ()),true),
           (named "cache_abstraction" consumes_abstraction reducing_ss,
            also "cache_abstraction" consumes_abstraction reducing,true),
           (opaque_initial,opaque_ss,false),
           (opaque_extended,also "cache_unrelated" unrelated opaque_ss,true),
           (context_initial,context_ss,false),
           (named "cache_unrelated" unrelated context_initial,
            also "cache_unrelated" unrelated context_ss,true),
           (declared_initial,declared_ss,false),
           (named "cache_unread" unread declared_initial,
            also "cache_unread" unread declared_ss,false),
           (named "cache_unrelated" unrelated declared_initial,
            also "cache_unrelated" unrelated declared_ss,true),
           (relational_initial,relational_ss,false),
           (named "cache_unread" unread relational_initial,
            also "cache_unread" unread relational_ss,false),
           (* A fragment added again gives its rewrites new handles. *)
           (named "cache_reduce" reducer bare_ss,reducing,true),
           (suspended "cache_reduce" reducing_ss,
            fn () => suspended "cache_reduce" (reducing ()),false),
           (suspended "cache_bridge" joined_ss,
            fn () => suspended "cache_bridge" (joined ()),true),
           (suspended "cache_unrelated" opaque_extended,
            fn () => suspended "cache_unrelated"
                       (also "cache_unrelated" unrelated opaque_ss ()),
            false)]
      end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "incremental LHS view tables equal fresh derivations";
         if lhs_cache_fixture () then OK ()
         else die "LHS view cache invalidation or reuse is incomplete");

(* ORDER_DP decides the source's literal [RSUBSET order_r order_t] once
   the rewrites give it an order and a chain of facts, and so gives the
   source a view.  Each simpset is built on the one before it: the view
   comes with the fact that completes the chain, be it an equation, and
   stays when an unrelated rewrite is added. *)
fun order_reads_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "viewOrderFixture"
        val relation = ``:num -> num -> bool``
        val everywhere = ``\(x:num) (y:num). T``
        val relations = map
          (fn name => new_definition (name ^ "_def",
             boolSyntax.mk_eq (mk_var (name,relation),everywhere)))
          ["order_r","order_s","order_t"]
        val o_def = new_definition ("order_o_def", ``order_o (x:bool) = T``)
        val k_def = new_definition ("order_k_def", ``order_k = T``)
        val unrelated = new_definition ("order_u_def", ``order_u = T``)
        val _ = new_constant ("order_p", bool --> bool)
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC
          (relationTheory.RSUBSET :: o_def :: k_def :: relations))
        val source =
          proof ``order_o (relation$RSUBSET order_r order_t) = order_k``
        val first = proof ``relation$RSUBSET order_r order_s``
        val second = proof ``relation$RSUBSET order_s order_t``
        val equal = proof ``order_s = order_t``
        val axiom = Thm.INST_TYPE
          (map (fn variable => {redex = variable,residue = ``:num``})
            (type_vars_in_term (concl relationTheory.RSUBSET_WeakOrder)))
          relationTheory.RSUBSET_WeakOrder
        val named = named_rewrite
        fun with_order ss = simpLib.++ (ss,orderLib.ORDER_ss)
        fun start ss =
          named "order_axiom" axiom (named "order_source" source ss)
        fun ordered () = start (with_order boolSimps.bool_ss)
        fun late () =
          with_order (named "order_first" first (start boolSimps.bool_ss))
        fun also name theorem make () = named name theorem (make ())
        val ordered_ss = ordered ()
        val first_ss = named "order_first" first ordered_ss
        val chained_ss = named "order_second" second first_ss
        val chained = also "order_second" second
                        (also "order_first" first ordered)
      in
        follows_views ``order_p (order_o T)`` ``order_p order_k``
          [(late (),late,false),
           (named "order_equal" equal first_ss,
            also "order_equal" equal (also "order_first" first ordered),
            true),
           (also "order_equal" equal late (),also "order_equal" equal late,
            false),
           (ordered_ss,ordered,false),
           (first_ss,also "order_first" first ordered,false),
           (named "order_equal" equal first_ss,
            also "order_equal" equal (also "order_first" first ordered),
            true),
           (chained_ss,chained,true),
           (named "order_unrelated" unrelated chained_ss,
            also "order_unrelated" unrelated chained,true)]
      end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "incremental LHS views follow the order facts ORDER_DP reads";
         if order_reads_fixture () then OK ()
         else die "an order fact left a stale LHS view");

(* Views over random scope changes: rules added, removed, reordered,
   swapped and toggled to bounded rewrites, procedures and keyed
   conversions added, and scopes withdrawn, from a fixed seed.  A bound
   is a quota the simpset keeps across invocations; this one is never
   spent, so that a simpset used again simplifies as a fresh one does.
   Rules come from a small pool over [view_f0..4], each rewriting to a
   larger index, so the views are many and overlap.  [view_ob x =
   view_oc x] and [view_ob x = view_od x] rewrite the same argument of
   [view_oa (view_ob x) = view_oe x] two ways, so their order decides
   that view; no other rule mentions these.
   As in a scope, each simpset is built on the simpset of its longest
   prefix built before.  Each simplifies a probe of every pattern the
   rules can view as the same simpset built afresh does, its rewrites
   and fragments installed under other names, so that the fresh one
   shares no table entry with the incremental ones. *)
fun view_differential_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        open boolSyntax
        val _ = new_theory "viewDifferential"
        val x = mk_var ("x",``:num``)
        val definitions = List.tabulate (5,fn i =>
          new_definition ("view_f" ^ Int.toString i ^ "_def",
            mk_eq (mk_comb (mk_var ("view_f" ^ Int.toString i,
                                    ``:num -> num``),x),x)))
        val holds_def =
          new_definition ("view_holds_def", ``view_holds (x:num) = T``)
        val witness_def = new_definition ("view_c_def", ``view_c = 0``)
        val trigger_def =
          new_definition ("view_trigger_def", ``view_trigger (x:num) = x``)
        val _ = new_constant ("view_probe", ``:num list -> bool``)
        fun f i = fst (strip_comb (lhs (#2 (strip_forall
          (concl (List.nth (definitions,i)))))))
        val holds = ``view_holds``
        val witness = ``view_c``
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC
          (holds_def::trigger_def::definitions))
        val seed = ref 0w1
        fun random n =
          (seed := !seed * 0w1103515245 + 0w12345;
           Word.toInt (Word.mod (Word.>> (!seed,0w8),Word.fromInt n)))
        fun pick l = List.nth (l,random (length l))
        fun random_rule () =
          let
            val i = random 4
            val j = random 5
            val k = i + 1 + random (4 - i)
            val nested = mk_comb (f i,mk_comb (f j,x))
            val single = mk_comb (f i,x)
            val smaller = mk_comb (f k,x)
          in
            proof (case random 6 of
                0 => mk_forall (x,mk_eq (nested,smaller))
              | 1 => mk_forall (x,mk_eq (single,smaller))
              | 2 => mk_forall (x,mk_imp (mk_comb (holds,x),
                                          mk_eq (nested,smaller)))
              | 3 => mk_eq (mk_comb (f i,witness),mk_comb (f k,witness))
              | 4 => mk_forall (x,mk_comb (holds,single))
              | _ => mk_forall (x,mk_eq (nested,x)))
          end
        val rules = Vector.tabulate (14,fn _ => random_rule ())
        exception DifferentialContext of thm list
        val trigger = ``view_trigger``
        fun has_trigger theorem =
          Lib.can (find_term (same_const trigger)) (concl theorem)
        val procedure_rule = proof ``!x. view_f1 x = view_f2 x``
        val decision = Traverse.CONTEXT_REDUCER
          {name=SOME "differential context",
           initial=DifferentialContext [],
           addcontext=fn (DifferentialContext old,added) =>
             DifferentialContext (added @ old)
                       | _ => raise Fail "differential context",
           apply=fn {context,...} =>
             case context of
                 DifferentialContext rules =>
                   (fn tm => if List.exists has_trigger rules then
                       Conv.REWR_CONV (Drule.SPEC_ALL procedure_rule) tm
                     else raise Conv.UNCHANGED)
               | _ => raise Fail "differential context"}
        val keyed_rule = proof ``!x. view_f3 x = view_f4 x``
        val trigger_rule = proof ``!x. view_trigger x = view_f4 x``
        val overlap_definitions = map (fn name =>
          new_definition ("view_o" ^ name ^ "_def",
            mk_eq (mk_comb (mk_var ("view_o" ^ name,``:num -> num``),x),x)))
          ["a","b","c","d","e"]
        fun overlap_proof tm = Tactical.prove (tm,
          Rewrite.REWRITE_TAC overlap_definitions)
        val overlap_c = overlap_proof ``!x. view_ob x = view_oc x``
        val overlap_d = overlap_proof ``!x. view_ob x = view_od x``
        val source_rule =
          overlap_proof ``!x. view_oa (view_ob x) = view_oe x``
        val named = named_rewrite
        datatype fragment = Rule of string * int * bool
                          | Named_procedure | Procedure | Keyed | Trigger
                          | Overlap_c | Overlap_d | Source
        fun install prefix fragment ss =
          case fragment of
              Rule (name,i,once) =>
                let val theorem = Vector.sub (rules,i)
                in named (prefix ^ name)
                     (if once then BoundedRewrites.Ntimes theorem 99999
                      else theorem) ss
                end
            | Named_procedure => simpLib.++ (ss,
                simpLib.name_ss (prefix ^ "differential_procedure")
                  (simpLib.dproc_ss decision))
            | Procedure => simpLib.++ (ss,simpLib.dproc_ss decision)
            | Keyed => simpLib.++ (ss,simpLib.conv_ss
                {name=prefix ^ "differential_keyed",
                 key=SOME ([],``view_f3 (x:num)``),trace=100,
                 conv=fn _ => fn _ => Conv.REWR_CONV
                   (Drule.SPEC_ALL keyed_rule)})
            | Trigger => named (prefix ^ "differential_trigger")
                trigger_rule ss
            | Overlap_c => named (prefix ^ "differential_overlap_c")
                overlap_c ss
            | Overlap_d => named (prefix ^ "differential_overlap_d")
                overlap_d ss
            | Source => named (prefix ^ "differential_source")
                source_rule ss
        val built = ref ([] : (fragment list * simpLib.simpset) list)
        fun build [] = simpLib.empty_ss
          | build fragments =
              case List.find (fn (key,_) => key = fragments) (!built) of
                  SOME (_,ss) => ss
                | NONE =>
                    let
                      val count = length fragments
                      val ss = install "" (List.last fragments)
                                 (build (List.take (fragments,count - 1)))
                    in built := (fragments,ss) :: !built; ss end
        fun fresh fragments =
          List.foldl (fn (fragment,ss) => install "fresh_" fragment ss)
            simpLib.empty_ss fragments
        fun shuffle [] = []
          | shuffle l =
              let val i = random (length l)
              in List.nth (l,i) ::
                   shuffle (List.take (l,i) @ List.drop (l,i + 1))
              end
        fun change fragments =
          case random 12 of
              0 => fragments @ [Named_procedure]
            | 1 => fragments @ [Procedure]
            | 2 => fragments @ [Keyed]
            | 3 => fragments @ [Trigger]
            | 4 =>
                (case List.mapPartial
                        (fn Rule (name,_,_) => SOME name | _ => NONE)
                        fragments of
                     [] => fragments
                   | names =>
                       let val name = pick names
                       in List.filter
                            (fn Rule (other,_,_) => other <> name
                              | _ => true) fragments
                       end)
            | 5 => shuffle fragments
            | 6 =>
                (case List.filter (fn Rule _ => true | _ => false)
                        fragments of
                     [] => fragments
                   | rules =>
                       let val name = case pick rules of
                                          Rule (name,_,_) => name
                                        | _ => raise Fail "differential"
                       in map (fn Rule (other,i,once) =>
                                    Rule (other,i,
                                          if other = name then not once
                                          else once)
                                | fragment => fragment) fragments
                       end)
            | 7 => fragments @ [pick [Overlap_c,Overlap_d,Source]]
            | 8 =>
                if length fragments < 2 then fragments
                else
                  let
                    val i = random (length fragments)
                    val j = random (length fragments)
                  in
                    List.tabulate (length fragments,fn k =>
                      List.nth (fragments,
                                if k = i then j else if k = j then i else k))
                  end
            | _ => fragments @
                     [Rule ("r" ^ Int.toString (random 6),random 14,false)]
        (* Every pattern a rule or its view can match: [f i (f j n)],
           [f i (f j (f k n))] for the conditions, [f i view_c], and the
           overlapping rules' arguments. *)
        val n = mk_var ("n",``:num``)
        val indices = List.tabulate (5,I)
        val pairs = List.concat (map (fn i => map (fn j => (i,j)) indices)
                                  indices)
        val terms =
          map (fn (i,j) => mk_comb (f i,mk_comb (f j,n))) pairs @
          map (fn (i,j) => mk_comb (f i,mk_comb (f j,mk_comb (f 0,n))))
            pairs @
          map (fn i => mk_comb (f i,witness)) indices @
          [``view_oa (view_ob n)``,``view_oa (view_oc n)``,
           ``view_oa (view_od n)``,``view_trigger n``]
        val probe = ([],mk_comb (``view_probe``,
                                 listSyntax.mk_list (terms,``:num``)))
        fun agrees fragments =
          same_outcome
            (outcome (clasimpLib.asm_full_simp (build fragments) []) probe,
             outcome (clasimpLib.asm_full_simp (fresh fragments) []) probe)
        fun sequence steps =
          let
            fun loop 0 _ _ = true
              | loop n history fragments =
                  let
                    val next = if random 8 = 0 then pick history
                               else change fragments
                  in
                    agrees next andalso loop (n - 1) (next::history) next
                  end
          in built := []; loop steps [[]] [] end
      in
        List.all (fn _ => sequence 25) (List.tabulate (6,fn _ => ()))
      end
  in Portable.finally (fn () => Context.restore saved) run () end

val _ = (tprint "incremental LHS view tables equal fresh ones under change";
         if view_differential_fixture () then OK ()
         else die "an incremental LHS view table differs from a fresh one")

(* [fa (fb x) = fe x]'s view depends on which of [fb x = fc x] and
   [fb x = fd x] rewrites [fb x] first, so swapping them is a change,
   even when the same rewrites come back with new handles: the one
   added later rewrites first, and the view follows it. *)
fun view_order_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "viewOrder"
        val definitions = map new_definition
          [("order_fa_def", ``order_fa (x:num) = 0``),
           ("order_fb_def", ``order_fb (x:num) = x``),
           ("order_fc_def", ``order_fc (x:num) = x``),
           ("order_fd_def", ``order_fd (x:num) = x``),
           ("order_fe_def", ``order_fe (x:num) = 0``)]
        val _ = new_constant ("order_p", ``:num -> num -> bool``)
        fun proof tm =
          Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val source = proof ``!x. order_fa (order_fb x) = order_fe x``
        val first = proof ``!x. order_fb x = order_fc x``
        val second = proof ``!x. order_fb x = order_fd x``
        val named = named_rewrite
        val e = simpLib.empty_ss
        (* The source after, or before, the two rewrites in the order
           given. *)
        fun after_source (n1,r1) (n2,r2) () =
          named n2 r2 (named n1 r1 (named "src" source e))
        fun before_source (n1,r1) (n2,r2) () =
          named "src" source (named n2 r2 (named n1 r1 e))
        val R = ("R",first)
        val S = ("S",second)
        val probe = ``order_p (order_fa (order_fc n)) (order_fa (order_fd n))``
        fun agrees (ss,fresh,expected) =
          let
            val result =
              outcome (clasimpLib.asm_full_simp ss []) ([],probe)
          in
            same_outcome (result,Leaves [([],expected)]) andalso
            same_outcome (result,
              outcome (clasimpLib.asm_full_simp (fresh ()) []) ([],probe))
          end
        val via_c = ``order_p (order_fe n) (order_fa (order_fd n))``
        val via_d = ``order_p (order_fa (order_fc n)) (order_fe n)``
      in
        List.all agrees
          [(after_source R S (),after_source R S,via_d),
           (after_source S R (),after_source S R,via_c),
           (before_source R S (),before_source R S,via_d),
           (before_source S R (),before_source S R,via_c)]
      end
  in Portable.finally (fn () => Context.restore saved) run () end

val _ = (tprint "swapped overlapping rewrites rederive the view they reach";
         if view_order_fixture () then OK ()
         else die "a view kept the order of rewrites that changed places")

(* A context-reading procedure, named in its own fragment, sees the
   rewrites added after it when the views are derived, as it does when
   the goal is simplified.  Here it rewrites [fb x] to [fc x] once
   [ctx_trigger] is among them, so [fa (fb x) = fe x] gets the view
   [fa (fc x) = fe x], which closes the goal after the procedure's
   step. *)
fun procedure_context_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "procedureContext"
        val definitions = map new_definition
          [("ctx_fa_def", ``ctx_fa (x:num) = 0``),
           ("ctx_fb_def", ``ctx_fb (x:num) = x``),
           ("ctx_fc_def", ``ctx_fc (x:num) = x``),
           ("ctx_fe_def", ``ctx_fe (x:num) = 0``),
           ("ctx_trigger_def", ``ctx_trigger (x:num) = 0``)]
        fun proof tm =
          Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val source = proof ``!x. ctx_fa (ctx_fb x) = ctx_fe x``
        val procedure_rule = proof ``!x. ctx_fb x = ctx_fc x``
        val trigger_rule = proof ``!x. ctx_trigger x = ctx_fe x``
        val trigger = ``ctx_trigger``
        exception ProcedureContext of thm list
        fun has_trigger theorem =
          Lib.can (find_term (same_const trigger)) (concl theorem)
        val decision = Traverse.CONTEXT_REDUCER
          {name=SOME "procedure context",initial=ProcedureContext [],
           addcontext=fn (ProcedureContext old,added) =>
             ProcedureContext (added @ old)
                       | _ => raise Fail "procedure context",
           apply=fn {context,...} =>
             case context of
                 ProcedureContext rules =>
                   (fn tm => if List.exists has_trigger rules then
                       Conv.REWR_CONV (Drule.SPEC_ALL procedure_rule) tm
                     else raise Conv.UNCHANGED)
               | _ => raise Fail "procedure context"}
        fun named name theorem ss = simpLib.++ (ss,
          simpLib.name_ss name (simpLib.rewrites_with_names
            [({Thy=Theory.current_theory (),Name=name},theorem)]))
        val ss =
          simpLib.++ (clasimpLib.clasimp_ss (),
            simpLib.name_ss "procedure_context" (simpLib.dproc_ss decision))
          |> named "ctx_trigger_rule" trigger_rule
          |> named "ctx_source" source
      in
        valid_closes
          (clasimpLib.CS_CLARSIMP_TAC (clasetLib.the_claset ()) ss)
          ([],``ctx_fa (ctx_fb a) = ctx_fe a``)
      end
  in Portable.finally (fn () => Context.restore saved) run () end

val _ = (tprint "a named procedure's context reaches the views";
         if procedure_context_fixture () then OK ()
         else die "the views were derived without the procedure's context")

(* A CS tactic applied to the simpset a process_clasimp_args callback
   receives, the explicit-simpset way to supply theorem arguments to the
   tactics that take a claset and a simpset. *)
fun supplied_cs make ss arguments =
  clasimpLib.process_clasimp_args
    (fn cs => fn simpset => fn _ => make cs simpset)
    clasetLib.empty_cs ss arguments


(* Supplied rules get views as ambient ones do, against the ambient
   reducers only, and share their quotas with them.  [sup_c (sup_g x) =
   sup_k x] supplied with [sup_g x = sup_h x] ambient rewrites
   [sup_c (sup_h a)]: [sup_p (sup_c (sup_h a))] becomes [sup_p (sup_k
   a)] through the view only. *)
fun supplied_view_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "suppliedViewFixture"
        val g = new_definition ("sup_g_def", ``sup_g (x:bool) = T``)
        val h = new_definition ("sup_h_def", ``sup_h (x:bool) = T``)
        val c = new_definition ("sup_c_def", ``sup_c (x:bool) = T``)
        val k = new_definition ("sup_k_def", ``sup_k (x:bool) = T``)
        val c2 = new_definition ("sup_c2_def", ``sup_c2 (x:bool) = T``)
        val k2 = new_definition ("sup_k2_def", ``sup_k2 (x:bool) = T``)
        val _ = new_constant ("sup_p", bool --> bool)
        val _ = new_constant ("sup_q", bool --> bool --> bool)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC [g,h,c,k,c2,k2])
        val original = proof ``!x. sup_c (sup_g x) = sup_k x``
        val reducer = proof ``!x. sup_g x = sup_h x``
        fun rewrites theorems =
          simpLib.++ (simpLib.empty_ss,simpLib.rewrites theorems)
        val ambient = rewrites [reducer]
        val probe = ([],``sup_p (sup_c (sup_h a))``)
        val viewed = ``sup_p (sup_k a)``
        fun simp ss arguments = clasimpLib.asm_full_simp ss arguments
        fun unchanged ss arguments =
          leaves [probe] (simp ss arguments) probe
        val specialised = Drule.SPEC_ALL original
        val another = Drule.GEN_ALL (Thm.TRANS
          (Thm.REFL (boolSyntax.lhs (concl specialised))) specialised)
        val once = BoundedRewrites.Once original
        (* A bounded rule and its view share one quota: the raw pass
           spends it on [sup_c (sup_g a)], and the views find it
           spent; two quotas serve two occurrences. *)
        val pair = ([],``sup_q (sup_c (sup_g a)) (sup_c (sup_h b))``)
        val views = ([],``sup_q (sup_c (sup_h a)) (sup_c (sup_h b))``)
        val quota_checks =
          [leaves_term ``sup_q (sup_k a) (sup_c (sup_h b))``
             (simp ambient [once]) pair,
           leaves_term ``sup_q (sup_k a) (sup_k b)``
             (simp ambient [BoundedRewrites.Ntimes original 2]) pair,
           leaves_term ``sup_q (sup_k a) (sup_k b)``
             (simp ambient [once,once]) views,
           not (closes (simp ambient [once]) views)]
        (* Controls among the arguments stay controls. *)
        val controls =
          [markerLib.Excl "supplied",markerLib.ExclSF "supplied",
           markerLib.Cong original,
           simpLib.Split original,markerLib.AC reducer original,
           markerLib.NoAsms,markerLib.IgnAsm [QUOTE "supplied"],
           clasetLib.Simp original,clasetLib.Iff original,
           BoundedRewrites.Once (markerLib.Excl "supplied")]
        (* A procedure reading the rewrites receives the supplied
           original as it is, without its bound. *)
        exception SuppliedContext of thm list
        val primed = ref ([] : thm list)
        val decision = Traverse.CONTEXT_REDUCER
          {name=SOME "supplied fixture context",initial=SuppliedContext [],
           addcontext=fn (SuppliedContext old,added) =>
             (primed := added @ !primed; SuppliedContext (added @ old))
             | _ => raise Fail "supplied context",
           apply=fn _ => Conv.NO_CONV}
        val with_context = simpLib.++ (ambient,simpLib.dproc_ss decision)
        val primed_once =
          leaves_term viewed (simp with_context [once]) probe andalso
          List.exists (fn th => aconv (concl th) (concl original)) (!primed)
          andalso List.all (not o can BoundedRewrites.DEST_BOUNDED) (!primed)
        (* An abstraction consumer among the arguments keeps the
           abstraction the view's argument would lose to eta.  It is
           conditional on what nothing proves, so it only governs
           the views and never rewrites. *)
        val app = new_definition
          ("sup_app_def", ``sup_app (f:bool -> bool) x = f x``)
        val _ = new_constant ("sup_never", bool)
        val eta_rule = Tactical.prove
          (``!x. sup_app (\v. sup_g v) x = sup_k x``,
           Tactical.EVERY [Rewrite.REWRITE_TAC [app,g,k],Tactic.BETA_TAC,
                           Rewrite.REWRITE_TAC []])
        val eta_consumer = Tactical.prove
          (``!P x. sup_never ==> sup_app (\v. P v) x = P x``,
           Tactical.EVERY [Rewrite.REWRITE_TAC [app],Tactic.BETA_TAC,
                           Rewrite.REWRITE_TAC []])
        val eta_ss = simpLib.++ (ambient,boolSimps.ETA_ss)
        val retained = ([],``sup_p (sup_app (\v. sup_h v) a)``)
        val policy_checks =
          [leaves_term viewed (simp eta_ss [eta_rule])
             ([],``sup_p (sup_app sup_g a)``),
           leaves_term ``sup_p (sup_app sup_h a)``
             (simp eta_ss [eta_rule]) retained,
           leaves_term viewed (simp eta_ss [eta_rule,eta_consumer]) retained]
        (* The supplied rules are compiled once for the invocation. *)
        val compilations = ref 0
        val counted_ss = simpLib.++ (ambient,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME (fn rule =>
             (compilations := !compilations + 1; [rule]))})
        val compiled_once =
          leaves_term viewed (simp counted_ss [once]) probe andalso
          !compilations = 1
        val checks =
          [leaves_term viewed (simp ambient [original]) probe,
           (* A supplied reducer reduces no supplied or ambient rule. *)
           unchanged simpLib.empty_ss [original,reducer],
           unchanged (rewrites [original]) [reducer],
           leaves_term viewed
             (simp (simpLib.set_cond_depth 2 ambient) [original]) probe,
           leaves_term viewed (simp ambient [another]) probe,
           leaves_term viewed (simp ambient (original::controls @ [once]))
             probe,
           primed_once,compiled_once] @ quota_checks @ policy_checks
        (* The views' derivation is charged to the invocation's budget,
           in a context whose simpset holds the reducer. *)
        val _ = BasicProvers.augment_srw_ss [simpLib.rewrites [reducer]]
        fun clarsimp rules budget =
          clasimpLib.CLARSIMP_TAC_BUDGETED budget rules
        val budget_check =
          replays_with_twin
            (clarsimp [original],probe,Leaves [([],viewed)])
            (clarsimp [proof ``!x. sup_c2 (sup_g x) = sup_k2 x``],
             ([],``sup_p (sup_c2 (sup_h a))``),
             Leaves [([],``sup_p (sup_k2 a)``)])
        val checks = checks @ [budget_check]
        val _ = print ("SUPPLIED_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "supplied LHS views retain controls and memo budget usage";
         if supplied_view_fixture () then OK ()
         else die "supplied LHS binding or charge replay is incomplete");

(* A supplied converse suspends the one ambient rewrite that turns its
   right side into its left side, by one parallel rewrite, for the
   invocation only, and keeps its way. *)
fun supplied_converse_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "suppliedConverseFixture"
        fun constant name = new_definition
          (name ^ "_def",
           boolSyntax.mk_eq
             (mk_comb (mk_var (name,bool --> bool),mk_var ("x",bool)),
              boolSyntax.T))
        val definitions = map constant
          ["cx_l","cx_r","cx_s","cx_t","cx_box","cx_dst",
           "cx2_l","cx2_r","cx2_s","cx2_t",
           "cy_l","cy_r","cy_s","cc_l","cc_r"]
        val pair = new_definition
          ("cx_pair_def", ``cx_pair (x:bool) (y:bool) = T``)
        val p = new_definition ("cx_p_def", ``cx_p = T``)
        val cc_p = new_definition ("cc_p_def", ``cc_p = T``)
        val _ = new_constant ("cx_q", bool --> bool --> bool)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC (pair::p::cc_p::definitions))
        val forward = proof ``!x. cx_l x = cx_r x``
        val sibling = proof ``!x. cx_s x = cx_t x``
        val reverse = boolLib.GSYM forward
        val parallel = proof
          ``!x y. cx_pair (cx_r x) (cx_r y) = cx_pair (cx_l x) (cx_l y)``
        val dependent = proof ``!x. cx_box (cx_l x) = cx_dst x``
        val named = named_rewrite
        val ambient = named "cx_source" (CONJ forward sibling)
          pureSimps.pure_ss
        fun simp ss arguments = clasimpLib.asm_full_simp ss arguments
        val both = ([],``cx_q (cx_r a) (cx_s b)``)
        val oriented = ``cx_q (cx_l a) (cx_t b)``
        val conditional_reverse = proof ``!x. cx_p ==> (cx_r x = cx_l x)``
        val bounded_ss = named "cx_once" (BoundedRewrites.Ntimes forward 2)
          pureSimps.pure_ss
        (* Detection does not spend the ambient rule's quota. *)
        fun ambient_quota expected =
          aconv (boolSyntax.rhs (concl (Conv.QCONV
            (simpLib.SIMP_CONV bounded_ss []) ``cx_l x``))) expected
        val quota =
          leaves_term ``cx_q (cx_l a) (cx_r b)``
            (simp bounded_ss [BoundedRewrites.Once reverse])
            ([],``cx_q (cx_r a) (cx_r b)``) andalso
          ambient_quota ``cx_r x`` andalso ambient_quota ``cx_r x`` andalso
          ambient_quota ``cx_l x``
        (* An unrelated suspension must not renew an installed use. *)
        fun shared hidden first second =
          let
            fun once (th,_) = [(th,BoundedRewrites.BOUNDED (ref 1))]
            val maker = simpLib.SSFRAG
              {name=NONE,convs=[],rewrs=[],ac=[],filter=SOME once,
               dprocs=[],congs=[]}
            val (parent,rules) =
              if hidden then
                (simpLib.clear_rules (simpLib.++ (pureSimps.pure_ss,maker)),
                 [forward,sibling])
              else (named "cx_parent" forward pureSimps.pure_ss,
                    [BoundedRewrites.Once sibling])
            val layer = simpLib.rewrites rules
            fun extend ss = simpLib.++ (ss,layer)
            val _ = clasimpLib.derive_simpset extend parent
            val ss = clasimpLib.derive_simpset extend parent
            val goal = ([],``cx_q (cx_s b) T``)
            fun spent () = aconv (boolSyntax.rhs (concl (Conv.QCONV
              (simpLib.SIMP_CONV ss []) ``cx_s b``))) ``cx_s b``
          in
            leaves_term ``cx_q (cx_t b) T`` (simp ss first) goal andalso
            leaves_term ``cx_q (cx_s b) T`` (simp ss second) goal andalso
            spent ()
          end
        val box = ([],``cx_q (cx_box (cx_r a)) T``)
        val boxed = ``cx_q (cx_dst a) T``
        val checks =
          [(* The converse, not its sibling in the same theorem. *)
           leaves_term oriented (simp ambient [reverse]) both,
           leaves_term ``cx_q (cx_r a) (cx_t b)`` (simp ambient [])
             ([],``cx_q (cx_l a) (cx_s b)``),
           (* Parallel occurrences of the right side. *)
           leaves_term ``cx_q (cx_pair (cx_l a) (cx_l b)) T``
             (simp ambient [parallel])
             ([],``cx_q (cx_pair (cx_r a) (cx_r b)) T``),
           (* Nothing to suspend once the converse is excluded. *)
           leaves_term oriented
             (simp (simpLib.remove_simps ["cx_source.1"] ambient) [reverse])
             both,
           (* The view of a rule supplied with the converse, before and
              after. *)
           leaves_term boxed (simp ambient [dependent]) box,
           leaves_term boxed (simp ambient [dependent,reverse]) box,
           leaves_term boxed (simp ambient [dependent]) box,
           (* A conditional converse suspends an unconditional rule. *)
           leaves_term oriented
             (simp (simpLib.++ (ambient,simpLib.rewrites [p]))
                [conditional_reverse]) both,
           quota, shared false [reverse] [], shared false [] [reverse],
           shared true [reverse] [], shared true [] [reverse]]
        (* Budgets, in a context that holds the ambient rules: a repeated
           invocation charges as the first; a cycle longer than one
           rewrite, and a conditional ambient converse, are not
           suspended, and the invocation loops to its limit. *)
        val _ = BasicProvers.augment_srw_ss
          [simpLib.rewrites
             [CONJ forward sibling,
              proof ``!x. cx2_l x = cx2_r x``,proof ``!x. cx2_s x = cx2_t x``,
              proof ``!x. cy_l x = cy_r x``,proof ``!x. cy_r x = cy_s x``,
              proof ``!x. cc_p ==> (cc_l x = cc_r x)``,cc_p]]
        fun clarsimp rules budget =
          clasimpLib.CLARSIMP_TAC_BUDGETED budget rules
        fun loops rules goal =
          case charged (clarsimp rules) (SOME 2000) goal of
              (Cutoff (searchBudget.Normalization,usage),_) =>
                #normalization usage = 2000
            | _ => false
        val budget_checks =
          [replays_with_twin
             (clarsimp [reverse],both,Leaves [([],oriented)])
             (clarsimp [proof ``!x. cx2_r x = cx2_l x``],
              ([],``cx_q (cx2_r a) (cx2_s b)``),
              Leaves [([],``cx_q (cx2_l a) (cx2_t b)``)]),
           loops [proof ``!x. cy_s x = cy_l x``] ([],``cx_q (cy_s a) T``),
           loops [proof ``!x. cc_r x = cc_l x``] ([],``cx_q (cc_r a) T``),
           (* Controls alone charge nothing more. *)
           #2 (charged (clarsimp [markerLib.Excl "cx_control",
                                  markerLib.NoAsms]) NONE both) =
           #2 (charged (clarsimp []) NONE both)]
        val checks = checks @ budget_checks
        val _ = print ("CONVERSE_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "supplied converses retain orientation and memo budget usage";
         if supplied_converse_fixture () then OK ()
         else die "supplied converse lookup or binding is incomplete");

(* The views of the ambient rewrites, of an explicit simpset and of the
   context's, with decision procedures, bounded rules and changes of the
   context.  [work_p (work_c (work_h a))] becomes [work_p (work_k a)]
   through the view of [work_c (work_g x) = work_k x] only. *)
fun simpset_views_fixture () =
  let
    val saved = Context.snapshot ()
    val saved_ss = clasimpLib.clasimp_ss ()
    fun run () =
      let
        val _ = new_theory "workingSimpsetFixture"
        val g = new_definition ("work_g_def", ``work_g (x:bool) = T``)
        val h = new_definition ("work_h_def", ``work_h (x:bool) = T``)
        val c = new_definition ("work_c_def", ``work_c (x:bool) = T``)
        val k = new_definition ("work_k_def", ``work_k (x:bool) = T``)
        val u = new_definition ("work_u_def", ``work_u (x:bool) = T``)
        val v = new_definition ("work_v_def", ``work_v (x:bool) = T``)
        val _ = new_constant ("work_p", bool --> bool)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC [g,h,c,k,u,v])
        val original = proof ``!x. work_c (work_g x) = work_k x``
        val reducer = proof ``!x. work_g x = work_h x``
        val unrelated = proof ``!x. work_u x = work_v x``
        val named = named_rewrite
        val ambient = named "work_source" original
          (named "work_reducer" reducer simpLib.empty_ss)
        val probe = ([],``work_p (work_c (work_h a))``)
        val viewed = ``work_p (work_k a)``
        fun simp ss = clasimpLib.asm_full_simp ss []
        fun views ss = leaves_term viewed (simp ss) probe
        fun unchanged ss = leaves [probe] (simp ss) probe
        fun converts ss input expected =
          let val theorem = Conv.QCONV (simpLib.SIMP_CONV ss []) input
          in null (hyp theorem) andalso
             aconv (boolSyntax.rhs (concl theorem)) expected
          end
        fun with_decisions ss =
          simpLib.++ (simpLib.++ (ss,orderLib.ORDER_ss),
                      linarithLib.LINARITH_ss)
        (* The views are the invocation's: the simpset given is left as
           it was. *)
        val own = views ambient andalso
          converts ambient ``work_c (work_h x)`` ``work_c (work_h x)``
        (* Order and arithmetic procedures keep working beside them. *)
        val decisions =
          views (with_decisions ambient) andalso
          closes (simp (with_decisions ambient))
            ([],``(m:num) < n /\ n < p ==> m + 1 < p``)
        val exclusions =
          unchanged (simpLib.remove_simps ["work_source"] ambient) andalso
          unchanged (simpLib.remove_simps ["work_reducer"] ambient) andalso
          views (named "work_unrelated" unrelated ambient)
        (* A bounded ambient rule and its view share the quota the
           simpset keeps across invocations. *)
        val bounded = named "work_once" (BoundedRewrites.Once original)
          (named "work_reducer" reducer simpLib.empty_ss)
        val shared_quota = views bounded andalso
          converts bounded ``work_c (work_g x)`` ``work_c (work_h x)``
        val exhausted = named "work_twice" (BoundedRewrites.Ntimes original 2)
          (named "work_reducer" reducer simpLib.empty_ss)
        val exhausted_quota =
          converts exhausted ``work_c (work_g x)`` ``work_k x`` andalso
          converts exhausted ``work_c (work_g x)`` ``work_k x`` andalso
          unchanged exhausted
        val decision_once = with_decisions
          (named "work_decision_once" (BoundedRewrites.Once original)
             (named "work_reducer" reducer simpLib.empty_ss))
        val decision_quota = views decision_once andalso
          unchanged decision_once
        (* The context's simpset: its views follow the declarations, its
           [arith] facts do not change them, and returning to a context
           gives back the simpset it had. *)
        val goal = ([],``work_c (work_h a) = work_k a``)
        val _ = BasicProvers.augment_srw_ss
          [simpLib.name_ss "work_default"
             (simpLib.rewrites_with_names
               [({Thy=current_theory (),Name="work_default_source"},original),
                ({Thy=current_theory (),Name="work_default_reducer"},
                 reducer)])]
        val default_views =
          closes (clasimpLib.CLARSIMP_TAC []) goal andalso
          views (clasimpLib.clasimp_ss ()) andalso
          converts (clasimpLib.clasimp_ss ())
            ``work_c (work_h x)`` ``work_c (work_h x)``
        val (arith_ctxt,plain_ctxt) = contexts_with_and_without_fact ()
        val plain_ss = clasimpLib.clasimp_ss_of plain_ctxt
        val arith_ss = clasimpLib.clasimp_ss_of arith_ctxt
        val arith_views =
          closes_in plain_ctxt (clasimpLib.CLARSIMP_TAC []) goal andalso
          closes_in arith_ctxt (clasimpLib.CLARSIMP_TAC []) goal andalso
          not (Portable.pointer_eq (plain_ss,arith_ss)) andalso
          Portable.pointer_eq (plain_ss,clasimpLib.clasimp_ss_of plain_ctxt)
        val _ = BasicProvers.diminish_srw_ss ["work_default"]
        val removal = not (closes (clasimpLib.CLARSIMP_TAC []) goal)
        val _ = Context.restore saved
        val restored =
          Portable.pointer_eq (saved_ss,clasimpLib.clasimp_ss ())
        (* An explicit simpset does not derive the context's. *)
        val default_compiles = ref 0
        val instrumented = simpLib.++
          (BasicProvers.srw_ss (),simpLib.SSFRAG
            {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
             filter=SOME (fn theorem =>
               (default_compiles := !default_compiles + 1; [theorem]))})
        val _ = BasicProvers.temp_setsimpset instrumented
        val _ = default_compiles := 0
        val explicit_independent = valid_closes
          (clasimpLib.asm_full_simp pureSimps.pure_ss []) ([],``T``)
          andalso !default_compiles = 0
        val checks =
          [own,decisions,exclusions,shared_quota,exhausted_quota,
           decision_quota,default_views,arith_views,removal,restored,
           explicit_independent]
        val _ = print ("WORKING_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "views follow explicit and context simpsets and their quotas";
         if simpset_views_fixture () then OK ()
         else die "working simpset views or quotas are incomplete");

(* An abstraction consumer, [pol_app (\v. P v) x = P x], keeps the
   abstraction at its argument from eta-contraction, in the views of the
   ambient and the supplied rules alike, for the invocation that supplies
   it.  The one here is conditional on what nothing proves, so it governs
   the views and never rewrites.  The view of [pol_app (\v. pol_g v) x =
   pol_k x] with [pol_g x = pol_h x] is [pol_app pol_g x = pol_k x]
   without it, and [pol_app (\v. pol_h v) x = pol_k x] with it. *)
local
  fun policy_theory name =
    let
      val _ = new_theory name
      val g = new_definition ("pol_g_def", ``pol_g (x:bool) = T``)
      val h = new_definition ("pol_h_def", ``pol_h (x:bool) = T``)
      val k = new_definition ("pol_k_def", ``pol_k (x:bool) = T``)
      val app = new_definition
        ("pol_app_def", ``pol_app (f:bool -> bool) x = f x``)
      val _ = new_constant ("pol_never", bool)
      val _ = new_constant ("pol_p", bool --> bool)
      fun proof tm = Tactical.prove
        (tm,Tactical.EVERY [Rewrite.REWRITE_TAC [app,g,h,k],
                           Tactic.BETA_TAC,Rewrite.REWRITE_TAC []])
    in
      {source = proof ``!x. pol_app (\v. pol_g v) x = pol_k x``,
       reducer = proof ``!x. pol_g x = pol_h x``,
       consumer = proof ``!P x. pol_never ==> pol_app (\v. P v) x = P x``,
       supplied_reducer = proof ``!x. pol_h x = pol_k x``,
       contracted = ([],``pol_p (pol_app pol_g a)``),
       retained = ([],``pol_p (pol_app (\v. pol_h v) a)``),
       viewed = ``pol_p (pol_k a)``,
       eta_contracted = ``pol_p (pol_app pol_h a)``}
    end
  fun simp ss arguments = clasimpLib.asm_full_simp ss arguments
  fun with_decisions ss =
    simpLib.++ (simpLib.++ (ss,orderLib.ORDER_ss),linarithLib.LINARITH_ss)
in
fun binding_policy_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val {source,reducer,consumer,supplied_reducer,contracted,retained,
             viewed,eta_contracted} = policy_theory "bindingPolicyFixture"
        val named = named_rewrite
        val reducing = named "pol_reducer" reducer
          (simpLib.++ (simpLib.empty_ss,boolSimps.ETA_ss))
        val ambient = named "pol_source" source reducing
        val checks =
          [leaves_term viewed (simp ambient []) contracted,
           leaves_term eta_contracted (simp ambient []) retained,
           leaves_term viewed (simp ambient [consumer]) retained,
           leaves [contracted] (simp ambient [consumer]) contracted,
           leaves_term viewed (simp reducing [source,consumer]) retained,
           (* Only for the invocation that supplies it. *)
           leaves_term viewed (simp ambient []) contracted,
           (* A supplied reducer reduces no ambient rule. *)
           leaves_term ``pol_p (pol_app (\v. pol_k v) a)``
             (simp ambient [consumer,supplied_reducer]) retained]
        val _ = print ("BINDING_POLICY_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "ambient and supplied views share abstraction policy";
         if binding_policy_fixture () then OK ()
         else die "ambient and supplied view policies disagree");

(* A condition that names a variable the rule's left side does not is
   discharged by naming a witness from the context, and the naming is
   charged to the invocation: closing [wc_q 7] from [wc_p 3] costs
   more candidates with [wc_p n ==> wc_q x] than with [wc_p 3 ==> wc_q
   x]. *)
fun witness_charge_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "witnessChargeFixture"
        val _ = new_constant ("wc_p", ``:num -> bool``)
        val q = new_definition ("wc_q_def", ``wc_q (x:num) = ?n. wc_p n``)
        fun proof witness statement = Tactical.prove (statement,
          Tactical.EVERY
            [Rewrite.REWRITE_TAC [q], Tactical.REPEAT Tactic.STRIP_TAC,
             Tactic.EXISTS_TAC witness, Rewrite.ASM_REWRITE_TAC []])
        val witnessed = proof ``n:num`` ``!n x. wc_p n ==> wc_q x``
        val fixed = proof ``3:num`` ``!x. wc_p 3 ==> wc_q x``
        fun candidates rule =
          let
            val budget = searchBudget.unbounded ()
          in
            if closes (clasimpLib.CLARSIMP_TAC_BUDGETED budget [rule])
                 ([``wc_p 3``], ``wc_q 7``)
            then SOME (#candidates (searchBudget.usage budget))
            else NONE
          end
      in
        case (candidates witnessed, candidates fixed) of
            (SOME named, SOME given) => named > given
          | _ => false
      end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "naming a witness is charged to the invocation";
         if witness_charge_fixture () then OK ()
         else die "the witness was not named or not charged");

(* The same with decision procedures, and with the source bounded: a
   quota spent before the invocation stays spent, and one left is
   shared by the views of successive invocations. *)
fun bound_working_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val {source,reducer,consumer,contracted,retained,viewed,...} =
          policy_theory "boundWorkingFixture"
        val named = named_rewrite
        val reducing = named "bw_reducer" reducer
          (simpLib.++ (simpLib.empty_ss,boolSimps.ETA_ss))
        val ambient = with_decisions (named "bw_source" source reducing)
        val once_ss = with_decisions
          (named "bw_once" (BoundedRewrites.Once source) reducing)
        val consumed = aconv (boolSyntax.rhs (concl (Conv.QCONV
          (simpLib.SIMP_CONV once_ss []) ``pol_app (\v. pol_g v) x``)))
          ``pol_k x``
        val twice_ss = with_decisions
          (named "bw_twice" (BoundedRewrites.Ntimes source 2) reducing)
        val checks =
          [leaves_term viewed (simp ambient [consumer]) retained,
           leaves [contracted] (simp ambient [consumer]) contracted,
           consumed,
           leaves [retained] (simp once_ss [consumer]) retained,
           leaves_term viewed (simp twice_ss [consumer]) retained,
           leaves_term viewed (simp twice_ss [consumer]) retained,
           leaves [retained] (simp twice_ss [consumer]) retained]
        val _ = print ("BOUND_WORKING_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "views keep the abstraction policy, decisions and quotas";
         if bound_working_fixture () then OK ()
         else die "views lose the policy or revive a spent quota");

(* An invocation binds its supplied rules once: they are compiled once,
   a converse among them suspends the ambient rule, and a consumer's
   policy is that of the rules as compiled -- one the simpset's filter
   drops governs nothing.  The binding is charged to the invocation's
   budget, and a repeated invocation is charged the same. *)
fun early_binding_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val {source,reducer,consumer,retained,eta_contracted,...} =
          policy_theory "earlyBindingFixture"
        val definitions = map (fn name => new_definition
          (name ^ "_def",boolSyntax.mk_eq (mk_comb
             (mk_var (name,bool --> bool),mk_var ("x",bool)),boolSyntax.T)))
          ["early_l","early_r","early_box","early_dst",
           "early2_l","early2_r"]
        val _ = new_constant ("early_q",bool --> bool --> bool)
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val forward = proof ``!x. early_l x = early_r x``
        val reverse = BoundedRewrites.Once (boolLib.GSYM forward)
        val dependent = proof ``!x. early_box (early_l x) = early_dst x``
        val named = named_rewrite
        val ambient = named "early_source" source (named "early_reducer"
          reducer (simpLib.++ (simpLib.empty_ss,boolSimps.ETA_ss)))
        val drop = simpLib.++ (ambient,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME (K [])})
        val base = named "early_forward" forward
          (named "early_dependent" dependent pureSimps.pure_ss)
        (* Compilations of the supplied rules; assumptions made while
           deriving a view compile too, with themselves as hypotheses. *)
        val compiles = ref 0
        val counted = simpLib.++ (base,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME (fn (item as (theorem,_)) =>
             (if null (hyp theorem) then compiles := !compiles + 1 else ();
              [item]))})
        val both = ([],``early_q (early_r a) (early_r b)``)
        val once = ``early_q (early_l a) (early_r b)``
        val bound_once =
          leaves_term once
            (clasimpLib.asm_full_simp counted [reverse,consumer]) both
          andalso !compiles = 2
        val _ = BasicProvers.augment_srw_ss
          [simpLib.rewrites
             [forward,dependent,proof ``!x. early2_l x = early2_r x``]]
        fun clarsimp rules budget =
          clasimpLib.CLARSIMP_TAC_BUDGETED budget rules
        val checks =
          [leaves_term eta_contracted
             (clasimpLib.asm_full_simp drop [consumer]) retained,
           bound_once,
           replays_with_twin
             (clarsimp [reverse,consumer],both,Leaves [([],once)])
             (clarsimp [BoundedRewrites.Once
                          (proof ``!x. early2_r x = early2_l x``),consumer],
              ([],``early_q (early2_r a) (early2_r b)``),
              Leaves [([],``early_q (early2_l a) (early2_r b)``)])]
        val _ = print ("EARLY_BINDING_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "supplied rules are bound once for their invocation";
         if early_binding_fixture () then OK ()
         else die "a supplied rule was bound again or lost its policy");
end

(* An invocation's consumers -- its simplification passes, raw and
   viewed, and the wrappers its search adds -- share one binding of the
   supplied rules: a bounded rule spent by one is spent for all, a
   theorem's conjuncts share its bound, and supplied views take
   precedence over ambient ones. *)
fun invocation_state_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "invocationStateFixture"
        val definitions = map (fn name => new_definition
          (name ^ "_def",boolSyntax.mk_eq (mk_comb
             (mk_var (name,bool --> bool),mk_var ("x",bool)),boolSyntax.T)))
          ["iv_g","iv_h","iv_c","iv_d","iv_k","iv_a","iv_b"]
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val source = proof ``!x. iv_c (iv_g x) = iv_k x``
        val ambient_source = proof ``!x. iv_d (iv_g x) = iv_k x``
        val reducer = proof ``!x. iv_g x = iv_h x``
        val sibling = proof ``!x. iv_a x = iv_b x``
        val ambient = simpLib.++ (boolSimps.bool_ss,simpLib.name_ss
          "invocation ambient" (simpLib.rewrites [reducer,ambient_source]))
        val once = BoundedRewrites.Once source
        val target = ([],``iv_c (iv_h a) = iv_k a``)
        val twice = ([],``iv_c (iv_h a) = iv_k a /\ iv_c (iv_h b) = iv_k b``)
        val priority_ambient =
          simpLib.++ (ambient,simpLib.rewrites [source])
        val checks =
          [closes (clasimpLib.asm_full_simp ambient [once]) target,
           closes (clasimpLib.safe_asm_full_simp ambient [once])
             ([],``iv_d (iv_h a) = iv_k a``),
           not (closes (supplied_cs clasimpLib.CS_CLARSIMP_TAC ambient
                          [once]) twice),
           closes (supplied_cs clasimpLib.CS_CLARSIMP_TAC ambient
                     [BoundedRewrites.Ntimes source 2]) twice,
           leaves_term ``iv_c (iv_h b) = iv_k b``
             (clasimpLib.asm_full_simp ambient
                [BoundedRewrites.Once (CONJ source sibling)])
             ([],``iv_a a = iv_b a /\ iv_c (iv_h b) = iv_k b``),
           closes
             (clasimpLib.asm_full_simp priority_ambient
                [proof ``!x. iv_c (iv_g x) = iv_a x``])
             ([],``iv_c (iv_h b) = iv_a b``)]
        val _ = print ("INVOCATION_STATE_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "invocation consumers share installed originals and views";
         if invocation_state_fixture () then OK ()
         else die "invocation state loses views or revives originals");

(* The tactics' classical search reaches the supplied rules through the
   wrappers they add: a view of a supplied rule closes the goal, its
   bound is shared with the rest of the invocation, and the arguments'
   controls apply. *)
fun bound_pipeline_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "boundPipelineFixture"
        val definitions = map (fn name => new_definition
          (name ^ "_def",boolSyntax.mk_eq (mk_comb
             (mk_var (name,bool --> bool),mk_var ("x",bool)),boolSyntax.T)))
          ["bp_g","bp_h","bp_c","bp_k","bp_i","bp_o"]
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val source = proof ``!x. bp_c (bp_g x) = bp_k x``
        val direct = proof ``!x. bp_i x = bp_o x``
        val reducer = proof ``!x. bp_g x = bp_h x``
        val name = {Thy=Theory.current_theory (),Name="reducer"}
        val base = simpLib.++ (boolSimps.bool_ss,
          simpLib.rewrites_with_names [(name,reducer)])
        val ambient = simpLib.++ (base,simpLib.name_ss
          "bound pipeline dummy"
            (simpLib.rewrites [REFL ``bp_sentinel:bool``]))
        val target = ([],``bp_c (bp_h a) = bp_k a``)
        val both = ([],``bp_c (bp_h a) = bp_k a /\ bp_i b = bp_o b``)
        val arguments = [simpLib.ExclSF "bound pipeline dummy",
          BoundedRewrites.Once (CONJ source direct)]
        val tactics =
          [clasimpLib.CS_AUTO_TAC {blast=4,depth=2},clasimpLib.CS_FORCE_TAC,
           clasimpLib.CS_FASTFORCE_TAC,clasimpLib.CS_SLOWSIMP_TAC,
           clasimpLib.CS_BESTSIMP_TAC,clasimpLib.CS_CLARSIMP_TAC]
        fun reaches make =
          not (closes (make clasetLib.empty_cs ambient) target) andalso
          closes (supplied_cs make ambient arguments) target andalso
          not (closes (supplied_cs make ambient arguments) both)
        val checks =
          map reaches tactics @
          [not (closes (clasimpLib.asm_full_simp ambient
             [simpLib.ExclX "rule:boundPipelineFixture.reducer",source])
             target),
           closes (clasimpLib.asm_full_simp boolSimps.bool_ss
             [simpLib.SF (simpLib.name_ss "bound pipeline replacement"
                (simpLib.rewrites [reducer])),source]) target]
        val _ = print ("BOUND_PIPELINE_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "prepared bindings reach classical search wrappers";
         if bound_pipeline_fixture () then OK ()
         else die "search wrapper reinstalls bound original arguments");

(* The order and arithmetic procedures an invocation charges to its
   budget are added before the supplied rules, and read them: a
   supplied fact decides an arithmetic goal.  A procedure of the
   simpset reads a supplied rule as it is, without its bound. *)
fun bound_runtime_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "boundRuntimeFixture"
        val definition = new_definition ("br_goal_def", ``br_goal = T``)
        val m = new_definition ("br_m_def", ``br_m = 3n``)
        val n = new_definition ("br_n_def", ``br_n = 5n``)
        val less = Tactical.prove (``br_m < br_n``,
          Tactical.EVERY [Rewrite.REWRITE_TAC [m,n],
                          Tactic.CONV_TAC numLib.REDUCE_CONV])
        val sentinel = REFL ``br_sentinel:bool``
        val untagged = ref true
        exception RuntimeContext of bool
        val decision = Traverse.CONTEXT_REDUCER
          {name=SOME "bound runtime context",
           initial=RuntimeContext false,
           addcontext=fn (context,theorems) =>
             let
               val enabled = (raise context) handle RuntimeContext flag => flag
               val found = List.filter
                 (fn th => aconv (concl th) (concl sentinel)) theorems
               val _ = untagged := (!untagged andalso List.all
                 (not o can BoundedRewrites.DEST_BOUNDED) found)
             in RuntimeContext (enabled orelse not (null found)) end,
           apply=fn {context,...} => fn tm =>
             let
               val enabled = (raise context) handle RuntimeContext flag => flag
             in if enabled andalso aconv tm ``br_goal`` then definition
                else Conv.NO_CONV tm end}
        val procedure_ss =
          simpLib.++ (simpLib.empty_ss,simpLib.dproc_ss decision)
        val arithmetic = ([],``br_m < br_n + 1``)
        val checks =
          [closes (clasimpLib.asm_full_simp procedure_ss
             [BoundedRewrites.Once sentinel]) ([],``br_goal``),
           !untagged,
           not (closes (clasimpLib.asm_full_simp procedure_ss [])
             ([],``br_goal``)),
           closes (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
             [BoundedRewrites.Once less]) arithmetic,
           not (closes (clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
             []) arithmetic)]
        val _ = print ("BOUND_RUNTIME_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "runtime decision procedures receive bound original context";
         if bound_runtime_fixture () then OK ()
         else die "runtime decision context misses bound originals");

(* Theorem arguments in their claset roles reach the simplifier as
   supplied rules, never as ambient reducers; labels, requirements and
   bounds among them apply to the invocation. *)
fun bound_argument_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "boundArgumentFixture"
        val definitions = map (fn name => new_definition
          (name ^ "_def",boolSyntax.mk_eq (mk_comb
             (mk_var (name,bool --> bool),mk_var ("x",bool)),boolSyntax.T)))
          ["ba_g","ba_h","ba_c","ba_d","ba_k"]
        fun proof tm = Tactical.prove (tm,Rewrite.REWRITE_TAC definitions)
        val reducer = proof ``!x. ba_g x = ba_h x``
        val ambient_source = proof ``!x. ba_d (ba_g x) = ba_k x``
        val supplied_source = proof ``!x. ba_c (ba_g x) = ba_k x``
        val base = simpLib.++ (boolSimps.bool_ss,simpLib.rewrites
          [ambient_source])
        val with_reducer = simpLib.++ (base,simpLib.rewrites [reducer])
        fun clarsimp ss arguments =
          supplied_cs clasimpLib.CS_CLARSIMP_TAC ss arguments
        fun simp ss arguments = clasimpLib.asm_full_simp ss arguments
        val ambient_target = ([],``ba_d (ba_h a) = ba_k a``)
        val direct = ([],``ba_g a = ba_h a``)
        fun role wrap =
          not (closes (clarsimp base [wrap reducer]) ambient_target) andalso
          closes (clarsimp base [wrap reducer]) direct
        val label = markerLib.MK_LABEL ("bound_argument",reducer)
        val exhausted = BoundedRewrites.Ntimes reducer 0
        val zero = searchBudget.create
          {candidates=NONE,applications=NONE,normalization=SOME 0}
        val checks =
          [role clasetLib.Simp,role clasetLib.Iff,
           closes (simp base [markerLib.L "bound_argument"])
             ([concl label],``ba_g a = ba_h a``),
           closes (simp base [markerLib.mk_Req0 reducer]) direct,
           tactic_fails (simp base [markerLib.mk_Req0 exhausted]) direct,
           closes (simp base [markerLib.mk_ReqD reducer]) direct,
           tactic_fails (simp base [markerLib.mk_ReqD exhausted]) direct,
           tactic_fails (simp base [markerLib.mk_ReqD exhausted,
                                    markerLib.mk_Req0 ambient_source]) direct,
           closes (simp with_reducer
             [markerLib.mk_Req0 (BoundedRewrites.Once supplied_source)])
             ([],``ba_c (ba_h a) = ba_k a``),
           (case outcome (clasimpLib.CLARSIMP_TAC_BUDGETED zero
                           [clasetLib.Simp reducer]) direct of
                Cutoff (searchBudget.Normalization,usage) =>
                  #normalization usage = 0
              | _ => false)]
        val _ = print ("BOUND_ARGUMENT_PIPELINE_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "public argument binding preserves roles and original sources";
         if bound_argument_fixture () then OK ()
         else die "argument roles become ambient reducers or lose controls");

(* Each tactic closes a goal with a bounded supplied rule, spending its
   bound: directly, after a claset introduction, with FORCE's depth
   engine alone, and with AUTO's final safe step alone.  The rule is
   compiled once for the invocation. *)
fun bound_driver_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "boundDriverFixture"
        val i = new_definition ("bd_i_def", ``bd_i (x:bool) = T``)
        val o_def = new_definition ("bd_o_def", ``bd_o (x:bool) = T``)
        val p = new_definition
          ("bd_p_def", ``bd_p (x:bool) <=> (bd_i x = bd_o x)``)
        val original = Tactical.prove
          (``!x. bd_i x = bd_o x``,Rewrite.REWRITE_TAC [i,o_def])
        val introduction = #2 (directions p)
        val once = BoundedRewrites.Once original
        val target = ([],``bd_i x = bd_o x``)
        val both = ([],``(bd_i x = bd_o x) /\ (bd_i y = bd_o y)``)
        fun claset safe = clasetLib.add_rule
          {kind=clasetRules.Intro,safe=safe,prio=NONE}
          ("bound driver introduction",introduction) clasetLib.empty_cs
        val compiles = ref 0
        val ambient = simpLib.++ (simpLib.++ (pureSimps.pure_ss,
          simpLib.rewrites [boolTheory.REFL_CLAUSE]),simpLib.SSFRAG
            {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
             filter=SOME (fn theorem =>
               (compiles := !compiles + 1; [theorem]))})
        fun drive make cs goal =
          clasimpLib.process_clasimp_args
            (fn _ => fn ss => fn _ => make cs ss) cs ambient [once] goal
        fun closes_once make cs goal =
          let
            val prefix = !compiles
            val closed = closes (drive make cs) goal
          in closed andalso !compiles = prefix + 1 end
        val drivers =
          [clasimpLib.CS_AUTO_TAC {blast=0,depth=2},clasimpLib.CS_FORCE_TAC,
           clasimpLib.CS_FASTFORCE_TAC,clasimpLib.CS_SLOWSIMP_TAC,
           clasimpLib.CS_BESTSIMP_TAC,clasimpLib.CS_CLARSIMP_TAC]
        fun drives (index,make) =
          closes_once make clasetLib.empty_cs target andalso
          not (closes (drive make clasetLib.empty_cs) both) andalso
          closes_once make (claset (index = 5)) ([],``bd_p x``)
        val schedule = !clasimpLib.force_schedule
        fun depth () =
          (clasimpLib.force_schedule :=
             {best={candidates=1,applications=1,normalization=1},
              tableau={candidates=1,applications=1,normalization=1},
              depth={candidates=5000,applications=500,normalization=500},
              blast_depth=0,classical_depth=1};
           closes_once clasimpLib.CS_FORCE_TAC (claset false)
             ([],``bd_p x``))
        val checks =
          map drives (Lib.enumerate 0 drivers) @
          [Portable.finally
             (fn () => clasimpLib.force_schedule := schedule) depth (),
           closes_once (clasimpLib.CS_AUTO_TAC {blast=0,depth=0})
             (claset true) ([],``bd_p x``)]
        val _ = print ("BOUND_DRIVER_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "tactic drivers retain supplied compilation and consumption";
         if bound_driver_fixture () then OK ()
         else die "tactic driver reinstalls supplied original occurrences");

(* The native rule rewrites the equation to T. Its guarded reading below
   another predicate must still be a rewrite of the same active source. *)
fun installed_witness_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "installedWitnessFixture"
        val f = new_definition ("iw_f_def", ``iw_f (A:num -> bool) = 0``)
        val g = new_definition ("iw_g_def", ``iw_g (x:num) = 0``)
        val h = new_definition ("iw_h_def", ``iw_h (x:num) = 0``)
        val q = new_definition ("iw_q_def", ``iw_q (x:num) = T``)
        val _ = new_constant ("iw_p", ``:num -> bool``)
        val _ = new_constant ("iw_s", ``:num -> bool``)
        fun prove tm = Tactical.prove (tm, Rewrite.REWRITE_TAC [f,g,h,q])
        val rule = prove ``!A x. x IN A ==> (iw_f A = iw_g x)``
        val other = prove ``!A x. x IN A ==> (iw_f A = iw_h x)``
        val need = prove ``!z. iw_p (iw_f iw_s) ==> iw_q z``
        val frag = simpLib.named_rewrites_with_names "iw_rules"
          [({Thy=Theory.current_theory (),Name="iw_rule"},rule)]
        val y = ``y IN (B:num -> bool)``
        val goal = ([y,``iw_p (iw_g y)``], ``iw_p (iw_f B)``)
        val ambiguous = (``z IN (B:num -> bool)`` :: #1 goal,#2 goal)
        val _ = BasicProvers.augment_srw_ss [frag]
        val ss = clasimpLib.clasimp_ss ()
        val _ = BasicProvers.diminish_srw_ss ["iw_rules"]
        val plain = boolSimps.bool_ss
        fun add s rules = simpLib.++ (s,simpLib.rewrites rules)
        val base = simpLib.++ (plain,frag)
        fun simp s = clasimpLib.asm_full_simp s []
        val veto : Traverse.subgoaler = fn _ => fn _ =>
          raise mk_HOL_ERR "installed_witness_fixture" "veto" ""
        val nested = ([``y IN iw_s``,``iw_p (iw_g y)``], ``iw_q z``)
        fun depth n = simp (simpLib.set_cond_depth n (add base [need]))
        val ex = concl (simpLib.Excl "iw_rule")
        val mask = new_definition ("iw_mask_def",boolSyntax.mk_eq
          (mk_comb (mk_var ("iw_mask",type_of (rator ex)),rand ex),ex))
        val masked = (boolSyntax.lhs (concl (Drule.SPEC_ALL mask)) ::
                      #1 goal,#2 goal)
        val counted = add plain [BoundedRewrites.Once rule]
        val native = ([y],``iw_f B = iw_g y``)
        val support = ``u:bool``
        val extra = add base
          [Drule.ADD_ASSUM support (prove ``!x. iw_q (iw_g x)``)]
        val missing = ([y],``iw_q (iw_f B)``)
        val guard = (#1 goal,``iw_p (iw_f iw_s)``)
      in
        closes (simp ss) goal andalso
        leaves [missing] (simp extra) missing andalso
        closes (simp extra) ([support,y],#2 missing) andalso
        leaves [guard] (simp (add base [ASSUME ``y IN iw_s``])) guard
        andalso
        leaves [goal] (simp (clasimpLib.clasimp_ss ())) goal andalso
        leaves [ambiguous] (simp base) ambiguous andalso
        leaves [goal] (simp (simpLib.remove_simps ["iw_rule.1"] ss)) goal
        andalso closes (simp (simpLib.remove_simps ["iw_rule.2"] ss)) goal
        andalso leaves [(ex :: #1 goal,#2 goal)] (simp (add base [mask]))
          masked andalso
        leaves [goal] (simp (simpLib.set_subgoaler veto base)) goal andalso
        leaves [nested] (depth 1) nested andalso closes (depth 2) nested
        andalso closes (simp (add plain [rule,other])) goal andalso
        leaves [goal] (simp (add base [other])) goal andalso
        closes (simp (add base [other])) native andalso
        leaves [goal] (simp counted) goal andalso
        closes (simpLib.ASM_SIMP_TAC counted []) native andalso
        leaves [native] (simpLib.ASM_SIMP_TAC counted []) native
      end
  in Portable.finally (fn () => Context.restore saved) run () end

val _ = check ("installed membership equations keep native controls",
               installed_witness_fixture)

(* The extensional step reads the rewrites the invocation's simplifier
   can use: a supplied reading and a supplied membership rule met only
   through their views decide an equation, and a membership rule the
   simpset excludes, removes or filters out is not read. *)
fun effective_reading_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "effectiveReadingFixture"
        val g = new_definition ("er_g_def", ``er_g (x:bool) = T``)
        val h = new_definition ("er_h_def", ``er_h (x:bool) = T``)
        val c = new_definition ("er_c_def", ``er_c (x:bool) y = T``)
        val d = new_definition ("er_d_def", ``er_d (x:bool) y = T``)
        val b = new_definition ("er_b_def", ``er_b (x:bool) = T``)
        val old = new_definition
          ("er_old_def", ``er_old (y:bool) = \(x:bool). T``)
        val new = new_definition
          ("er_new_def", ``er_new (y:bool) = \(x:bool). T``)
        val rhs = new_definition
          ("er_rhs_def", ``er_rhs (y:bool) = \(x:bool). T``)
        val definitions = [g,h,c,d,b,old,new,rhs,
                           boolTheory.IN_DEF,boolTheory.FUN_EQ_THM]
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC definitions)
        val reading = proof
          ``!x. (er_c (er_g x) = er_d x) <=> er_b x``
        val reducer = proof ``!x. er_g x = er_h x``
        val member = proof ``!x y. x IN er_old y <=> x IN er_rhs y``
        val set_reducer = proof ``!y. er_old y = er_new y``
        fun ambient rewrites = simpLib.++ (pureSimps.pure_ss,
          simpLib.rewrites (boolTheory.REFL_CLAUSE :: rewrites))
        fun auto ss arguments = supplied_cs
          (clasimpLib.CS_AUTO_TAC {blast=0,depth=0}) ss arguments
        val root_goal = ([],``er_c (er_h x) = er_d x``)
        val set_goal = ([],``er_new y = er_rhs y``)
        val old_goal = ([],``er_old y = er_rhs y``)
        val sets = ambient [set_reducer]
        val named = simpLib.++ (sets,simpLib.rewrites_with_names
          [({Thy=Theory.current_theory (),Name="er_member"},member)])
        val discard_base = simpLib.++ (pureSimps.pure_ss,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME (fn _ => [])})
        val discarded = simpLib.++ (discard_base,simpLib.rewrites [member])
        val checks =
          [closes (clasimpLib.asm_full_simp (ambient [reducer,b]) [reading])
             root_goal,
           closes (auto (ambient [reducer,b]) [reading]) root_goal,
           not (clasimpLib.reads_as_membership sets (#2 set_goal)),
           not (closes (clasimpLib.asm_full_simp sets [member]) set_goal),
           closes (auto sets [member]) set_goal,
           closes (auto named []) old_goal,
           not (closes (auto (simpLib.remove_simps ["er_member"] named) [])
                  old_goal),
           not (closes (auto named [simpLib.Excl "er_member"]) old_goal),
           clasimpLib.reads_as_membership named (#2 old_goal),
           not (clasimpLib.reads_as_membership
                  (simpLib.remove_simps ["er_member"] named) (#2 old_goal)),
           not (clasimpLib.reads_as_membership discarded
                  ``er_old y = er_rhs y``)]
        val _ = print ("EFFECTIVE_READING_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "extensional drivers honor installed rewrite views";
         if effective_reading_fixture () then OK ()
         else die "extensional driver cannot see its effective rewrites");

(* A goal the first attempt leaves is retried with the supplied facts
   restated against the goal's assumptions: a fact with a hypothesis
   the goal assumes closes it through its view.  The fact and its view
   are each compiled once, the simpset's procedures read the fact as it
   is, and only while the simpset keeps it.  The retry is charged to the
   invocation's budget. *)
fun bound_transport_fixture () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = new_theory "boundTransportFixture"
        val g = new_definition ("bt_g_def", ``bt_g (x:bool) = T``)
        val h = new_definition ("bt_h_def", ``bt_h (x:bool) = T``)
        val p = new_definition ("bt_p_def", ``bt_p (x:bool) = T``)
        val q = new_definition ("bt_q_def", ``bt_q (x:bool) = T``)
        val r = new_definition ("bt_r_def", ``bt_r (x:bool) = T``)
        fun proof tm = Tactical.prove
          (tm,Rewrite.REWRITE_TAC [g,h,p,q,r])
        val reducer = proof ``!x. bt_g x = bt_h x``
        val bridge = proof ``!x. bt_p x = bt_q x``
        val fact = Drule.ADD_ASSUM ``bt_support:bool``
          (proof ``!x. bt_p (bt_g x)``)
        val conditional = proof ``!x. bt_p (bt_g x) ==> bt_r x``
        val basis = simpLib.++ (pureSimps.pure_ss,simpLib.rewrites
          [boolTheory.REFL_CLAUSE,reducer,bridge])
        val compiled = ref ([] : term list)
        fun fact_rewrite theorem =
          let
            val (_,equation) = boolSyntax.strip_imp_only
              (concl (Drule.SPEC_ALL theorem))
            val (left,right) = boolSyntax.dest_eq equation
            val head = fst (boolSyntax.strip_comb left)
          in aconv right boolSyntax.T andalso
             (aconv head ``bt_p`` orelse aconv head ``bt_q``) end
          handle HOL_ERR _ => false
        fun record (item as (theorem,_)) =
          (if fact_rewrite theorem
           then compiled := concl theorem :: !compiled else ();
           [item])
        val instrumented = simpLib.++ (basis,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME record})
        fun search ss arguments =
          supplied_cs clasimpLib.CS_FASTFORCE_TAC ss arguments
        val supported = ([``bt_support:bool``],``bt_q (bt_h x)``)
        val plain = closes (search instrumented [fact]) supported
        (* The fact and its view, each once. *)
        val one_compile = case !compiled of
            [view,fact] => not (aconv view fact)
          | _ => false
        val primed = ref 0
        val untagged = ref true
        exception TransportContext
        val observer = Traverse.CONTEXT_REDUCER
          {name=SOME "bound transport context",initial=TransportContext,
           addcontext=fn (context,theorems) =>
             let
               val facts = List.filter
                 (fn th => aconv (concl th) (concl fact)) theorems
               val _ = if null facts then () else primed := !primed + 1
               val _ = untagged := (!untagged andalso List.all
                 (not o can BoundedRewrites.DEST_BOUNDED) facts)
             in context end,
           apply=fn _ => Conv.NO_CONV}
        val observed = closes
          (search (simpLib.++ (basis,simpLib.dproc_ss observer)) [fact])
          supported andalso !primed > 0 andalso !untagged
        val discarded = simpLib.++ (basis,simpLib.SSFRAG
          {name=NONE,convs=[],rewrs=[],ac=[],dprocs=[],congs=[],
           filter=SOME (fn (item as (th,_)) =>
             if fact_rewrite th then [] else [item])})
        val no_origin = not (closes (search discarded [fact]) supported)
        val searched = closes (search basis [conditional])
          ([``bt_q (bt_h x)``],``bt_r x``)
        val raw = simpLib.++ (pureSimps.pure_ss,simpLib.rewrites
          [boolTheory.REFL_CLAUSE])
        val marker_closed = closes
          (search raw [BoundedRewrites.Once reducer,
                       clasetLib.Intro conditional])
          ([``bt_p (bt_h x)``],``bt_r x``)
        val _ = BasicProvers.augment_srw_ss
          [simpLib.rewrites [reducer,bridge]]
        val replayed = isSome (replayed_charge
          (fn budget => clasimpLib.FORCE_TAC_BUDGETED budget [fact])
          supported)
        val checks = [plain,one_compile,observed,no_origin,searched,
                      marker_closed,replayed]
        val _ = print ("BOUND_TRANSPORT_RESULTS " ^
          String.concatWith " " (map Bool.toString checks) ^ "\n")
      in List.all I checks end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ = (tprint "bound fact/rule transport retains original sources";
         if bound_transport_fixture () then OK ()
         else die "transport loses fact forms or spends original quotas");

(* A rewrite view follows its proper argument's child-first normal form. *)
fun lhs_guard_fixture () =
  let
    open boolLib
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "lhsGuardFixture"
        val g_def = new_definition
          ("lhs_guard_g_def", ``lhs_guard_g (x:bool) = T``)
        val h_def = new_definition
          ("lhs_guard_h_def", ``lhs_guard_h (x:bool) = T``)
        val c_def = new_definition
          ("lhs_guard_c_def", ``lhs_guard_c (f:bool -> bool) x = f x``)
        val k_def = new_definition
          ("lhs_guard_k_def", ``lhs_guard_k (f:bool -> bool) x = f x``)
        val _ = new_constant ("lhs_guard_p", bool --> bool)
        val _ = new_constant ("lhs_guard_x", bool)
        fun prove_local term = Tactical.prove
          (term,
           Rewrite.REWRITE_TAC [g_def, h_def, c_def, k_def] THEN
           Tactic.BETA_TAC THEN Rewrite.REWRITE_TAC [])
        val source = prove_local
          ``!P x. lhs_guard_c (\v. lhs_guard_g v ==> P v) x =
                  lhs_guard_k P x``
        val reducer = prove_local ``!x. lhs_guard_g x = lhs_guard_h x``
        val target =
          ``lhs_guard_c (\v. lhs_guard_h v ==> lhs_guard_p v)
              lhs_guard_x = lhs_guard_k lhs_guard_p lhs_guard_x``
        fun named name theorem ss = simpLib.++
          (ss, simpLib.rewrites_with_names
            [({Thy=Theory.current_theory (), Name=name}, theorem)])
        val reducing = simpLib.++
          (boolSimps.bool_ss, boolSimps.ETA_ss)
          |> named "lhs_guard_reducer" reducer
        val installed = named "lhs_guard_source" source reducing
        fun checked tactic =
          let
            val (remaining, validate) = test_valid tactic ([], target)
            val proofs = map
              (fn residual => Tactical.prove_goal
                (residual,
                 Rewrite.REWRITE_TAC [g_def, h_def, c_def, k_def] THEN
                 Tactic.BETA_TAC THEN Rewrite.REWRITE_TAC [])) remaining
            val theorem = validate proofs
            val _ = if null (hyp theorem) andalso
                       aconv (concl theorem) target then ()
                    else raise Fail "LHS guard fixture validation"
          in null remaining end
        val ambient = checked (clasimpLib.asm_full_simp installed [])
        val supplied = checked (clasimpLib.asm_full_simp reducing [source])
        fun controls () =
          not (checked (simpLib.SIMP_TAC installed [])) andalso
          not (checked (clasimpLib.asm_full_simp
            (simpLib.remove_simps ["lhs_guard_source"] installed) [])) andalso
          not (checked (clasimpLib.asm_full_simp installed
            [simpLib.Excl "lhs_guard_source"])) andalso
          not (checked (clasimpLib.asm_full_simp
            (named "lhs_guard_source" source boolSimps.bool_ss) [reducer]))
      in ambient andalso supplied andalso controls () end
  in Portable.finally (fn () => Context.restore saved) run () end;

val _ =
  (tprint "rewrite views follow a normalized proper guard argument";
   if lhs_guard_fixture () then OK ()
   else die "rewrite LHS is lost after proper-argument normalization");

(* Deferred views must retain raw subproofs and consumed supplied quotas. *)
local
  open boolLib
  val saved = Context.snapshot ()
  fun run () =
    let
      val _ = new_theory "deferredQuotaFixture"
      val g = new_definition ("dq_g_def", ``dq_g (x:bool) = T``)
      val h = new_definition ("dq_h_def", ``dq_h (x:bool) = T``)
      val c = new_definition ("dq_c_def", ``dq_c (f:bool -> bool) x = f x``)
      val k = new_definition ("dq_k_def", ``dq_k (f:bool -> bool) x = f x``)
      val flag = new_definition ("dq_flag_def", ``dq_flag (x:bool) = T``)
      val _ = new_constant ("dq_p", bool --> bool)
      fun proof tm = Tactical.prove
        (tm, Rewrite.REWRITE_TAC [g,h,c,k,flag] THEN Tactic.BETA_TAC THEN
             Rewrite.REWRITE_TAC [])
      val source = proof
        ``!P x. dq_c (\v. dq_g v ==> P v) x = dq_k P x``
      val reducer = proof ``!x. dq_g x = dq_h x``
      val once_rule = proof ``!x. dq_flag x = T``
      fun named name th ss = simpLib.++ (ss,simpLib.rewrites_with_names
        [({Thy=Theory.current_theory (),Name=name},th)])
      val ss = simpLib.++ (boolSimps.bool_ss,boolSimps.ETA_ss)
        |> named "dq_reducer" reducer |> named "dq_source" source
      val guard = ``dq_c (\v. dq_h v ==> dq_p v) x = dq_k dq_p x``
      val one = ``dq_flag x /\ ^guard``
      val two = ``dq_flag x /\ dq_flag y /\ ^guard``
      fun closes args target =
        let
          val (goals,validate) = Tactical.VALID
            (clasimpLib.asm_full_simp ss args) ([],target)
            (Context.snapshot ())
          val proofs = map (fn goal => Tactical.prove_goal
            (goal,Rewrite.REWRITE_TAC [g,h,c,k,flag] THEN Tactic.BETA_TAC THEN
                  Rewrite.REWRITE_TAC [])) goals
          val theorem = validate proofs
          val _ = if null (hyp theorem) andalso aconv (concl theorem) target
                  then () else raise Fail "deferred quota validation"
        in null goals end
      val checks =
        [closes [BoundedRewrites.Once once_rule] one,
         closes [BoundedRewrites.Ntimes once_rule 2] two,
         not (closes [BoundedRewrites.Once once_rule] two)]
      val _ = print ("DEFERRED_QUOTA_RESULTS " ^
        String.concatWith " " (map Bool.toString checks) ^ "\n")
    in
      tprint "deferred views retain raw proofs and spent rewrite quotas";
      if List.all I checks then OK ()
      else die "retry discarded a raw proof or refreshed a supplied quota"
    end
in
  val _ = Portable.finally (fn () => Context.restore saved) run ()
end;

(* A proof reads the bottom-up declarations of the context it runs in,
   whatever the global context declares. *)
local
  val saved = Context.snapshot ()
  fun run () =
    let
      val _ = new_theory "bottomUpContextFixture"
      val wrap_def = new_definition
        ("bu_wrap_def", ``bu_wrap (n:num) <=> n = 0``)
      val view_def = new_definition
        ("bu_view_def", ``bu_view (n:num) <=> n <> 0``)
      val rule = Tactical.prove
        (``!n. ~bu_wrap n <=> bu_view n``,
         Rewrite.REWRITE_TAC [wrap_def, view_def])
      val pw_def = new_definition ("Pw_def", ``Pw (b:bool) = T``)
      val pw_rw = Tactical.prove
        (``!y. Pw (~bu_wrap y) = T``, Rewrite.REWRITE_TAC [pw_def])
      fun residue ctxt =
        case BasicProvers.SRW_TAC [] [] ([], ``~bu_wrap x``) ctxt of
            ([(_, w)], _) => w
          | _ => ``F``
      val unfolded = ``bu_view x ==> ~bu_wrap x``
      fun auto_closes args goal ctxt =
        closes_in ctxt (clasimpLib.AUTO_TAC args) ([], goal)
      val _ = boolLib.save_thm ("bu_rule1[iff_bottom_up]", rule)
      val with_rule = Context.snapshot ()
      val _ = clasimpLib.remove_iff_bottom_up "bu_rule1"
      val without_rule = Context.snapshot ()
      val _ = boolLib.save_thm ("bu_rule2[iff_bottom_up]", rule)
      val declared = Context.snapshot ()
      val _ = clasimpLib.remove_iff_bottom_up "bu_rule2"
      fun srw_of ctxt = BasicProvers.srw_ss_of ctxt
      (* The global context declares the rule only while [body] runs. *)
      fun globally_declared name body =
        let
          val _ = boolLib.save_thm (name ^ "[iff_bottom_up]", rule)
          val result = body ()
            handle e => (clasimpLib.remove_iff_bottom_up name; raise e)
          val _ = clasimpLib.remove_iff_bottom_up name
        in result end
      fun views_follow () =
        auto_closes [pw_rw] ``Pw (bu_view x)`` with_rule andalso
        not (auto_closes [pw_rw] ``Pw (bu_view x)`` without_rule) andalso
        auto_closes [pw_rw] ``Pw (bu_view x)`` with_rule
    in
      check ("a bottom-up declaration or retraction gives a new srw_ss",
             fn () =>
               not (Portable.pointer_eq
                      (srw_of with_rule, srw_of without_rule)) andalso
               not (Portable.pointer_eq
                      (srw_of without_rule, srw_of declared)));
      check ("SRW_TAC reads the bottom-up rule of its context, global \
             \retracted",
             fn () => aconv (residue with_rule) ``bu_view x``);
      check ("SRW_TAC ignores the global bottom-up rule its context lacks",
             fn () =>
               globally_declared "bu_rule3"
                 (fn () => aconv (residue without_rule) ``~bu_wrap x``));
      check ("AUTO_TAC closes with the rule of its context, global \
             \retracted",
             fn () => auto_closes [] unfolded with_rule);
      check ("AUTO_TAC does not use the global rule its context lacks",
             fn () =>
               globally_declared "bu_rule4"
                 (fn () => not (auto_closes [] unfolded without_rule)));
      check ("rewrite views follow the context, global retracted",
             views_follow);
      check ("rewrite views follow the context, global declared",
             fn () => globally_declared "bu_rule5" views_follow)
    end
in
  val _ = Portable.finally (fn () => Context.restore saved) run ()
end;

(* The rule an [Iff] derives from [(!y. EVEN y ==> dd x y) <=> x <= x] is
   a safe introduction rule invertible only as stated.  Lifted to its atom
   it applied to the true [dd a 1] and left [EVEN 1], which the simplifier
   took to [F].  Not a corpus entry; the review of 2026-12-20 found it. *)
fun nested_iff_keeps_binder () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "nestedIffFixture"
        val dd_def =
          boolLib.new_definition
            ("nested_iff_dd_def",
             ``nested_iff_dd (x:num) (y:num) <=> x <= x + y``)
        val iff =
          Tactical.prove
            (Parse.Term
               [QUOTE "!x:num. (!y. EVEN y ==> nested_iff_dd x y) <=> \
                      \x <= x"],
             Rewrite.REWRITE_TAC
               [dd_def, arithmeticTheory.LESS_EQ_ADD,
                arithmeticTheory.LESS_EQ_REFL])
        val tactic = clasimpLib.AUTO_TAC [clasetLib.Iff iff]
        val goal = ([], Parse.Term [QUOTE "nested_iff_dd (a:num) 1"])
      in
        tactic_fails tactic goal orelse
        not (List.exists (fn (_, w) => Term.aconv w boolSyntax.F)
               (residual tactic goal))
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("AUTO_TAC keeps the binder of an Iff's derived introduction rule",
     nested_iff_keeps_binder)

(* In each goal below three premises close a subgoal [P ?x], and only
   the instance [b] closes the other, [closing_order_qq ?x]; the others
   lead into an endless chain of the supplied [qq (ff x) ==> qq x].  The
   fast searches take the instance by what it makes of the other subgoal,
   so they close with the right premise oldest, newest or in between.
   Not corpus entries; the review of 2026-12-20 found the two-premise
   goals. *)
fun closes_in_every_premise_order () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "closingOrderFixture"
        val _ = new_constant ("closing_order_qq", ``:num -> bool``)
        val ff_def =
          boolLib.new_definition
            ("closing_order_ff_def", ``closing_order_ff (x:num) = x``)
        val rule =
          Tactical.prove
            (``!x. closing_order_qq (closing_order_ff x) ==>
                   closing_order_qq x``,
             Rewrite.REWRITE_TAC [ff_def])
        val rules = [clasetLib.Intro rule]
        fun orders [] = [[]]
          | orders values =
              List.concat
                (map
                   (fn value =>
                     map (fn rest => value :: rest)
                       (orders (List.filter (not o aconv value) values)))
                   values)
        val members =
          orders [``P (a:num) : bool``, ``P (b:num) : bool``,
                  ``P (c:num) : bool``]
        fun chain premises : Abbrev.goal =
          ([], boolSyntax.list_mk_imp
                 (premises,
                  ``(!x. P x ==> closing_order_qq x ==> R) ==>
                    closing_order_qq b ==> R``))
        fun choice premises : Abbrev.goal =
          (premises @ [``closing_order_qq b``],
           ``?x:num. P x /\ closing_order_qq x``)
        val goals = map chain members @ map choice members
      in
        List.all
          (fn tactic => List.all (closes_within 20 tactic) goals)
          [classicalLib.FAST_TAC rules, clasimpLib.FASTFORCE_TAC rules]
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("FAST_TAC and FASTFORCE_TAC close in every order of the premises",
     closes_in_every_premise_order)

(* The search expands [choice_g] first, as the other goal stands on an
   unknown.  In the first goal the search then closes [choice_p ?y], which
   must not discard the other rule for [choice_g].  In the second, the rule
   for [choice_g] binds [?x], to a value [choice_q ?x] has only with the
   other rule.  In the third and fourth, a safe rule replaces
   [choice_e ?x ?u] by a goal without [?x] before [choice_g] is closed.  In
   the fifth, [choice_e ?y ?x] may be closed by [?y := ?x], which keeps [z]
   from [?x].  In the sixth, [?y := ?x] is the only way, and [?x := ?w] then
   keeps [z] from [?w].  Either rule may be tried first.  Not corpus
   entries. *)
fun opaque_rule definitions quotation =
  Tactical.prove (Parse.Term quotation, Rewrite.REWRITE_TAC definitions)

(* A proof of the first case uses neither side of the unrelated splits.
   The last split, in contrast, must supply the first witness on both
   branches. *)
val _ =
  check
    ("FORCE skips sibling cases only with a proof of their parent",
     in_new_theory "forceCasesFixture" (fn () =>
       let
         val _ = List.app (fn n => new_constant (n, ``:num -> bool``))
           ["fcP", "fcQ", "fcA", "fcB"]
         val def = new_definition
           ("fcW_def", ``fcW (x:num) = (($? fcP) /\ ($? fcQ))``)
         val fact = opaque_rule [def] `($? fcP) /\ ($? fcQ) ==> fcW 0`
         val force = clasimpLib.FORCE_TAC [fact]
         fun split j =
           let val n = numSyntax.term_of_int (j + 1)
           in boolSyntax.mk_disj (mk_comb (``fcA``,n), mk_comb (``fcB``,n))
           end
         fun cases k ps = (List.tabulate (k,split) @ ps, ``fcW 0``)
         val _ = new_constant ("fcR", ``:num -> num -> bool``)
         fun atom j =
           let val n = numSyntax.term_of_int (j + 1)
               val m = numSyntax.term_of_int (j + 2)
           in ``fcR ^n ^m`` end
         fun proved_with context facts ps =
           case clasimpLib.FORCE_TAC facts (context ps, ``fcW 0``)
                  (Context.snapshot ()) of
               ([],v) =>
                 let val th = v []
                     val expected = ps @ List.concat (map hyp facts)
                 in aconv (concl th) ``fcW 0`` andalso
                    List.all (fn h => Lib.op_mem aconv h expected) (hyp th)
                    andalso List.all (fn h => Lib.op_mem aconv h (hyp th))
                              expected
                 end
             | _ => false
         val proved = proved_with (fn ps => List.tabulate (9,split) @ ps)
         val many = proved_with (fn ps => ps @ List.tabulate (120,atom))
       in
         many [fact] [``fcP 3 /\ fcQ 4``] andalso
         many [] [concl fact,``fcP 3 /\ fcQ 4``] andalso
         proved [fact] [``fcP 3 /\ fcQ 4``] andalso
         proved [Thm.ASSUME (concl fact)] [``fcP 3 /\ fcQ 4``] andalso
         proved [Thm.CONJUNCT1 (Thm.ASSUME ``fcP 3 /\ fcA 3``),fact]
           [``fcQ 4``] andalso
         proved [] [concl fact,``fcP 3 /\ fcQ 4``] andalso
         proved [fact] [``fcP 3 \/ fcP 5``, ``fcQ 4``] andalso
         tactic_fails force (cases 3 [``fcP 3 \/ fcB 0``, ``fcQ 4``])
       end))

fun depth_searches_close goal rules =
  List.all (fn tactic => closes_within 10 (tactic rules) goal)
    [classicalLib.FAST_TAC, classicalLib.SLOW_TAC,
     clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]

fun keeps_choices_beside () =
  let
    val definitions =
      map new_definition
        [("choice_g_def", ``choice_g = T``),
         ("choice_p_def", ``choice_p (x:num) = T``),
         ("choice_h_def", ``choice_h (x:num) = T``),
         ("choice_i_def", ``choice_i (x:num) = T``),
         ("choice_q_def", ``choice_q (x:num) = T``),
         ("choice_j_def", ``choice_j = T``),
         ("choice_d_def", ``choice_d (x:num) = T``),
         ("choice_e_def", ``choice_e (x:num) (y:num) = T``),
         ("choice_f_def", ``choice_f (x:num) (y:num) = T``),
         ("choice_c_def", ``choice_c (x:num) (y:num) = T``)]
    val rule = opaque_rule definitions
    val intro = clasetLib.Intro o rule
    fun closes_either_way (assumptions, conclusion) others (first, second) =
      let val goal = (map Parse.Term assumptions, Parse.Term conclusion)
      in
        depth_searches_close goal (first :: second :: others) andalso
        depth_searches_close goal (second :: first :: others)
      end
  in
    closes_either_way ([`choice_i u`], `?y. choice_p y /\ choice_g`)
      [intro `!y. choice_p y`]
      (intro `!z. choice_h z ==> choice_g`,
       intro `!z. choice_i z ==> choice_g`) andalso
    closes_either_way
      ([`choice_q 1`], `?x. choice_q x /\ (choice_h x ==> choice_g)`) []
      (intro `choice_h 0 ==> choice_g`,
       intro `choice_h 1 ==> choice_g`) andalso
    List.all
      (fn conclusion =>
         closes_either_way ([`choice_i 0`], conclusion)
           (reversible_intro
              (directions (rule `!u. choice_d u <=> choice_e 0 u`)) @
            [intro `choice_e 1 5`, intro `choice_i 0 ==> choice_j`])
           (intro `choice_h 0 ==> choice_j ==> choice_g`,
            intro `choice_h 1 ==> choice_j ==> choice_g`))
      [`?x u. choice_e x u /\ (choice_h x ==> choice_g)`,
       `?x u. (choice_h x ==> choice_g) /\ choice_e x u`] andalso
    closes_either_way ([], `?y. !z. ?x. choice_e y x /\ choice_f x z`)
      [intro `!z. choice_f z z`]
      (intro `!x. choice_e x x`, intro `!x. choice_e 0 x`) andalso
    closes_either_way
      ([], `?y. !z. ?x w. choice_c y x /\ choice_e x w /\ choice_f w z`)
      [intro `!x. choice_c x x`, intro `!z. choice_f z z`]
      (intro `!x. choice_e x x`, intro `!x. choice_e 0 x`)
  end

val _ =
  check
    ("closing a goal keeps the choices left for the goals beside it",
     in_new_theory "choicesBesideFixture" keeps_choices_beside)

(* The first rule for [endless_g] leaves [endless_l ?m] and a goal that
   assumes it and cannot be solved.  The search expands the latter, whose
   conclusion has no unknown, and every step at it gives [?m] a value that
   closes the former.  There is always another value, so the second rule for
   [endless_g] must be tried before them.  Not a corpus entry. *)
fun leaves_endless_choices () =
  let
    val definitions =
      map new_definition
        [("endless_g_def", ``endless_g = T``),
         ("endless_h_def", ``endless_h = T``),
         ("endless_k_def", ``endless_k = T``),
         ("endless_o_def", ``endless_o = T``),
         ("endless_l_def", ``endless_l (m:num) = T``),
         ("endless_f_def", ``endless_f (m:num) (n:num) = m``)]
    val rule = opaque_rule definitions
    val zero = clasetLib.Dest (rule `endless_l 0 ==> endless_o`)
    val pair =
      clasetLib.Dest
        (rule `!m n. endless_l (endless_f m n) ==> endless_l m /\ endless_l n`)
    val others =
      map (clasetLib.Intro o rule)
        [`!m. endless_l m ==> (endless_l m ==> endless_k) ==> endless_g`,
         `endless_h ==> endless_h ==> endless_h ==> endless_g`,
         `endless_h`, `endless_l 0`,
         `!m n. endless_l m ==> endless_l n ==> endless_l (endless_f m n)`]
  in
    List.all (depth_searches_close ([], ``endless_g``))
      [zero :: pair :: others, pair :: zero :: others]
  end

val _ =
  check
    ("endless choices at a goal that cannot be solved are left for last",
     in_new_theory "endlessChoicesFixture" leaves_endless_choices)

(* The assumption [later_r 0 0] closes the first conjunct with [x = 0]; the
   other needs the value the rule for [later_r] gives [x] when it is used
   again. *)
fun after_an_assumption test () =
  let
    val definitions =
      map new_definition
        [("later_r_def", ``later_r (x:num) (y:num) = T``),
         ("later_p_def", ``later_p (x:num) (y:num) = T``),
         ("later_q_def", ``later_q (x:num) = T``),
         ("later_c_def", ``later_c = 0``),
         ("later_f_def", ``later_f (x:num) = x``),
         ("later_g_def", ``later_g (x:num) = x``),
         ("later_h_def", ``later_h (h:num -> num) (y:num) = T``),
         ("later_k_def", ``later_k (x:num) (y:num) = x``),
         ("later_w_def", ``later_w (h:num -> num) = T``)]
    val rule = opaque_rule definitions
    val intro = clasetLib.Intro o rule
    val step = intro `!x y. later_r x y ==> later_r (later_f x) y`
    val assumptions = [``later_r 0 1``, ``later_r 0 0``]
  in
    test {rule = rule, intro = intro, simp = clasetLib.Simp o rule,
          step = step, assumptions = assumptions}
  end

val another_value = `?x. later_r x 0 /\ later_q x`

val _ =
  check
    ("an unsafe rule gives an unknown another value than an assumption did",
     in_new_theory "ruleAfterAssumptionFixture"
       (after_an_assumption
          (fn {intro, step, assumptions, ...} =>
             let
               val value = intro `later_q (later_f (later_f 0))`
             in
               List.all
                 (depth_searches_close
                    (assumptions, Parse.Term another_value))
                 [[step, value], [value, step]]
             end)))

(* The conjunct gets its step only at that value. *)
val _ =
  let
    fun closes (name, make_rules, extra, conclusion) =
      check
        ("FASTFORCE gives an unknown another value where " ^ name,
         in_new_theory "ruleAfterAssumptionFixture"
           (after_an_assumption
              (fn args as {step, assumptions, ...} =>
                 closes_within 10
                   (clasimpLib.FASTFORCE_TAC (step :: make_rules args))
                   (map Parse.Term extra @ assumptions,
                    Parse.Term conclusion))))
  in
    List.app closes
      [("a rewrite closes the other goal",
        fn {simp, ...} => [simp `later_q (later_f 0)`], [],
        another_value),
       ("a rewrite closes the other goal two uses on",
        fn {simp, ...} => [simp `later_q (later_f (later_f 0))`], [],
        another_value),
       ("a rewrite leads to an assumption",
        fn {simp, ...} => [simp `later_f (later_f 0) = later_c`],
        [`later_q later_c`],
        another_value),
       ("a rewrite applies below a function",
        fn {simp, ...} => [simp `later_g (later_f (later_f 0)) = later_c`],
        [`later_q later_c`],
        `?x. later_r x 0 /\ later_q (later_g x)`),
       ("the other goal is an equation",
        fn {simp, ...} => [simp `later_f (later_f 0) = later_c`], [],
        `?x. later_r x 0 /\ (x = later_c)`),
       ("a third goal gives the other its unknown",
        fn {intro, ...} =>
          [intro `later_p (later_f (later_f 0)) later_c`,
           intro `later_q later_c`], [],
        `?x z. later_r x 0 /\ later_p x z /\ later_q z`)]
  end

(* The rule leaves the unknown open, and its premises give it the value.
   Each goal's first assumption about [later_r] is of no use.  The second
   goal needs its rule twice after that closing, the third has two
   unknowns. *)
val _ =
  let
    fun closes (name, rule, assumptions, conclusion) =
      check
        ("a rule that leaves an unknown open is used after an assumption: " ^
         name,
         in_new_theory "ruleAfterAssumptionFixture"
           (after_an_assumption
              (fn {intro, ...} =>
                 let val (useless, useful) = (hd assumptions, tl assumptions)
                 in
                   List.all
                     (fn assumptions =>
                        depth_searches_close
                          (map Parse.Term assumptions, Parse.Term conclusion)
                          [intro rule])
                     [useless :: useful, useful @ [useless]]
                 end)))
  in
    List.app closes
      [("a premise binds it", `!y. later_q y ==> later_r 0 y`,
        [`later_r 0 a`, `later_q b`, `(s:num -> bool) b`],
        `?x. later_r 0 x /\ s x`),
       ("transitivity",
        `!x y z. later_r x y ==> later_r y z ==> later_r x z`,
        [`later_r 0 a`, `later_r 0 b`, `later_r b c`, `later_r c d`,
         `(s:num -> bool) d`],
        `?x. later_r 0 x /\ s x`),
       ("two unknowns", `!x y. later_p x y ==> later_r x y`,
        [`later_r a b`, `later_p c d`, `(s:num -> bool) c`,
         `(t:num -> bool) d`],
        `?x y. later_r x y /\ s x /\ t y`)]
  end

(* The open goal gets its step only at that value.  Before, the unifier
   meets nothing with its unknown applied to a term, or below a binder:
   [?h 1] is no application of [later_f]. *)
val _ =
  let
    val outer = `!h y. later_h h y ==> later_h (\z. later_f (h z)) y`
    val inner = `!h y. later_h h y ==> later_h (\z. h (later_f z)) y`
    fun closes (name, rules, assumptions, conclusion) =
      check
        ("an unknown gets another value for " ^ name,
         in_new_theory "ruleAfterAssumptionFixture"
           (after_an_assumption
              (fn {intro, ...} =>
                 depth_searches_close
                   (map Parse.Term assumptions, Parse.Term conclusion)
                   (map intro rules))))
    val identity = `later_h (\z. z) 0`
  in
    List.app closes
      [("its application in an assumption", [outer],
        [identity, `later_q (later_f 1)`],
        `?h. later_h h 0 /\ later_q (h 1)`),
       ("its application below a function", [outer],
        [identity, `later_q (later_g (later_f 1))`],
        `?h. later_h h 0 /\ later_q (later_g (h 1))`),
       ("its application in a rule", [outer, `later_q (later_f (later_f 1))`],
        [identity], `?h. later_h h 0 /\ later_q (h 1)`),
       ("its application in an equation", [outer], [identity],
        `?h. later_h h 0 /\ (h 1 = later_f (later_f 1))`),
       ("its application in a membership", [outer],
        [identity, `later_f 1 IN (s:num -> bool)`],
        `?h. later_h h 0 /\ h 1 IN s`),
       ("its application below a binder", [outer],
        [identity, `later_w (\x:num. later_f 1)`],
        `?h. later_h h 0 /\ later_w (\x:num. h 1)`),
       ("a function that applies it below a binder", [inner],
        [identity, `later_w (\x. later_f (later_f x))`],
        `?h. later_h h 0 /\ later_w h`)]
  end

(* Here the rule's own unknown is applied: [?h ?x] meets [later_k 0 1] once
   [?x] is the parameter. *)
val _ =
  check
    ("an unknown gets another value for a rule that applies its own unknown",
     in_new_theory "ruleAfterAssumptionFixture"
       (after_an_assumption
          (fn {intro, ...} =>
             let
               val rules =
                 map intro
                   [`!x. later_q x ==> later_r x 0`, `!h x. later_p x (h x)`]
             in
               List.all
                 (fn tactic =>
                    closes_within 10 (tactic rules)
                      ([``later_r 0 0``],
                       ``!e. later_q e ==>
                             ?x. later_r x 0 /\ later_p x (later_k 0 1)``))
                 [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
             end)))

(* A simplifier wrapper closes the other goal only at a later value. *)
val _ =
  check
    ("an unknown gets another value for a safe or an unsafe wrapper",
     in_new_theory "ruleAfterAssumptionFixture"
       (after_an_assumption
          (fn {rule, assumptions, ...} =>
             let
               val step = rule `!x y. later_r x y ==> later_r (later_f x) y`
               val ss =
                 simpLib.++
                   (boolSimps.bool_ss,
                    simpLib.rewrites [rule `later_f (later_f 0) = later_c`])
               val cs =
                 clasetLib.add_rules
                   {kind = clasetRules.Intro, safe = false, prio = NONE}
                   [("later_step", step)] (clasetLib.the_claset ())
             in
               List.all
                 (fn add_wrapper =>
                    closes_within 10
                      (NTactical.DETERM
                         (classicalLib.CS_FAST_TAC (add_wrapper ss [] cs)))
                      (``later_q later_c`` :: assumptions,
                       Parse.Term another_value))
                 [clasimpLib.add_safe_simp_wrapper,
                  clasimpLib.add_simp_wrapper]
             end)))

(* No rule for [later_q] fits a value the rule for [later_r] gives, and
   that rule would go on giving values without end.  FASTFORCE ends once
   its work budget is spent, which takes over a minute a call under
   Moscow ML, so it is run under Poly/ML only.  A call makes at most 80000
   inferences, as the fair search goes on with a second account of
   normalizations; the time limit is only there to stop one without
   end. *)
val ending_tactics =
  if Systeml.ML_SYSNAME = "mosml" then [classicalLib.FAST_TAC]
  else [classicalLib.FAST_TAC, clasimpLib.FASTFORCE_TAC]

val _ =
  check
    ("FAST and FASTFORCE end where no value can close the other goal",
     in_new_theory "ruleAfterAssumptionFixture"
       (after_an_assumption
          (fn {intro, step, assumptions, ...} =>
             let
               fun ends rules =
                 List.all
                   (fn tactic =>
                      let
                        val (ended, cost) =
                          metered
                            (fn () =>
                               terminates_within 120 (tactic rules)
                                 (assumptions, Parse.Term another_value))
                      in
                        ended andalso cost < 200000
                      end)
                   ending_tactics
             in
               List.all ends [[step], [step, intro `later_q 1`]]
             end)))

(* The simplification of this goal never ends, and each reading comes to it
   by the same steps.  The first spends its normalizations there; the later
   ones have a quarter of theirs for it.  With all of them the call made
   118000 inferences.  It makes 74000. *)
val _ =
  check
    ("SLOWSIMP_TAC gives an endless simplification less the second time",
     in_new_theory "swappingFixture"
       (fn () =>
          let
            val left =
              new_definition ("swap_f_def", ``swap_f (n:num) = n``)
            val right =
              new_definition ("swap_g_def", ``swap_g (n:num) = n``)
            fun swap statement =
              Tactical.prove (statement, Rewrite.REWRITE_TAC [left, right])
            val swaps =
              [swap ``!n. swap_f n = swap_g n``,
               swap ``!n. swap_g n = swap_f n``]
          in
            inferences (clasimpLib.SLOWSIMP_TAC swaps)
              ([], ``swap_f a = b``) < 90000
          end))

(* Two parts of the conclusion wait for the value that settles another
   goal.  FASTFORCE_TAC and SLOWSIMP_TAC look for such a proof early: when
   they waited until the search without such steps had done eight times as
   much, they made 4500 and 2900 inferences.  They make 1400. *)
val _ =
  let
    val goal =
      ([``!A (x:num). x IN A ==> (stuck_f A = (stuck_g x : num))``,
        ``!A (x:num). x IN A ==> (stuck_d A = (stuck_e x : num))``,
        ``(stuck_r : num -> num -> bool) (stuck_g (y:num)) (stuck_e y)``,
        ``(y:num) IN B``],
       ``(stuck_r : num -> num -> bool) (stuck_f (B : num -> bool))
           (stuck_d B)``)
    fun early (name, tactic) =
      check
        (name ^ " rewrites two parts with assumptions early",
         fn () =>
           valid_closes tactic goal andalso inferences tactic goal < 2100)
  in
    List.app early
      [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC []),
       ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC [])]
  end

(* The search is through after a few steps, as no rule is about [p].  The
   search among the values that the rules give without end stops soon after
   it: with an allowance that did not depend on the first search it made
   270000 inferences.  It makes 6600. *)
val _ =
  check
    ("FASTFORCE_TAC and SLOWSIMP_TAC fail soon where no rule helps",
     in_new_theory "detourAllowanceFixture"
       (fn () =>
         let
           val definitions =
             [new_definition ("counted_def", ``counted (n:num) = T``)]
           val rules =
             map (clasetLib.Intro o opaque_rule definitions)
               [`counted 0`, `!n. counted n ==> counted (SUC n)`]
           val goal = ([], ``?x. (p : num -> bool) x /\ counted x``)
         in
           List.all
             (fn tactic =>
                tactic_fails (tactic rules) goal andalso
                inferences (tactic rules) goal < 20000)
             [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]
         end))

(* The second of BESTSIMP_TAC's two searches reads every goal of a state,
   and its share of the work counts them.  When it counted states, it did
   thirty times its share here, and the proof took 435000 inferences.  It
   takes 293000. *)
val _ =
  check
    ("BESTSIMP_TAC proves thirty goals without reading them all each time",
     in_new_theory "bestsimpManyGoalsFixture"
       (fn () =>
         let
           val definitions =
             map new_definition
               [("many_le_def", ``many_le (x:num) (y:num) = T``),
                ("many_p_def", ``many_p (x:num) = T``),
                ("many_q_def", ``many_q (x:num) = T``)]
           val rule =
             opaque_rule definitions
               `!x y. many_le x y ==> many_p y ==> many_q x`
           val variables =
             List.tabulate
               (30,
                fn n =>
                  (mk_var ("x" ^ Int.toString n, ``:num``),
                   mk_var ("y" ^ Int.toString n, ``:num``)))
           val goal =
             (List.concat
                (map (fn (x, y) => [``many_p ^y``, ``many_le ^x ^y``])
                   variables),
              boolSyntax.list_mk_conj
                (map (fn (x, _) => ``many_q ^x``) variables))
           val (proved, cost) =
             metered
               (fn () =>
                  valid_closes
                    (clasimpLib.BESTSIMP_TAC [clasetLib.Intro rule]) goal)
         in
           proved andalso cost < 360000
         end))

(* The search looks now and then whether a goal of its state can get no
   step, and simplifies every goal for that.  With 90 goals such looks took
   the call from 1.0 to 1.6 million inferences while they came after a
   number of steps that did not depend on the goals. *)
val _ =
  check
    ("FASTFORCE_TAC proves ninety goals without trying them all each time",
     in_new_theory "fastforceManyGoalsFixture"
       (fn () =>
         let
           val definitions =
             map new_definition
               [("ninety_p_def", ``ninety_p (x:num) = T``),
                ("ninety_q_def", ``ninety_q (x:num) = T``)]
           val rule =
             opaque_rule definitions `!x. ninety_p x ==> ninety_q x`
           val variables =
             List.tabulate
               (90, fn n => mk_var ("x" ^ Int.toString n, ``:num``))
           val goal =
             (map (fn x => ``ninety_p ^x``) variables,
              boolSyntax.list_mk_conj
                (map (fn x => ``ninety_q ^x``) variables))
           val (proved, cost) =
             metered
               (fn () =>
                  valid_closes
                    (clasimpLib.FASTFORCE_TAC [clasetLib.Intro rule]) goal)
         in
           proved andalso cost < 1300000
         end))

(* The second reading of the cited implication gives a safe rule the
   premise that it replaces at every step.  In the third, the simplifier
   and the safe rule undo each other's steps.  The last two do not end in
   the safe steps before the search: the first of them before the goal is
   simplified, the other after.  FORCE_TAC's budget must end them all. *)
fun force_ends_safe_steps () =
  let
    val definitions =
      map new_definition
        [("again_p_def", ``again_p (x:num) = T``),
         ("again_q_def", ``again_q (x:num) = T``),
         ("again_r_def", ``again_r (x:num) = T``),
         ("again_s_def", ``again_s (x:num) = T``)]
    val rule = opaque_rule definitions
    fun ends goal facts =
      let
        val budget =
          searchBudget.create
            {candidates = SOME 5000, applications = SOME 500,
             normalization = SOME 5000}
        fun force goal ctxt =
          clasimpLib.FORCE_TAC_BUDGETED budget facts goal ctxt
          handle searchBudget.LimitReached _ =>
            raise mk_HOL_ERR "selftest" "force" "budget spent"
      in
        terminates_within
          (if Systeml.ML_SYSNAME = "mosml" then 120 else 20)
          force ([], Parse.Term goal)
      end
    val implication = rule `!x. again_p x ==> again_q x`
    val grow_fact = reversible_dest
      (directions (rule `!x. again_q x <=> again_q (SUC x)`))
    val grow_goal = reversible_intro
      (directions (rule `!x. again_p (SUC x) <=> again_p x`))
  in
    ends `(?v. again_r v) /\ again_r 0` (implication :: grow_fact) andalso
    ends `again_q 0 /\ ?v. again_r v` (implication :: grow_goal) andalso
    (* The rewrite gives the converse: Q implies R ==> Q. *)
    ends `again_r 0 /\ ?v. again_q v /\ again_s v`
      [clasetLib.SIntro (rule `!x. again_p x ==> again_q x`),
       clasetLib.Simp (rule `!x. again_p x <=> (again_r x ==> again_q x)`)]
    andalso
    ends `again_q 0 ==> again_r 0` grow_fact andalso
    ends `again_s 0`
      (grow_goal @ [clasetLib.Simp (rule `!x. again_s x <=> again_p x`)])
  end

val _ =
  check
    ("FORCE_TAC ends where safe steps do not",
     in_new_theory "safeAgainFixture" force_ends_safe_steps)

(* A rule that states its own goal again is of no use, and a search that
   applied it would not end.  One about a given number is of use: it gives
   an unknown that number, at which the simplifier closes the goal. *)
fun restating_rules () =
  let
    val definitions =
      map new_definition
        [("restate_p_def", ``restate_p (x:num) = T``),
         ("restate_q_def", ``restate_q (x:num) = T``),
         ("restate_r_def", ``restate_r (x:num) = T``)]
    val rule = opaque_rule definitions
    val link = rule `!x. restate_p x ==> restate_q x`
    val restating =
      [clasetLib.SDest (rule `!x. restate_p x ==> restate_p x`),
       clasetLib.SElim (rule `!x r. restate_p x ==> (restate_p x ==> r) ==> r`),
       clasetLib.SIntro (rule `!x. restate_q x ==> restate_q x`),
       clasetLib.SIntro
         (rule `!x. restate_r x ==> restate_q x ==> restate_q x`),
       clasetLib.Dest (rule `!x. restate_q x ==> restate_r x`),
       clasetLib.Dest (rule `!x. restate_p x ==> restate_p x`),
       clasetLib.Intro (rule `!x. restate_q x ==> restate_q x`),
       clasetLib.SDest (rule `!p. p ==> p`),
       clasetLib.Intro (rule `!p. p ==> p`)]
    val simp_searches =
      [clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC,
       clasimpLib.SLOWSIMP_TAC, clasimpLib.BESTSIMP_TAC]
    val searches =
      [classicalLib.FAST_TAC, classicalLib.SLOW_TAC, classicalLib.BEST_TAC,
       tableauLib.BLAST_TAC, clasimpLib.AUTO_TAC] @ simp_searches
    val others =
      [classicalLib.SAFE_TAC, classicalLib.CLARIFY_TAC,
       clasimpLib.CLARSIMP_TAC]
    val open_goal = ([``restate_p 0``], ``restate_r 0``)
    val given =
      [clasetLib.Intro (rule `restate_r 3 ==> restate_r 3`),
       clasetLib.Simp (rule `restate_r 3 <=> T`)]
  in
    List.all
      (fn facts =>
        List.all
          (fn tactic =>
            closes_within 10 (tactic facts)
              ([``restate_p 0``], ``restate_q 0``))
          searches)
      [link :: restating, restating @ [link]] andalso
    List.all
      (fn tactic => terminates_within 10 (tactic restating) open_goal)
      (searches @ others) andalso
    List.all
      (fn tactic =>
        closes_within 10 (tactic given) ([], ``?x. restate_r x``))
      simp_searches
  end

val _ =
  check
    ("a rule that restates its goal is passed over unless it gives a value",
     in_new_theory "restatingRulesFixture" restating_rules)

(* A view keeps the fact that the middle rule gives in the form that the
   simpset gives the last rule's premise.  The claset has that rule with
   its two inequalities conjoined, which the premise does not meet. *)
fun nested_premises () =
  let
    val definitions =
      map new_definition
        [("nested_w_def", ``nested_w (x:num) = T``),
         ("nested_v_def", ``nested_v (x:num) = T``),
         ("nested_c_def", ``nested_c (x:num) = T``),
         ("nested_d_def", ``nested_d (x:num) = T``),
         ("nested_e_def", ``nested_e (x:num) = T``),
         ("nested_n_def", ``nested_n (x:num) = T``),
         ("nested_k_def", ``nested_k (x:num) = T``)]
    val rule = opaque_rule definitions
    val unfolded =
      clasetLib.Simp
        (rule `!x. nested_d x <=>
                   !y. x <= y /\ y <= x ==> nested_c y`)
    val both =
      clasetLib.Simp (rule `!x. nested_n x <=> nested_w x /\ nested_e x`)
    fun rules destruct = List.concat (map (destruct o directions o rule)
      [`!x. nested_w x <=> nested_v x`,
       `!x. nested_v x <=> !y. x <= y /\ y <= x ==> nested_c y`,
       `!x. nested_d x <=> nested_k x`])
    fun ordinary (forward, _) = [clasetLib.Dest forward]
    val goal = ``nested_k 0``
    val calls =
      [(clasimpLib.CLARSIMP_TAC, reversible_dest, ``nested_w 0``),
       (clasimpLib.AUTO_TAC, reversible_dest, ``nested_w 0``),
       (clasimpLib.AUTO_TAC, ordinary, ``nested_n 0``),
       (clasimpLib.FASTFORCE_TAC, reversible_dest, ``nested_n 0``),
       (clasimpLib.FASTFORCE_TAC, ordinary, ``nested_n 0``)]
  in
    List.all
      (fn (tactic, destruct, fact) =>
        closes_within 10 (tactic (unfolded :: both :: rules destruct))
          ([fact], goal))
      calls
  end

val _ =
  check
    ("a claset rule is used with a premise below its conclusion curried",
     in_new_theory "nestedPremisesFixture" nested_premises)

(* What a safe step costs is the size of its goal, not how much larger the
   goal is than it was.  A rule opens one small assumption into seventy
   parts, and another then takes 300 steps at one of them: FORCE_TAC spent
   its budget on that as if the goal were large. *)
fun force_opens_small_goal () =
  let
    val definitions =
      map new_definition
        [("opened_e_def", ``opened_e (x:num) = T``),
         ("opened_w_def", ``opened_w (n:num) (x:num) = T``),
         ("opened_c_def", ``opened_c (x:num) = T``),
         ("opened_d_def", ``opened_d = T``),
         ("opened_s_def", ``opened_s (x:num) = x``)]
    val rule = opaque_rule definitions
    val x = ``x:num``
    fun part i =
      Term.list_mk_comb (``opened_w``, [numSyntax.term_of_int i, x])
    val counted =
      Term.mk_comb
        (``opened_c``,
         Lib.funpow 300 (fn tm => Term.mk_comb (``opened_s``, tm)) x)
    val parts = counted :: List.tabulate (70, part)
    val opening =
      boolSyntax.mk_forall
        (x, boolSyntax.mk_eq (``opened_e x``, boolSyntax.list_mk_conj parts))
    val step = rule `!x. opened_c (opened_s x) <=> opened_c x`
  in
    closes
      (clasimpLib.FORCE_TAC
         (reversible_dest (directions (rule [ANTIQUOTE opening])) @
          reversible_dest (directions step) @
          [clasetLib.Intro (rule `!x. opened_w 69 x ==> opened_d`)]))
      ([``opened_e 4``], ``opened_d``)
  end

val _ =
  check
    ("FORCE_TAC proves a small goal that a safe rule opens into many parts",
     in_new_theory "smallOpenedFixture" force_opens_small_goal)

(* These tactics take the safe steps before they search, so that what a
   universal in the goal became is all that the search is given.  A tactic
   called by a claset's wrapper is given the same. *)
fun applies_closed_rules () =
  let
    val definitions =
      map new_definition
        [("closed_a_def", ``closed_a (x:num) = T``),
         ("closed_d_def", ``closed_d (x:num) = T``),
         ("closed_r_def", ``closed_r (x:num) (y:num) = T``),
         ("closed_c_def", ``closed_c = T``),
         ("closed_o_def", ``closed_o = T``)]
    val rule = opaque_rule definitions
    val fact = ``closed_a c``
    val tactics =
      [clasimpLib.AUTO_TAC, clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC,
       clasimpLib.SLOWSIMP_TAC, clasimpLib.BESTSIMP_TAC]
    val one = directions (rule `!z. closed_a z <=> !w. closed_d w`)
    val two = directions (rule `!z. closed_a z <=> !w v. closed_r w v`)
    val declared = add_sintros [("one", #1 one)]
      (add_dests [("converse", #2 one)] clasetLib.empty_cs)
    fun in_wrapper tactic goal =
      let
        fun wrapper base =
          NTactical.NORELSE
            (NTactical.LIFT (tactic declared boolSimps.bool_ss), base)
        val cs =
          clasetLib.add_unsafe_wrapper ("closed", wrapper) clasetLib.empty_cs
      in
        clasetLib.with_claset cs
          (closes_within 10 (classicalLib.FAST_TAC [])) goal
      end
    fun applied tactic =
      List.all
        (fn (th, goal) =>
          List.all
            (fn facts => closes_within 10 (tactic facts) goal)
            [[clasetLib.Intro (#1 th)], reversible_intro th])
        [(one, ([fact], ``!w. closed_d w``)),
         (one, ([fact], ``(!w. closed_d w) \/ closed_o``)),
         (two, ([fact], ``!w v. closed_r w v``))]
    (* The ordinary introduction proves the universal directly.  Its
       safe alternative has no independent proof of the premise. *)
    fun takes_back tactic =
      closes_within 10
        (tactic
           (reversible_intro (directions (rule `closed_c <=> !w. closed_d w`))
            @ [clasetLib.Intro (rule `!x. closed_d x`)]))
        ([], ``!w. closed_d w``)
  in
    List.all applied tactics andalso List.all takes_back tactics andalso
    List.all (fn tactic => in_wrapper tactic ([fact], ``!w. closed_d w``))
      [clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}, clasimpLib.CS_FORCE_TAC,
       clasimpLib.CS_FASTFORCE_TAC, clasimpLib.CS_SLOWSIMP_TAC,
       clasimpLib.CS_BESTSIMP_TAC]
  end

val _ =
  check
    ("a rule that concludes a universal applies after the safe steps",
     in_new_theory "closedRulesFixture" applies_closed_rules)

(* The rule needs what the second step gives, and the third begins a chain
   without end, on which the search spent its simplifications. *)
fun applies_closed_rule_beside_loop () =
  let
    val definitions =
      map new_definition
        [("beside_first_def", ``beside_first = T``),
         ("beside_idle_def", ``beside_idle = T``),
         ("beside_need_def", ``beside_need = T``),
         ("beside_loop_def", ``beside_loop (n:num) = T``),
         ("beside_d_def", ``beside_d (x:num) = T``)]
    val rule = opaque_rule definitions
    val steps =
      map (clasetLib.Dest o rule)
        [`beside_first ==> beside_idle`, `beside_first ==> beside_need`,
         `beside_first ==> beside_loop 0`,
         `!n. beside_loop n ==> beside_loop (SUC n)`]
    val need = directions (rule `beside_need <=> !w. beside_d w`)
  in
    List.all
      (fn tactic =>
        List.all
          (fn facts =>
            closes_within 10 (tactic (steps @ facts))
              ([``beside_first``], ``!w. beside_d w``))
          [[clasetLib.Intro (#1 need)], reversible_intro need])
      [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]
  end

val _ =
  check
    ("a rule that concludes a universal applies beside a chain without end",
     in_new_theory "besideLoopFixture" applies_closed_rule_beside_loop)

(* A cited fact is read as a rule first, and as an assumption where that
   fails.  Only the assumption proves the first goal: the fact's premise is
   an implication, which the rule for [turns_q] proves.  Transitivity as an
   introduction rule goes on for ever, so the search of the first reading
   does not end, and the second had no turn.  The second goal is proved in
   the first reading, but only by the fair search that begins once the
   depth-first one has spent its bound: the other readings must not have
   their turn before that. *)
fun searches_take_turns () =
  let
    val definitions =
      map new_definition
        [("turns_p_def", ``turns_p (x:num) = T``),
         ("turns_q_def", ``turns_q (x:num) = T``),
         ("turns_r_def", ``turns_r (x:num) (y:num) = T``)]
    val rule = opaque_rule definitions
    val transitive =
      rule `!x y z. turns_r x y ==> turns_r y z ==> turns_r x z`
    val limit = if Systeml.ML_SYSNAME = "mosml" then 120 else 20
    fun close tactics facts goal =
      List.all (fn tactic => closes_within limit (tactic facts) goal) tactics
    val depth_first = [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]
  in
    close (clasimpLib.BESTSIMP_TAC :: depth_first)
      [rule `(!x. turns_p x ==> turns_q x) ==> turns_r 1 0`,
       clasetLib.Intro (rule `!x. turns_p x ==> turns_q x`),
       clasetLib.Intro transitive]
      ([], ``turns_r 1 0``) andalso
    close depth_first [transitive]
      ([``turns_r a b``, ``turns_r b c``, ``turns_q c``, ``turns_r a d``],
       ``?x. turns_r a x /\ turns_q x``)
  end

val _ =
  check
    ("a reading whose search does not end leaves the others their turn",
     in_new_theory "searchTurnsFixture" searches_take_turns)

(* Safe steps may go on for ever: the first rule restates the goal the fact
   leaves, the second gives its unknown a larger value at every step.  The
   goal stays as small as it was, so the steps spend the call's budget by
   what they make.  The time limit is for calls that never end: these need
   a few seconds. *)
fun searches_end_safe_steps () =
  let
    val definitions =
      map new_definition
        [("unending_g_def", ``unending_g (x:'a) = T``),
         ("unending_s_def", ``unending_s (x:'a) = x``),
         ("unending_c_def", ``unending_c = T``)]
    val rule = opaque_rule definitions
    val fact = rule `!x:'a. unending_g x ==> unending_c`
    val limit = if Systeml.ML_SYSNAME = "mosml" then 600 else 60
  in
    List.all
      (fn unending =>
        List.all
          (fn tactic =>
            terminates_within limit
              (tactic (reversible_intro (directions (rule unending)) @ [fact]))
              ([], ``unending_c``))
          [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC,
           clasimpLib.BESTSIMP_TAC])
      [`!x:'a. unending_g (unending_s x) <=> unending_g (unending_s x)`,
       `!x:'a. unending_g x <=> unending_g (unending_s x)`]
  end

val _ =
  check
    ("a search ends where its safe steps do not",
     in_new_theory "unendingSafeFixture" searches_end_safe_steps)

(* Each step works on one conjunct, and what lies beside it costs it
   nothing.  Counted with all the conjuncts at every step, the work of the
   search went far past what a call may spend. *)
fun search_with_many_conjuncts () =
  let
    val definitions =
      map new_definition
        [("conjuncts_p_def", ``conjuncts_p (x:num) = T``),
         ("conjuncts_q_def", ``conjuncts_q (x:num) = T``),
         ("conjuncts_s_def", ``conjuncts_s (x:num) = x``)]
    val rule = opaque_rule definitions
    fun argument i =
      Lib.funpow 40 (fn tm => Term.mk_comb (``conjuncts_s``, tm))
        (Term.mk_var ("x" ^ Int.toString i, numSyntax.num))
    val arguments = List.tabulate (25, argument)
    val goal =
      (map (fn x => Term.mk_comb (``conjuncts_p``, x)) arguments,
       boolSyntax.list_mk_conj
         (map (fn x => Term.mk_comb (``conjuncts_q``, x)) arguments))
  in
    List.all
      (fn tactic =>
        closes
          (tactic
             [clasetLib.Intro (rule `!x. conjuncts_p x ==> conjuncts_q x`)])
          goal)
      [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC,
       clasimpLib.BESTSIMP_TAC]
  end

val _ =
  check
    ("a search proves many conjuncts from as many assumptions",
     in_new_theory "manyConjunctsFixture" search_with_many_conjuncts)

(* The first reading proves the goal, but not before the others have had
   their turns.  Until then these repeat its steps: the view of the cited
   fact is a rule that no goal here meets.  What they simplify over again
   took the call past its budget. *)
fun repeating_readings () =
  let
    val definitions =
      map new_definition
        [("repeated_p_def", ``repeated_p (x:num) = T``),
         ("repeated_q_def", ``repeated_q (x:num) = T``),
         ("repeated_r_def", ``repeated_r (x:num) = T``),
         ("repeated_t_def", ``repeated_t (x:num) = T``),
         ("repeated_s_def", ``repeated_s (x:num) = x``)]
    val rule = opaque_rule definitions
    fun argument i =
      Lib.funpow 20 (fn tm => Term.mk_comb (``repeated_s``, tm))
        (Term.mk_var ("x" ^ Int.toString i, numSyntax.num))
    val arguments = List.tabulate (14, argument)
  in
    List.all
      (fn tactic =>
        closes
          (tactic
             [clasetLib.Elim
                (rule `!x c. repeated_p x ==> (repeated_q x ==> c) ==> c`),
              rule `!x. repeated_r (x + 0) ==> repeated_t x`])
          (map (fn x => Term.mk_comb (``repeated_p``, x)) arguments,
           boolSyntax.list_mk_conj
             (map (fn x => Term.mk_comb (``repeated_q``, x)) arguments)))
      [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]
  end

val _ =
  check
    ("a reading that repeats another's steps does not use up the budget",
     in_new_theory "repeatingReadingsFixture" repeating_readings)

(* The first reading's depth-first search proves the goals, but each of its
   steps simplifies the large assumptions, so it needs most of the call's
   normalizations.  The other readings simplify them too, and so does the
   fair search that begins beside it, at states it has left.  The second
   goal has these assumptions only after its first step, and needs more
   work.  In the third the assumption is larger, so that the depth-first
   search spends its normalizations before it has a proof, and the fair
   search finds one with those that the others have left.  With the rule
   for [large_r] there are more readings, and they spend these too: the
   call fails. *)
fun large_assumptions () =
  let
    val definitions =
      map new_definition
        [("large_p_def", ``large_p (x:num) = T``),
         ("large_q_def", ``large_q (x:num) = T``),
         ("large_s_def", ``large_s (x:num) = x``),
         ("large_g_def", ``large_g (x:num) = T``),
         ("large_h_def", ``large_h (x:num) = T``),
         ("large_r_def", ``large_r (x:num) = T``),
         ("large_t_def", ``large_t (x:num) = T``),
         ("large_zero_def", ``large_zero = 0``),
         ("large_next_def", ``large_next (n:num) = n``),
         ("large_left_def", ``large_left (x:num) = x``),
         ("large_right_def", ``large_right (x:num) = x``),
         ("large_tree_def", ``large_tree (n:num) (x:num) = T``)]
    val rule = opaque_rule definitions
    val facts =
      [clasetLib.Elim
         (rule `!x c. large_p x ==>
                      (large_q (large_s (large_s (large_s (large_s
                         (large_s x))))) ==> c) ==> c`),
       clasetLib.Simp (rule `!x. large_s x = x`),
       clasetLib.Simp (rule `!x. large_tree large_zero x = T`),
       clasetLib.Simp
         (rule `!n x. large_tree (large_next n) x <=>
                      large_tree n (large_left x) /\
                      large_tree n (large_right x)`)]
    fun num name = Term.mk_var (name, numSyntax.num)
    fun numbered name i = num (name ^ Int.toString i)
    (* It takes 2 ** [levels] rewrites to simplify it to T. *)
    fun large levels x =
      let
        val level =
          Lib.funpow levels (fn n => Term.mk_comb (``large_next``, n))
            ``large_zero``
      in
        Term.list_mk_comb (``large_tree``, [level, x])
      end
    fun parts count = List.tabulate (count, numbered "x")
    fun premises count =
      map (fn x => Term.mk_comb (``large_p``, x)) (parts count)
    fun conclusion count =
      boolSyntax.list_mk_conj
        (map (fn x => Term.mk_comb (``large_q``, x)) (parts count) @
         [``large_g w``])
    fun late levels =
      rule
        [ANTIQUOTE
           (boolSyntax.list_mk_forall
              ([num "x", Term.mk_var ("c", Type.bool)],
               boolSyntax.list_mk_imp
                 ([``large_h x``,
                   boolSyntax.list_mk_imp
                     ([large levels (num "h"), ``large_g x``], ``c:bool``)],
                  ``c:bool``)))]
    (* [facts] with that rule after the one for the parts. *)
    fun with_late levels =
      hd facts :: clasetLib.Elim (late levels) :: tl facts
  in
    closes (clasimpLib.FASTFORCE_TAC facts)
      (List.tabulate (2, large 6 o numbered "h") @
       ``large_g (large_s w)`` :: premises 14, conclusion 14) andalso
    closes (clasimpLib.FASTFORCE_TAC (with_late 6))
      (``large_h w`` :: premises 24, conclusion 24) andalso
    closes (clasimpLib.FASTFORCE_TAC (with_late 9))
      (``large_h w`` :: premises 6, conclusion 6) andalso
    (case outcome
            (clasimpLib.FASTFORCE_TAC
               (rule `!x. large_r (x + 0) ==> large_t x` ::
                with_late 9))
            (``large_h w`` :: premises 14, conclusion 14) of
         Fails _ => true
       | _ => false)
  end

val _ =
  check
    ("what is tried beside a search takes nothing from its budget",
     in_new_theory "largeAssumptionsFixture" large_assumptions)

(* The simplifier reads the rule for [parting_c] at a variable only in the
   reading with its views.  Up to there the two readings make the same
   steps, and then the first goes on for ever with the last rule.
   BESTSIMP_TAC is not among these: its first turn can take all of the
   call's normalizations, as each of its goals is larger than the last. *)
fun readings_part_later () =
  let
    val definitions =
      map new_definition
        [("parting_p_def", ``parting_p (x:num) = T``),
         ("parting_c_def", ``parting_c (x:num) = T``),
         ("parting_k_def", ``parting_k (x:num) = T``),
         ("parting_s_def", ``parting_s (x:num) = x``)]
    val rule = opaque_rule definitions
    val facts =
      [clasetLib.Simp (rule `!x. parting_c (0 + x) <=> parting_k x`),
       rule `!x. parting_k x`,
       clasetLib.Intro (rule `!x. parting_p x ==> parting_p (parting_s x)`),
       clasetLib.Intro (rule `!x. parting_c x ==> parting_p x`),
       clasetLib.Intro (rule `!x. parting_c (parting_s x) ==> parting_c x`)]
    val goal =
      Term.mk_comb
        (``parting_p``,
         Lib.funpow 10 (fn tm => Term.mk_comb (``parting_s``, tm)) ``v:num``)
    val limit = if Systeml.ML_SYSNAME = "mosml" then 120 else 20
  in
    List.all (fn tactic => closes_within limit (tactic facts) ([], goal))
      [clasimpLib.FASTFORCE_TAC, clasimpLib.SLOWSIMP_TAC]
  end

val _ =
  check
    ("a reading that parts from an endless one only later has its turn",
     in_new_theory "partingReadingsFixture" readings_part_later)

(* A rule for each of [steps] at each level of [path], and an assumption at
   the end of that path.  With [cited] there are rules that do not help. *)
fun maze tactic {cited} steps path =
  let
    fun define (name, tm) = new_definition (name ^ "_def", tm)
    fun constant ty name = Term.mk_const (name, ty)
    val levels = length path
    val places = List.tabulate (levels + 1, fn n => "maze_" ^ Int.toString n)
    val definitions =
      new_definition ("maze_level_def", ``maze_level (n:num) (x:num) = T``) ::
      map (fn name =>
             define (name, ``^(Term.mk_var (name, ``:num -> num``)) x = x``))
        steps @
      map (fn name => define (name, ``^(Term.mk_var (name, ``:num``)) = 0``))
        places @
      map (fn name =>
             define (name, ``^(Term.mk_var (name, ``:num -> bool``)) x = T``))
        ["maze_p", "maze_q"]
    val rule = opaque_rule definitions
    fun at n tm =
      Term.list_mk_comb
        (constant ``:num -> num -> bool`` "maze_level",
         [constant ``:num`` (List.nth (places, n)), tm])
    fun step name tm = Term.mk_comb (constant ``:num -> num`` name, tm)
    val x = ``x:num``
    fun rules n =
      map (fn name =>
             clasetLib.Intro
               (rule
                  [ANTIQUOTE
                     (boolSyntax.mk_forall
                        (x, boolSyntax.mk_imp
                              (at (n + 1) (step name x), at n x)))]))
        steps
    val zero = constant ``:num`` "maze_0"
    val others =
      if cited then
        [rule `!x. maze_p x ==> maze_level maze_0 x`,
         rule `!x. maze_q x /\ maze_p x ==> maze_q (maze_a x)`]
      else []
  in
    closes_within (if Systeml.ML_SYSNAME = "mosml" then 120 else 20)
      (tactic (others @ List.concat (List.tabulate (levels, rules))))
      ([at levels (List.foldl (fn (name, tm) => step name tm) zero path)],
       at 0 zero)
  end

(* The last rule of each level leads to the assumption. *)
val _ =
  check
    ("BESTSIMP_TAC proves a goal among some 3000 small states",
     in_new_theory "manyStatesFixture"
       (fn () =>
          maze clasimpLib.BESTSIMP_TAC {cited = false}
            ["maze_a", "maze_b", "maze_c"]
            (List.tabulate (7, fn _ => "maze_c"))))

(* The fair search finds the proof, when the depth-first search beside it
   has spent the normalizations it has for itself. *)
val _ =
  check
    ("a fair search goes on where the depth-first one has spent its budget",
     in_new_theory "fairSearchFixture"
       (fn () =>
          maze clasimpLib.FASTFORCE_TAC {cited = false} ["maze_a", "maze_b"]
            (List.tabulate
               (11, fn n => if n mod 2 = 0 then "maze_a" else "maze_b"))))

(* The first reading's search has to spend its own normalizations and then
   go on.  The readings with the cited rules cannot find the proof with
   what is left if they have to make all its steps again. *)
val _ =
  check
    ("a search goes on where it has spent its budget",
     in_new_theory "resumedSearchFixture"
       (fn () =>
          maze clasimpLib.BESTSIMP_TAC {cited = true} ["maze_a", "maze_b"]
            (List.tabulate (12, fn _ => "maze_a"))))

(* The first two rules lead from [again_g ?x] back to it, each time about
   a new unknown, which best-first search took for a new state. *)
fun knows_a_state_again () =
  let
    val rule =
      clasetLib.Intro o
      opaque_rule
        (map new_definition
           [("again_g_def", ``again_g (x:num) = T``),
            ("again_r_def", ``again_r (x:num) (y:num) = T``),
            ("again_h_def", ``again_h (x:num) = T``)])
    val limit = if Systeml.ML_SYSNAME = "mosml" then 60 else 10
  in
    closes_within limit
      (clasimpLib.BESTSIMP_TAC
         [rule `!x y. again_r x y ==> again_g x`,
          rule `!x y. again_g y ==> again_r x y`,
          rule `!x. again_h x /\ again_h (SUC x) ==> again_g x`])
      ([``again_h a``, ``again_h (SUC a)``], ``?x. again_g x``)
  end

val _ =
  check
    ("BESTSIMP_TAC knows a state again whose unknowns have other names",
     in_new_theory "stateAgainFixture" knows_a_state_again)

(* Isabelle's simplifier reduces a redex before it goes inside it
   (Raw_Simplifier's subc), so a rule about the argument meets the
   argument where the abstraction's body uses it.  Body first, the
   [iff_bottom_up] rule would read [clasimp_bu_wrap (f k)] while [f] is
   bound, and no rule about [clasimp_bu_step] would meet it again. *)
val _ =
  check
    ("a simp reduces a redex before it rewrites inside the abstraction",
     fn () =>
       with_bottom_up "clasimp_bottom_up_redex"
         (fn () =>
            let
              val ss =
                simpLib.++
                  (clasimpLib.clasimp_ss (),
                   simpLib.rewrites [clasimp_bu_head])
              val goal =
                ([], ``(\f k. ~clasimp_bu_wrap (f k)) clasimp_bu_step m``)
            in
              closes
                (clasimpLib.CS_AUTO_TAC {blast = 4, depth = 2}
                   clasetLib.empty_cs ss) goal andalso
              closes (clasimpLib.CS_CLARSIMP_TAC clasetLib.empty_cs ss) goal
            end))

(* src/HOL/Map.thy:776 @ f7e02b7e, [ran_map_of_zip], proved by [simp add:
   ran_distinct].  A supplied rule whose left-hand side is a set written
   out meets an equation of its type at the function level, and only in
   the simpset's normal form: here [MEM_REVERSE] rewrites inside the
   rule's abstraction as inside the goal's.  AUTO leaves the equation
   whole for the rule's view, where taking it apart member by member
   first left memberships of [clasimp_pairs_with] that no rule reads. *)
val _ =
  check
    ("AUTO meets a supplied set written out at the function level",
     fn () =>
       List.all
         (closes (clasimpLib.AUTO_TAC [clasimp_pairs_with_reverse]))
         [([], ``(\v. ?k. MEM (k,v) (REVERSE (xs : ('a # 'b) list))) =
                 clasimp_pairs_with xs``),
          ([], ``(\v. ?k. MEM (k,v) (xs : ('a # 'b) list)) =
                 clasimp_pairs_with xs``)])

(* Whether an equation is one a supplied rule states a side of is read
   off its sides, not their type: at the type of the goal's sets or at
   another, the same rule leaves an equation it misses to the same steps
   at the same cost. *)
val _ =
  check
    ("a supplied set written out leaves an equation it misses alone",
     fn () =>
       let
         fun at element =
           Thm.INST_TYPE [Type.alpha |-> numSyntax.num, Type.beta |-> element]
             clasimp_pairs_with_reverse
         fun run tactic rule goal =
           let val budget = searchBudget.unbounded ()
           in
             (outcome (tactic budget [rule]) goal, searchBudget.usage budget)
           end
         fun same tactic goal =
           let
             val (met, met_usage) = run tactic (at numSyntax.num) goal
             val (other, other_usage) = run tactic (at Type.bool) goal
           in
             same_outcome (met, other) andalso met_usage = other_usage
           end
       in
         List.all
           (fn goal =>
              same clasimpLib.FORCE_TAC_BUDGETED goal andalso
              same clasimpLib.CLARSIMP_TAC_BUDGETED goal)
           [([], ``(s:num set) INTER t = t INTER s``),
            ([], ``(s:num set) = t /\ Q t ==> Q s``)]
       end)

(* A plain theorem enters the goal as an assumption; the call is still
   one that leaves the caller's goal as it was when it spends the theorem
   and changes nothing else, and fails as the call without it does. *)
val _ =
  check
    ("CLARSIMP fails on a goal it leaves as it was, given a theorem",
     fn () =>
       List.all
         (fn goal =>
            same_outcome
              (outcome (clasimpLib.CLARSIMP_TAC [boolTheory.TRUTH]) goal,
               outcome (clasimpLib.CLARSIMP_TAC []) goal) andalso
            same_outcome
              (outcome (clasimpLib.CLARSIMP_TAC [clasimp_pairs_with_reverse])
                 goal,
               outcome (clasimpLib.CLARSIMP_TAC []) goal))
         [([], ``(s:num set) INTER t = s``),
          ([], ``(f:num -> num) = g``)])

(* A rule whose premise quantifies an unknown, [!x. ?Q x],
   closed by an instance at a constant, at a variable, or with two
   binders.  FORCE's first-best search finds the proofs, which replay
   kernel-checked; Isabelle's force and fast_force prove all three. *)
fun force_rule statement =
  clasetLib.Intro
    (Tactical.prove
       (statement,
        Rewrite.REWRITE_TAC [force_kA_def, force_kB_def, force_kE_def]))

val _ =
  check
    ("FORCE proves through a premise over an unknown",
     fn () =>
       let
         val one = force_rule ``!Q. (!x:num. Q x) ==> force_kA``
         val two = force_rule ``!R. (!x:num y:num. R x y) ==> force_kA``
       in
         List.all
           (fn rules =>
              List.all
                (fn tactic => closes (tactic rules) ([], ``force_kA``))
                [clasimpLib.FORCE_TAC, clasimpLib.FASTFORCE_TAC])
           [[one, force_rule ``force_kB 0``],
            [one, force_rule ``!y. force_kB y``],
            [two, force_rule ``force_kE 0 1``]]
       end)
(* The unknowns [?n] below are made after [x] is introduced, so they may
   come to hold it.  Isabelle lifts them over the parameter, as [?n x],
   and substitutes through them.  The search keeps the equality while
   another goal shares such an unknown, and substitutes where none does,
   and finds the proofs fast, slow and fast_force find in Isabelle2025-2.
   Clarifying the outer universal before search would turn [x] into a
   free variable, so the equality would no longer be kept. Not corpus
   entries; the review of 2026-12-22 found them. *)
fun keeps_admitted_equalities () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "admittedEqualityFixture"
        val _ = new_constant ("hs_kg", ``:num -> num``)
        val _ = new_constant ("hs_kc", ``:num``)
        val r_def =
          boolLib.new_definition
            ("hs_kR_def", ``hs_kR (a:num) b <=> b = hs_kg a``)
        val s_def =
          boolLib.new_definition
            ("hs_kS_def", ``hs_kS (a:num) b <=> b = hs_kg a``)
        val t_def =
          boolLib.new_definition ("hs_kT_def", ``hs_kT (a:num) <=> a = hs_kc``)
        fun proof definition statement =
          Tactical.prove (statement, Rewrite.REWRITE_TAC [definition])
        val r = proof r_def ``!a. hs_kR a (hs_kg a)``
        val s = proof s_def ``!a. hs_kS a (hs_kg a)``
        val rules = map clasetLib.Intro [r, s, proof t_def ``hs_kT hs_kc``]
        fun all_close tactics goals =
          List.all
            (fn tactic =>
               List.all (fn goal => closes (tactic rules) ([], goal)) goals)
            tactics
        val searches = [classicalLib.FAST_TAC, classicalLib.SLOW_TAC]
        val guarded =
          ``!x:num. ?n:num. (x = hs_kc ==> hs_kR x n) /\ hs_kS x n``
        (* The viewed reading can close after a raw miss. An intervening
           search could spend the only rewrite it needs at that point. *)
        fun counted () =
          let
            val _ = new_constant ("hs_kh", ``:num -> num``)
            val i = new_definition ("hs_ki_def", ``hs_ki (a:num) = hs_kh a``)
            val v = new_definition
              ("hs_kV_def", ``hs_kV (a:num) (b:num) = T``)
            val w = new_definition ("hs_kW_def", ``hs_kW (a:num) = T``)
            val y = new_definition ("hs_kY_def", ``hs_kY (a:num) = T``)
            val cs = add_intros
              [("hs_r",r),("hs_v",proof v ``!a. hs_kV a (hs_kg a)``)]
              (clasetLib.the_claset ())
            val ss = simpLib.++ (boolSimps.bool_ss, simpLib.rewrites
              [i,proof y ``!a. hs_kY (hs_ki a)``,
               proof v ``!a. hs_kV a (hs_kg (hs_ki hs_kc))``,
               BoundedRewrites.Once (proof w ``!a. hs_kW (hs_kg a)``)])
          in
            closes (clasimpLib.CS_FASTFORCE_TAC cs ss)
              ([], ``!x. ?n. (x = hs_kh hs_kc ==> hs_kR x n) /\
                             hs_kV x n /\ hs_kW n /\ hs_kY (hs_kh n)``)
          end
        (* The last conjunct needs a rewrite after the witness is known.
           Check the support of the replayed proof as well. *)
        fun mixed () =
          let
            val u_def = new_definition ("hs_kU_def", ``hs_kU (a:num) = T``)
            val rewrite = proof u_def ``!a. hs_kU (hs_kg a)``
            (* Only the binder trial reaches [U (g x)]. It may use the
               rewrite there but must not run a caller conversion. *)
            val called = ref false
            val observe = simpLib.std_conv_ss
              {name="watch_witness",pats=[``hs_kU (hs_kg x)``],
               conv=fn _ => (called := true; raise Conv.UNCHANGED)}
            val base = simpLib.++ (clasimpLib.clasimp_ss (), observe)
            val ss = simpLib.++ (base, simpLib.rewrites [rewrite])
            val support = ``hs_support:bool``
            val cs = add_intros [("hs_r", Drule.ADD_ASSUM support r),
                                 ("hs_s", s)] (clasetLib.the_claset ())
            val goal =
              ``!x. ?n. (hs_kc = x ==> hs_kR x n) /\ hs_kS x n /\ hs_kU n``
          in
            case test_valid (clasimpLib.CS_FASTFORCE_TAC cs ss)
                   ([support], goal) of
                ([], validate) =>
                  let val th = validate []
                  in aconv (concl th) goal andalso
                     Lib.list_eq aconv (hyp th) [support] andalso
                     tactic_fails (clasimpLib.CS_FASTFORCE_TAC cs base)
                       ([support], goal) andalso not (!called) end
              | _ => false
          end
      in
        all_close (clasimpLib.FASTFORCE_TAC :: searches)
          [``?m:num. !x:num. ?n:num. (x = m ==> hs_kR x n) /\ hs_kS x n``,
           ``?m:num. !x:num. ?n:num. hs_kS x n /\ (x = m ==> hs_kR x n)``,
           ``!x:num. ?n:num. x = hs_kc ==> hs_kT x \/ hs_kS n n``]
        andalso
        all_close (clasimpLib.FASTFORCE_TAC :: clasimpLib.SLOWSIMP_TAC ::
                   clasimpLib.BESTSIMP_TAC :: searches) [guarded] andalso
        mixed () andalso counted () andalso
        tactic_fails (clasimpLib.FASTFORCE_TAC
          (clasetLib.Del "clasetSeed$EXISTS_INTRO_THM" :: rules))
          ([], guarded) andalso
        tactic_fails (clasimpLib.FASTFORCE_TAC rules)
          ([], ``?n:num. !x:num. (x = hs_kc ==> hs_kR x n) /\ hs_kS x n``)
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("hyp-subst keeps an equality while a shared unknown admits its \
     \variable",
     keeps_admitted_equalities)

(* A rule about a membership in an abstraction is indexed as written as
   well as unfolded: [?S] instantiated to the rule's set, [cc IN ?S] meets
   [x IN (\y. y = cc)] as a membership.  FORCE_TAC's
   best-first strand meets an unknown applied to a parameter, which allI
   answers with one more parameter at every step; it closes the goal in
   well under a second only because a parameter counts towards a state's
   size, as Isabelle's binder does. *)
fun instantiates_a_set_with_an_abstraction () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "abstractionSetFixture"
        val _ = new_constant ("abs_mem_cc", ``:num``)
        val q_def =
          new_definition
            ("abs_mem_q_def", ``abs_mem_q (x:num) = (x = abs_mem_cc)``)
        val rule =
          Tactical.prove
            (``!x. x IN (\y. y = abs_mem_cc) ==> abs_mem_q x``,
             Tactical.EVERY
               [Rewrite.REWRITE_TAC [boolTheory.IN_DEF, q_def],
                Tactic.BETA_TAC, Rewrite.REWRITE_TAC []])
        val goal =
          ([], ``?S. abs_mem_cc IN S /\ !x. x IN S ==> abs_mem_q x``)
        fun closes_soon tactic =
          autoTestTimeout.apply (Time.fromSeconds 10)
            (fn () => closes (tactic [clasetLib.Dest rule]) goal) ()
          handle autoTestTimeout.TIMEOUT _ => false
      in
        closes_soon clasimpLib.AUTO_TAC andalso
        closes_soon clasimpLib.FORCE_TAC
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("AUTO_TAC and FORCE_TAC instantiate a set with a rule's abstraction",
     instantiates_a_set_with_an_abstraction)

(* A deferred goal in an unknown set, [~(a IN ?S)], meets the swapped
   rule's [~(x IN (\y. B y))] in the tableau as a membership, [?S] taking
   the rule's set, as Isabelle's blast does: auto's tableau stage proves
   the goal. *)
fun instantiates_a_set_by_an_introduction () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "abstractionIntroFixture"
        val _ = new_constant ("abs_intro_q", ``:num -> bool``)
        val r_def =
          new_definition ("abs_intro_r_def", ``abs_intro_r (x:num) = T``)
        val rule =
          Tactical.prove
            (``!x. abs_intro_q x ==>
                   x IN (\y. abs_intro_r y /\ abs_intro_q y)``,
             Tactical.EVERY
               [Rewrite.REWRITE_TAC [boolTheory.IN_DEF, r_def],
                Tactic.BETA_TAC, Rewrite.REWRITE_TAC []])
        val goal =
          ([], ``abs_intro_q a ==>
                 ?S. (a:num) IN S /\ !y. y IN S ==> abs_intro_r y``)
      in
        autoTestTimeout.apply (Time.fromSeconds 10)
          (fn () => closes (clasimpLib.AUTO_TAC [clasetLib.Intro rule]) goal)
          ()
        handle autoTestTimeout.TIMEOUT _ => false
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("AUTO_TAC instantiates a set with an introduction's abstraction",
     instantiates_a_set_by_an_introduction)

(* The rule's first argument gives [h] the identity, and the abstraction
   in the second then contracts to the rule's constant. *)
fun meets_a_contracting_abstraction () =
  let
    val saved = Context.snapshot ()
    fun run () =
      let
        val _ = Theory.new_theory "contractingFixture"
        val _ = new_constant ("contract_p", ``:num -> bool``)
        val rel_def =
          new_definition
            ("contract_rel_def",
             ``contract_rel (h:num -> num) (p:num -> bool) <=> T``)
        val rule =
          Tactical.prove
            (``contract_rel (\z. z) contract_p``,
             Rewrite.REWRITE_TAC [rel_def])
      in
        closes (clasimpLib.AUTO_TAC [clasetLib.Intro rule])
          ([], ``?h. contract_rel h (\z. contract_p (h z))``)
      end
  in
    Portable.finally (fn () => Context.restore saved) run ()
  end

val _ =
  check
    ("AUTO_TAC meets a constant with an abstraction that contracts to it",
     meets_a_contracting_abstraction)

(* The theorem applies to each goal it leaves, so the search ends with its
   budget, and every step adds an open goal that has none.  The two
   budgets end it after 55 and after 171 steps.  The longer search takes
   about 6 times the processor time of three shorter ones, and over 40
   times where each open goal is tried by looking at all of them again. *)
val _ =
  check
    ("FORCE_TAC's step does not look at all goals again for each goal",
     fn () =>
       let
         fun search candidates =
           (test_valid
              (clasimpLib.FORCE_TAC_BUDGETED
                 (searchBudget.create
                    {candidates = SOME candidates, applications = NONE,
                     normalization = NONE}) [FINITE_SURJ])
              ([], ``p ==> (q:bool)``);
            false)
           handle searchBudget.LimitReached _ => true
         fun user_time searches =
           let
             val timer = Timer.startCPUTimer ()
             val ended = List.all search searches
           in
             (ended, Time.toReal (#usr (Timer.checkCPUTimer timer)))
           end
         val _ = search 2000
         val (short_ended, short) = user_time [2000, 2000, 2000]
         val (long_ended, long) = user_time [3500]
       in
         short_ended andalso long_ended andalso long < 17.0 * short
       end)

(* The search gives up where it does with the implication as an
   assumption.  Read as a rewrite too, the implication takes its own
   inserted copy apart in every goal the search visits. *)
val _ =
  check
    ("FASTFORCE_TAC gives up beside an implication of other constants",
     fn () =>
       autoTestTimeout.apply (Time.fromSeconds 10)
         (fn () =>
            (test_valid (clasimpLib.FASTFORCE_TAC [pairwise_SUBSET])
               ([], ``disjoint ((e:num set) INSERT c)``);
             false)
            handle HOL_ERR _ => true) ()
       handle autoTestTimeout.TIMEOUT _ => false)

(* With the implications as assumptions, the safe steps divide the goal
   by each of them.  One goal that stays open rejects that attempt, and
   the others are not split first. *)
val _ =
  check
    ("AUTO_TAC gives up beside sixteen other implications",
     fn () =>
       let
         fun atom name index =
           Term.mk_var (name ^ Int.toString index, Type.bool)
         val implications =
           List.tabulate
             (16, fn index =>
                Thm.ASSUME
                  (boolSyntax.mk_imp (atom "p" index, atom "q" index)))
         val related = ``rel : num -> num -> bool``
         val transitive =
           ASSUME ``!x y z. ^related x y /\ ^related y z ==> ^related x z``
       in
         autoTestTimeout.apply (Time.fromSeconds 10)
           (fn () =>
              (test_valid (clasimpLib.AUTO_TAC (transitive :: implications))
                 ([``^related a b``, ``^related b c``], ``^related c a``);
               false)
              handle HOL_ERR _ => true) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* Closing the first conjunct inside the callback would leave only its
   sibling for THENL, or commit THEN1 before ORELSE can prove both. *)
val _ =
  check
    ("AUTO keeps callback branches unless asked to close",
     in_new_theory "autoCallbackFixture" (fn () =>
       let
         val _ = new_constant ("point", ``:num``)
         val _ = new_constant ("threshold", ``:num``)
         val defs =
           [new_definition ("ok_def", ``ok x = (x <= threshold)``),
            new_definition ("done_def", ``done x = (x <= threshold+1)``)]
         val decide = Tactical.THEN (Rewrite.REWRITE_TAC defs,
                                     numLib.DECIDE_TAC)
         fun rule t = Tactical.prove (t,decide)
         val args = [rule ``ok point ==> done point``,
           clasetLib.Intro (rule ``!x. ok (SUC x) ==> ok x``)]
         val h = ``ok (SUC (SUC (SUC point)))``
         val w = ``done point``
         val pair = ([h], ``^w /\ ^w``)
         val bounds = {blast=2,depth=1}
         val cs = clasetLib.the_claset ()
         val ss = clasimpLib.clasimp_ss ()
         fun process given body =
           clasimpLib.process_clasimp_args body cs ss given
         fun empty t = process [] (fn _ => fn _ => fn _ => t)
         val close = Tactical.THEN (Tactic.MP_TAC (ASSUME h),decide)
         fun cases cs ss _ = Tactical.THENL
           (Tactical.THENL (Tactic.CONJ_TAC,
              [clasimpLib.CS_AUTO_TAC bounds cs ss,Tactical.ALL_TAC]),
            [close,Rewrite.ASM_REWRITE_TAC [],close])
         val auto = clasimpLib.AUTO_DEPTH_TAC bounds args
         val either = Tactical.ORELSE
           (Tactical.THEN1 (Tactic.CONJ_TAC,auto),close)
         val opt = process args (fn cs => fn ss => fn _ =>
           clasimpLib.CS_AUTO_CLOSE_TAC bounds cs ss)
       in
         valid_closes (process args cases) pair andalso
         valid_closes (empty (empty either)) pair andalso
         valid_closes auto ([h],w) andalso valid_closes opt ([h],w) andalso
         ((ignore (opt ([h],``^w /\ F``) (Context.snapshot ())); false)
          handle HOL_ERR _ => true)
       end))

(* As a premise the cited implication splits the goal. After both
   witnesses have been found, the conclusion is available to the first
   link, past the initial tableau depth. *)
val _ =
  check
    ("AUTO_TAC follows introductions from a cited implication's conclusion",
     in_new_theory "introLinksFixture" (fn () =>
       let
         val _ = new_constant ("il_p", ``:num -> bool``)
         val _ = new_constant ("il_q", ``:num -> bool``)
         val link = new_definition
           ("il_r_def", ``il_r (n:num) <=> ($? il_p) /\ ($? il_q)``)
         fun rule tm = Tactical.prove (tm, Rewrite.REWRITE_TAC [link])
         val start = rule ``($? il_p) /\ ($? il_q) ==> il_r 0``
         val num = numSyntax.term_of_int
         fun step i =
           clasetLib.Intro (rule ``il_r ^(num i) ==> il_r ^(num (i + 1))``)
       in
         valid_closes (clasimpLib.AUTO_TAC (start :: List.tabulate (5, step)))
           ([``il_p 3 /\ il_q 4``], ``il_r 5``)
       end))

(* The introductions also lead back from the premise of a citation.
   Alternatives at the first two links give the tableau many orders in
   which to try them. Each disjunct supplies a different last link. *)
val _ =
  check
    ("AUTO_TAC proves a cited premise along different paths",
     in_new_theory "citedPremiseFixture" (fn () =>
       let
         val _ = new_constant ("point", ``:num``)
         val ty = ``:num -> bool``
         val x = ``x:num``
         fun name n = "pointP" ^ Int.toString n
         fun define s = new_definition (s ^ "_def",
           boolSyntax.mk_eq (mk_comb (mk_var (s,ty),x),
                            ``x:num = 0 \/ x = 2``))
         val defs = map define ("pointR" :: List.tabulate (17,name))
         fun prove tm = Tactical.prove (tm, Rewrite.REWRITE_TAC defs)
         fun p n t = mk_comb (mk_const (name n,ty),t)
         fun at n = p n ``point``
         val goal = ``pointR point``
         val rule = prove (boolSyntax.mk_imp (at 0,goal))
         fun link i j = clasetLib.Intro (prove (boolSyntax.mk_forall
           (x, boolSyntax.mk_imp (p i x,p j x))))
         val rules = rule :: List.tabulate (9,fn i => link (i + 1) i)
         val choices = boolSyntax.list_mk_disj (map at [6,7,8,9])
         val zero = Tactical.prove (``pointP5 0``,
           Rewrite.REWRITE_TAC (boolTheory.OR_CLAUSES :: defs))
         val sum = prove ``pointP0 (point + 2) ==> pointR (point + 2)``
         val short = List.take (tl rules,5)
         val first = clasetLib.Intro (prove
           ``!x. pointP1 x /\ pointP10 x ==> pointP0 x``)
         val split = rule :: first :: List.drop (rules,2)
         fun leaves_one pair =
           case residual (clasimpLib.AUTO_TAC split)
                  ([boolSyntax.mk_disj pair,at 10],goal) of
               [g] => boolSyntax.goal_eq g ([at 10],goal)
             | _ => false
         val either = clasetLib.Intro (Tactical.prove
           (``!x. pointP1 x \/ pointP10 x ==> pointP0 x``,
            Rewrite.REWRITE_TAC (boolTheory.OR_CLAUSES :: defs)))
         val joined = sum :: either :: tl short
         val shared = clasetLib.Intro (Tactical.prove
           (``!x y. pointP1 x /\ pointP10 y /\ pointP11 y ==> pointP0 x``,
            Tactical.EVERY [Rewrite.REWRITE_TAC defs,
              Tactical.REPEAT Tactic.STRIP_TAC,Rewrite.ASM_REWRITE_TAC []]))
         val before_links = clasetLib.Intro (Tactical.prove
           (``!x y. pointP10 y /\ pointP1 x /\ pointP11 y ==> pointP0 x``,
            Tactical.EVERY [Rewrite.REWRITE_TAC defs,
              Tactical.REPEAT Tactic.STRIP_TAC,Rewrite.ASM_REWRITE_TAC []]))
         val silent = new_definition ("silent_def", ``silent (x:num) = x``)
         val hidden = clasetLib.Intro (Tactical.prove
           (``!x. pointP1 (silent x) ==> pointP0 x``,
            Rewrite.REWRITE_TAC (silent :: defs)))
         val viewed = rule :: clasetLib.Simp silent :: hidden ::
                      List.take (List.drop (rules,2),4)
         val shifted = new_definition ("shifted_def",
           ``shifted n <=> n = 1 \/ n = 3:num``)
         fun intro tm = clasetLib.Intro (Tactical.prove (tm,
           Tactical.THEN (Rewrite.REWRITE_TAC (shifted :: defs),
                          numLib.DECIDE_TAC)))
         val s = ``SUC (SUC point)``
         val ex = ``?t. pointR t``
         val branches = boolSyntax.list_mk_disj
           (map (fn n => p n s) [4,5,6])
         val links = List.take (tl (tl rules),5)
         val both = intro
           ``!x. pointP1 x /\ pointP12 x /\ pointP13 x ==> pointP0 x``
         val lead = intro ``!x. pointP16 x ==> shifted (SUC x)``
         val exit = intro ``!x. shifted (SUC x) ==> pointP14 x``
         fun closes rules hs w = valid_closes (clasimpLib.AUTO_TAC rules)
           (hs,w)
         (* The first premise can succeed independently of a cycle.
            The next one needs the exit that was cut inside it. *)
         fun cycle last = closes
           (sum :: links @ [link 14 13,lead,both,link 16 12,link 14 12]
            @ last) [branches,p 16 s] ex
       in
         closes rules [at 9] goal andalso
         closes (rules @ [link 10 0,link 11 1]) [choices] goal andalso
         closes split [at 9,at 10] goal andalso
         leaves_one (at 9,``b:bool``) andalso
         leaves_one (``b:bool``,at 9) andalso
         closes rules [at 7] ``?z. pointR z`` andalso
         closes viewed [at 5] goal andalso
         closes (zero :: short) [] ``pointP0 0`` andalso
         closes (sum :: short) [``pointP5 (SUC (SUC point))``]
           ``pointR (point + 2)`` andalso
         closes (sum :: first :: tl short)
           [``pointP5 (SUC (SUC point))``, ``pointP10 (SUC (SUC point))``]
           ``?z. pointR z`` andalso
         closes joined []
           ``(pointP4 (SUC (SUC point)) ==> ?t. pointR t) /\
             (pointP5 (SUC (SUC point)) ==> ?t. pointR t)`` andalso
         closes (sum :: shared :: tl short)
           [``pointP5 (SUC (SUC point))``, at 10, at 11]
           ``?z. pointR z`` andalso
         closes (sum :: before_links :: List.take (tl (tl rules),6))
           [boolSyntax.list_mk_disj
              (map (fn n => p n ``SUC (SUC point)``) [5,6,7]),
            at 10, at 11] ``?z. pointR z`` andalso
         cycle [exit,link 13 14] andalso cycle [link 13 14,exit] andalso
         closes (sum :: shared :: links @ [link 12 10,link 13 11])
           [branches,at 12,at 13] ex andalso
         closes (sum :: first :: tl short)
           [p 5 s] ``(pointP10 ^s ==> ^ex) /\
             (((b ==> c) /\ (c ==> pointP10 ^s) /\ b) ==> ^ex)``
       end))

(* Two labels for one code. The rule reading can use either to prove
   the property of its value. The premise reading instead proves that
   the packet is ready, by simplifying the conditional in that fact. *)
val _ =
  check
    ("AUTO combines branch proofs from different readings of the facts",
     in_new_theory "labelledPacketFixture" (fn () =>
       let
         val _ = new_constant ("code", ``:num -> num``)
         val defs =
           [new_definition ("link_def", ``link n x <=> code x = n``),
            new_definition ("value_def", ``value n = SUC n``),
            new_definition ("label_def", ``label x = SUC (code x)``),
            new_definition ("ok_def", ``ok n <=> 0 < n:num``),
            new_definition ("ready_def", ``ready n <=> 0 <= n:num``),
            new_definition ("pack_def", ``pack n = SUC n``),
            new_definition ("send_def",
              ``send n = if ready (pack n) then pack n else 0``)]
         fun rule tm = Tactical.prove (tm,Tactical.THEN
           (Rewrite.REWRITE_TAC (arithmeticTheory.ZERO_LESS_EQ :: defs),
            numLib.DECIDE_TAC))
         val laws = map rule
           [``!n. ready (pack n) ==> (send n = pack n)``,
            ``!n. ok (pack n)``,
            ``!b a c. ok a ==> ready (if b then a else c)``,
            ``!n x. link n x ==> (value n = label x)``]
         val auto = clasimpLib.AUTO_TAC laws
         val links = [``link n x``,``link n y``]
         val all = ``!x. P (label x)``
         val property = ``(P:num->bool) (value n)``
         val packet = ``ok (send n)``
         val wire = ``wire:bool``
         val extra = Drule.ADD_ASSUM wire (hd laws) :: tl laws
         val compose = Tactical.EVERY
           [Tactic.X_GEN_TAC wire, clasimpLib.AUTO_TAC extra,
            Tactic.ACCEPT_TAC (rule packet)]
         fun both pair = valid_closes auto
           (links @ [all],boolSyntax.mk_conj pair)
       in
         both (property,packet) andalso both (packet,property) andalso
         valid_closes compose
           (links @ [all],``!wire:bool. ^property /\ ^packet``) andalso
         leaves [(links,property)] auto
           (links,``(^all ==> ^property) /\ ^property``)
       end))

(* A proof of the existential needs both assumptions. Even when the
   conclusion is shared, it cannot settle the other branch. *)
val _ =
  check
    ("AUTO keeps supported witnesses on individual branches",
     in_new_theory "siblingWitnessFixture" (fn () =>
       let
         val _ = new_constant ("point", ``:num``)
         val _ = new_constant ("gate", ``:bool``)
         val _ = new_constant ("hidden", ``:num -> bool``)
         val defs =
           [new_definition ("src_def", ``src x <=> (gate ==> hidden x)``),
            new_definition ("done_def", ``done x <=> hidden x``)]
         fun rule tm = Tactical.prove (tm,Rewrite.REWRITE_TAC defs)
         val rules =
           [rule ``hidden (point + 2) ==> done (point + 2)``,
            clasetLib.Intro (rule ``!x. src x ==> gate ==> hidden x``)]
         val h = ``src (SUC (SUC point))``
         val w = ``?t. done t``
         val weak = ``^h ==> ^w``
         val strong = ``(^h /\ gate) ==> ^w``
         val pair = ([],``^weak /\ ^strong``)
         val auto = clasimpLib.AUTO_TAC rules
         val callback = clasimpLib.process_clasimp_args
           (fn _ => fn _ => fn _ => auto) (clasetLib.the_claset ())
           (clasimpLib.clasimp_ss ()) []
         val without = clasimpLib.AUTO_TAC
           (clasetLib.Del "clasetSeed$EXISTS_INTRO_THM" :: rules)
         val excluded = clasimpLib.AUTO_TAC
           (simpLib.Excl "add_2_eq_Suc'" :: rules)
         val both = [([h],w),([``gate``,h],w)]
         (* Even without implication elimination the transported fact
            is itself a destruction rule. Its premise needs a forward
            step outside the terms of the goal. *)
         val mid = new_definition ("mid_def", ``mid x <=> src (PRE x)``)
         fun link tm = Tactical.prove (tm,Rewrite.REWRITE_TAC
           (mid :: prim_recTheory.PRE :: defs))
         val forward = clasimpLib.AUTO_TAC
           [clasetLib.Del "clasetSeed$IMP_CELIM_THM", hd rules,
            clasetLib.Dest (link ``!x. src x ==> mid (SUC x)``),
            clasetLib.Intro (link ``!x. mid (SUC x) ==> gate ==> hidden x``)]
         (* The introduction's hypothesis needs its own proof on the
            strong branch; it is not a premise on the other branch. *)
         val dependency = ``T /\ gate``
         val guarded = MP (Tactical.prove
           (``^dependency ==> !x. src x ==> hidden x``,
            simpLib.SIMP_TAC (bossLib.srw_ss ()) defs)) (ASSUME dependency)
         val with_guard = clasimpLib.AUTO_TAC
           [hd rules,clasetLib.Intro guarded]
         val ready = ``hidden (SUC (SUC point)) ==> ^w``
       in
         valid_closes with_guard ([],``^strong /\ ^ready``) andalso
         valid_closes with_guard ([],``^ready /\ ^strong``) andalso
         leaves [([h],w)] auto pair andalso
         leaves [([h],w)] auto ([],``^strong /\ ^weak``) andalso
         leaves both without pair andalso leaves both excluded pair andalso
         leaves both callback pair andalso
         valid_closes forward ([h],
           ``(gate ==> ^w) /\ (hidden (SUC (SUC point)) ==> ^w)``)
       end))

(* The last of four links is found by the deeper search of the tableau,
   which tries the wrong first link too.  Its budget lasts for that where
   a rule is charged for only when it is tried. *)
fun with_links name body =
  in_new_theory name (fn () =>
    let
      val related = new_definition
        ("tr_r_def", ``tr_r (x:num) (y:num) = T``)
      val transitive =
        Tactical.prove
          (``!x y z. tr_r x y ==> tr_r y z ==> tr_r x z``,
           Rewrite.REWRITE_TAC [related])
      val assumptions =
        [``tr_r a b``, ``tr_r a w``, ``tr_r b c``, ``tr_r c d``,
         ``tr_r d e``, ``(tr_u:num -> num -> bool) e z``,
         ``(tr_q:num -> bool) z``]
      val goal =
        ``?x y. tr_r a x /\ (tr_u:num -> num -> bool) x y /\ tr_q y``
    in
      body (fn rules => clasimpLib.AUTO_TAC
              (rules @ [clasetLib.Intro transitive])) (assumptions, goal)
    end)

val _ =
  check
    ("AUTO_TAC follows four links beside a wrong one",
     with_links "linksFixture" (fn auto => valid_closes (auto [])))

(* The five implications are tried before the existential. Giving each
   a separate deeper search used up what the four links need. *)
val _ =
  check
    ("AUTO_TAC follows four links beside open goals of one form",
     with_links "linksBesideFixture" (fn auto => fn (assumptions, goal) =>
       let
         val chain = List.filter (not o aconv ``tr_r a w``) assumptions
         fun variable name i = mk_var (name ^ Int.toString i, ``:num``)
         fun part i =
           let val p = variable "p" i
           in (``tr_r ^p ^(variable "q" i)``, ``tr_r ^p ^(variable "r" i)``)
           end
         val parts = List.tabulate (5, part)
         val target = boolSyntax.list_mk_conj
           (goal :: map boolSyntax.mk_imp parts)
       in
         leaves (map (fn (a, w) => (a :: chain, w)) parts)
           (auto []) (chain, target)
       end))

(* The rule's hypothesis, not a goal assumption, fixes v1. Sharing the
   deeper search across v1 and v2 here would either miss a proof or
   change the hypothesis of the proof returned for the second goal. *)
val _ =
  check
    ("AUTO_TAC does not rename a variable fixed by a rule hypothesis",
     with_links "fixedLinksFixture" (fn auto => fn (assumptions, _) =>
       let
         val _ = new_constant ("tr_f", ``:num -> num -> bool``)
         val rule = ASSUME ``!y:num. tr_q y ==> tr_f y v1``
         val chain = List.filter (not o aconv ``tr_r a w``) assumptions
         fun last v =
           ``?x y. tr_r a x /\ (tr_u:num -> num -> bool) x y /\ tr_f y ^v``
         val first = last ``v1:num``
         val other = last ``v2:num``
         fun one target =
           let
             val (left, validate) = auto [clasetLib.Intro rule]
               (chain, target) (Context.snapshot ())
             val allowed = other :: chain @ hyp rule
           in
             ListPair.allEq same_goal (left, [(chain, other)]) andalso
             let val th = validate [ASSUME other]
             in aconv (concl th) target andalso
                List.all (fn h => boolSyntax.tmem h allowed) (hyp th)
             end
           end
       in
         one (boolSyntax.mk_conj (first, other)) andalso
         one (boolSyntax.mk_conj (other, first))
       end))

(* With the implication as an assumption, the tableau refutes its premise
   and assumes [sr] of an unknown, and then a safe rule applies to its own
   conclusions for ever, at any depth. *)
val _ =
  check
    ("AUTO_TAC gives up a second reading whose safe rule never ends",
     fn () =>
       let
         val step =
           ASSUME ``!x:num. sp x <=> ?y:num. sp y /\ sr (sf x)``
         val start = ASSUME ``!x:num. sr x ==> sp x``
         val implication = ASSUME ``!x:num. (sr x ==> ss x) ==> st x``
       in
         autoTestTimeout.apply (Time.fromSeconds 10)
           (fn () =>
              (test_valid
                 (clasimpLib.AUTO_TAC
                    (reversible_dest (directions step) @
                     [clasetLib.Dest start, implication]))
                 ([], ``(ss:num -> bool) a``);
               false)
              handle HOL_ERR _ => true) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* The same two facts suffice for each conjunct, but proving all three
   in one search can spend the second reading's allowance for one goal. *)
val _ =
  check
    ("FASTFORCE_TAC finishes independent cases of several conjuncts",
     in_new_theory "separateCasesFixture" (fn () =>
       let
         val _ = new_constant ("cases_p", ``:num -> bool``)
         val _ = new_constant ("cases_q", ``:num -> bool``)
         val def = new_definition
           ("cases_r_def", ``cases_r (x:num) = ~(cases_p x /\ cases_q x)``)
         fun fact t = Tactical.prove
           (t, Tactical.THEN (Rewrite.REWRITE_TAC [def],
                              BasicProvers.PROVE_TAC []))
         val facts =
           [fact ``!x. ~cases_p x ==> cases_r x``,
            fact ``!x. cases_p x ==> ~cases_q x ==> cases_r x``]
         val cases = List.tabulate (3, fn i =>
           let val x = numSyntax.term_of_int i
           in ``~(cases_p ^x /\ cases_q ^x)`` end)
       in
         valid_closes (clasimpLib.FASTFORCE_TAC facts)
           (cases, ``cases_r 0 /\ cases_r 1 /\ cases_r 2``)
       end))

(* The implications lead nowhere, and as assumptions they do so in more
   and more ways: a goal of the second reading may take only a share of its
   work.  With all of it the call made 331000 inferences. *)
val _ =
  check
    ("FASTFORCE_TAC soon gives up a goal that a second reading leaves open",
     fn () =>
       let
         fun atom index =
           Term.mk_var ("p" ^ Int.toString index, ``:num -> bool``)
         val x = ``x:num``
         fun link index =
           ASSUME
             (boolSyntax.mk_forall
                (x, boolSyntax.mk_imp
                      (mk_comb (atom index, x),
                       mk_comb (atom (index + 1), x))))
       in
         inferences (clasimpLib.FASTFORCE_TAC (List.tabulate (8, link)))
           ([mk_comb (atom 0, x)], ``sc:bool``) < 170000
       end)

(* Which set the rules are about shows only in the last fact.  Any other,
   as [q (h y)], says as well that [h y] is in [q], and a rule used at that
   set leads nowhere.  Trying those facts first took 34000 inferences. *)
val _ =
  check
    ("FASTFORCE_TAC tries a stated membership for a set still to be found",
     fn () =>
       let
         fun fact index =
           mk_comb
             (Term.mk_var ("r" ^ Int.toString index, ``:num -> bool``),
              mk_comb
                (Term.mk_var ("k" ^ Int.toString index, ``:num -> num``),
                 ``y:num``))
         val facts =
           List.tabulate (6, fact) @
           [``q ((h:num -> num) y):bool``, ``p ((g:num -> num) y):bool``,
            ``y IN (b:num -> bool)``,
            ``!a x. x IN a ==> (e:(num -> bool) -> num) a = h x``,
            ``!a x. x IN a ==> (f:(num -> bool) -> num) a = g x``]
       in
         inferences (clasimpLib.FASTFORCE_TAC [])
           (List.rev facts,
            ``p ((f:(num -> bool) -> num) b) /\
              q ((e:(num -> bool) -> num) b)``) < 15000
       end)

(* As assumptions the implications split the goal into about a thousand
   goals, and each has a short proof.  Together their searches take more
   than what one of them may spend.  Moscow ML needs two minutes for them,
   and longer on a busy machine. *)
val _ =
  check
    ("AUTO_TAC's second reading closes a thousand easy goals",
     fn () =>
       let
         fun atom name index =
           Term.mk_var (name ^ Int.toString index, Type.bool)
         val implications =
           List.tabulate
             (10, fn index =>
                Thm.ASSUME
                  (boolSyntax.mk_imp (atom "p" index, atom "q" index)))
         val closing = ASSUME ``!x:num. sg x ==> sc``
         val witness = ASSUME ``(sg:num -> bool) b``
         val target = ``sc:bool``
       in
         autoTestTimeout.apply
           (Time.fromSeconds
              (if Systeml.ML_SYSNAME = "mosml" then 600 else 30))
           (fn () =>
              case clasimpLib.AUTO_TAC
                     (closing :: clasetLib.Intro witness :: implications)
                     ([``(sg:num -> bool) a ==> sd``], target)
                     (Context.snapshot ()) of
                  ([], validation) =>
                    Term.aconv (Thm.concl (validation [])) target
                | _ => false) ()
         handle autoTestTimeout.TIMEOUT _ => false
              | HOL_ERR _ => false
       end)

(* As assumptions the implications split the goal into three parts each.
   The proof that one premise holds serves at every implication, so that
   ten of them take a few proofs and not many thousand. *)
val _ =
  let
    fun conclusion index =
      Term.mk_comb (``sw:num -> bool``, numSyntax.term_of_int index)
    fun implication index =
      Thm.ASSUME
        (boolSyntax.mk_imp
           (``(?x:num. sp x) /\ (?x:num. sq x)``, conclusion index))
    val assumed = ``(sp:num -> bool) 3 /\ sq (4:num)``
    fun goal count =
      ([assumed], boolSyntax.list_mk_conj (List.tabulate (count, conclusion)))
    val either =
      Thm.ASSUME ``(?x:num. sp x) /\ (?x:num. sq x) ==> sa \/ sb``
    (* The goals that [sa \/ sb] leaves have one conclusion and need two
       witnesses: a proof that uses [sa] serves neither the goal that was
       split nor the one that has [sb]. *)
    val branches =
      ([assumed, ``sa ==> sw (1:num)``, ``sb ==> sw (2:num)``],
       ``?x:num. sw x``)
    (* The cited theorems have hypotheses, which the proof may use too. *)
    fun proves tactic cited (goal as (assumptions, target)) =
      case tactic cited goal (Context.snapshot ()) of
          ([], validation) =>
            let
              val theorem = validation []
              val allowed = assumptions @ List.concat (map Thm.hyp cited)
            in
              aconv (concl theorem) target andalso
              List.all (fn hypothesis => Lib.op_mem aconv hypothesis allowed)
                (Thm.hyp theorem)
            end
        | _ => false
  in
    List.app
      (fn (name, tactic : thm list -> tactic) =>
       (check
          (name ^ " proves both branches of a fact that a call assumes",
           fn () => proves tactic [either] branches);
        check
          (name ^ " proves once what several implications assume",
           fn () =>
             let
               val cited = List.tabulate (10, implication)
             in
               proves tactic cited (goal 10) andalso
               inferences (tactic cited) (goal 10) < 100000 andalso
               (* The last conjunct has no proof. *)
               inferences (tactic cited) (goal 11) < 100000
             end)))
      [("AUTO_TAC", clasimpLib.AUTO_TAC),
       ("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
       ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC),
       ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC),
       ("FAST_TAC", classicalLib.FAST_TAC),
       ("SLOW_TAC", classicalLib.SLOW_TAC),
       ("BEST_TAC", classicalLib.BEST_TAC),
       ("DEEPEN_TAC", classicalLib.DEEPEN_TAC)]
  end

(* The cited implications are quantified, so no safe step splits the goal at
   one of them.  The two parts of the conjunction are then searched as one
   goal, once without the simplifier's views and once with them.  A search
   of the first part alone, before that of the whole, made it half as dear
   again as the first part is by itself. *)
val _ =
  let
    fun level name index =
      Term.mk_var (name ^ Int.toString index, ``:num -> bool``)
    fun link name index =
      Thm.ASSUME
        ``!x:num. ^(level name index) x ==> ^(level "sl" (index + 1)) x``
    val links = [link "sl" 0, link "sm" 0, link "sl" 1, link "sm" 1]
    val top = ``^(level "sl" 2) (0:num)``
  in
    List.app
      (fn (name, tactic : thm list -> tactic) =>
       check
         (name ^ " searches no part of a goal before the whole",
          fn () =>
            let val cost = inferences (tactic links)
            in
              5 * cost ([], ``^top /\ st``) < 6 * cost ([], top)
            end))
      [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
       ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC)]
  end

(* Each half has the simplifier take a member from a set that is not empty,
   and it sees one goal at a time: the names it gives the two members may
   be the same.  Best-first search has both goals open. *)
val _ =
  check
    ("BESTSIMP takes members of two sets in goals open together",
     fn () =>
       (case autoTestTimeout.apply (Time.fromSeconds 20)
               (fn () =>
                  test_valid
                    (clasimpLib.BESTSIMP_TAC [Conv.GSYM MEMBER_NOT_EMPTY])
                    ([], ``(sa : 'a -> bool) <> {} /\ sb <> {} ==>
                           (?y. y IN sa) /\ (?y : 'a. y IN sb)``)) () of
            ([], _) => true
          | _ => false)
       handle autoTestTimeout.TIMEOUT _ => false | HOL_ERR _ => false)

(* The search takes a cited theorem's hypothesis for an assumption that is
   spelt otherwise.  The proof may keep it only as the goal has it. *)
val _ =
  in_new_theory "spelt_otherwise"
    (fn () =>
      let
        val _ = app (fn name => new_constant (name, ``:num -> bool``))
                  ["spelt_p", "spelt_r", "spelt_s"]
        val spelt_q_def =
          new_definition ("spelt_q_def", ``spelt_q (n:num) = T``)
        val rule =
          Tactical.prove
            (``!x. spelt_p x ==> spelt_q x``,
             Rewrite.REWRITE_TAC [spelt_q_def])
        val cases =
          [(``$! spelt_r``, ``!x. spelt_r x``),
           (``!x. spelt_r x``, ``$! spelt_r``),
           (``(\x. spelt_r x /\ spelt_s x) 1``, ``spelt_r 1 /\ spelt_s 1``),
           (``spelt_r 1 /\ spelt_s 1``, ``(\x. spelt_r x /\ spelt_s x) 1``),
           (``UNCURRY (\x y. spelt_r x /\ spelt_s y) (1, 2)``,
            ``spelt_r 1 /\ spelt_s 2``)]
        fun proves tactic (hypothesis, assumption) =
          let val cited = Drule.ADD_ASSUM hypothesis rule
          in
            closes (tactic [clasetLib.Dest cited])
              ([assumption, ``spelt_p 0``], ``spelt_q 0``) andalso
            closes (tactic [clasetLib.Intro cited])
              ([assumption, ``spelt_p 0``], ``?x. spelt_q x``)
          end
      in
        List.app
          (fn (name, tactic) =>
            check
              (name ^
               " discharges a cited hypothesis the goal spells otherwise",
               fn () => List.all (proves tactic) cases))
          [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC),
           ("FASTFORCE", clasimpLib.FASTFORCE_TAC)]
      end) ()

(* A cited hypothesis fixes a variable, and the proof may hold only for it
   as it is.  The simplifier brings it into the goal with a rewrite, and
   the assumption says only later which number the goal is about; or it
   chooses the same name for the member it takes from a set. *)
val _ =
  let
    val simplifiers =
      [("FASTFORCE", clasimpLib.FASTFORCE_TAC),
       ("SLOWSIMP", clasimpLib.SLOWSIMP_TAC),
       ("BESTSIMP", clasimpLib.BESTSIMP_TAC)]
    fun proves tactic facts (goal as (asl, w)) () =
      case tactic facts goal (Context.snapshot ()) of
          ([], validation) =>
            let
              val theorem = validation []
              val permitted = asl @ List.concat (map hyp facts)
            in
              aconv (concl theorem) w andalso
              List.all (fn h => boolSyntax.tmem h permitted) (hyp theorem)
            end
        | _ => false
    fun each title facts goal =
      List.app
        (fn (name, tactic) =>
          check
            (name ^ title,
             fn () =>
               autoTestTimeout.apply (Time.fromSeconds 20)
                 (proves tactic facts goal) ()
               handle autoTestTimeout.TIMEOUT _ => false
                    | HOL_ERR _ => false))
        simplifiers
  in
    each " rewrites to a variable that a cited hypothesis fixes"
      [clasetLib.Simp (ASSUME ``!x : num. gf_p x <=> gf_q x (gf_c : num)``),
       clasetLib.Intro (ASSUME ``!x : num. gf_q x (gf_c : num)``),
       clasetLib.Intro (ASSUME ``!x : num. gf_p x ==> gf_r x ==> gf_goal``)]
      ([``(gf_r : num -> bool) gf_n``], ``gf_goal : bool``);
    each " takes a member of a set beside a hypothesis about an x"
      [clasetLib.Simp (Conv.GSYM MEMBER_NOT_EMPTY),
       clasetLib.Intro (ASSUME ``!y : num. y IN gf_set ==> gf_m y (x : num)``)]
      ([``gf_set <> {} : num -> bool``], ``?y z : num. gf_m (y : num) z``);
    (* Replay may meet the simplifier's step on a goal in another spelling:
       the step that closes a conjunct leaves [$? P] for [?z. P z], and a
       goal posed with a redex was searched reduced. *)
    each " replays a member taken from a set once a conjunct is closed"
      [clasetLib.Simp (Conv.GSYM MEMBER_NOT_EMPTY),
       clasetLib.Intro
         (ASSUME ``!y z : num. y IN gf_set ==> gf_m (y : num) z``)]
      ([``gf_set <> {} : num -> bool``, ``gf_r (gf_n : num) : bool``],
       ``gf_r (gf_n : num) /\ ?y z : num. gf_m (y : num) z``);
    each " replays a member taken from a set in a goal with a redex"
      [clasetLib.Simp (Conv.GSYM MEMBER_NOT_EMPTY),
       clasetLib.Intro (ASSUME ``!y : num. y IN gf_set ==> gf_p y``)]
      ([``gf_set <> {} : num -> bool``,
        ``gf_r (FST (gf_n : num, gf_k : num)) : bool``],
       ``?y : num. gf_p y``)
  end

(* The same with the simplifier's steps outside the search: AUTO's own, on
   which it may stop, and those between which the goal loses its last [x].
   A goal left has the member under another name, so the cited theorem
   still proves it. *)
val _ =
  let
    val members = clasetLib.Simp (Conv.GSYM MEMBER_NOT_EMPTY)
    val fact = ASSUME ``!y : num. y IN gf_set ==> gf_m y (x : num)``
    val beside_q = Thm.INST [``x : num`` |-> ``q : num``] fact
    val other = ASSUME ``!y : num. y IN gf_other ==> gf_n y (x' : num)``
    val rule = ASSUME ``!y z : num. gf_m (y : num) z ==> gf_goal``
    val rule_to_0 = ASSUME ``!y z : num. gf_m (y : num) z ==> gf_r 0n``
    val brings = ASSUME ``gf_goal <=> gf_r (x : num)``
    val brought = ASSUME ``(gf_r : num -> bool) x``
    val equation = ASSUME ``x = 3n``
    val names_goal = ASSUME ``gf_named <=> gf_goal``
    val counts = ASSUME ``!n : num. gf_count n <=> gf_counted n``
    val counted = ASSUME ``gf_counted 0n : bool``
    val uncounted = ASSUME ``gf_count 1n : bool``
    val by_count = ASSUME ``gf_count 0n ==> gf_goal``
    val stands_for = ASSUME ``!n : num. gf_first n <=> gf_has n``
    val ready = ASSUME ``!n : num. gf_has n <=> gf_ready n``
    val opens =
      ASSUME ``!n : num. gf_ready n ==> (gf_shut n <=> ?y : num. gf_in y n)``
    val inside = ASSUME ``!y : num. gf_in y 0n ==> gf_m y (x : num)``
    val of_that_x = ASSUME ``(gf_r : num -> bool) x ==> gf_goal``
    val above_x = ASSUME ``!y : num. x <= y ==> gf_goal``
    val free_x = Drule.SPECL [``x : num``, ``1n``] arithmeticTheory.LESS_EQ_ADD
    val given =
      List.concat (map hyp [fact, beside_q, other, rule, rule_to_0, brings,
                        brought, equation, of_that_x, above_x, names_goal,
                        counts, counted, uncounted, by_count, stands_for,
                        ready, opens, inside])
    fun proved_with facts tactic (goal as (asl, w)) () =
      let
        val (goals, validation) = tactic goal (Context.snapshot ())
        fun prove goal =
          Tactical.TAC_PROOF (goal, metisLib.METIS_TAC facts)
        val theorem = validation (map prove goals)
        val left = List.concat (map (fn (asl, w) => w :: asl) goals)
      in
        aconv (concl theorem) w andalso
        not (List.exists is_genvar (free_varsl left)) andalso
        List.all (fn h => boolSyntax.tmem h (asl @ given)) (hyp theorem)
      end
    fun check_proved (name, facts, tactic, goal) =
      check
        (name,
         fn () =>
           autoTestTimeout.apply (Time.fromSeconds 20)
             (proved_with facts tactic goal) ()
           handle autoTestTimeout.TIMEOUT _ => false | HOL_ERR _ => false)
    val nonempty = ``gf_set <> {} : num -> bool``
  in
    List.app check_proved
      [("AUTO leaves a member apart from a cited hypothesis' x",
        [fact],
        clasimpLib.AUTO_TAC [members, clasetLib.Intro fact],
        ([nonempty], ``?y z : num. gf_m (y : num) z``)),
       ("AUTO proves a goal with a member beside a hypothesis about an x",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule],
        ([nonempty], ``gf_goal : bool``)),
       ("AUTO does so when a cited equation rewrites that x",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule,
           clasetLib.Simp equation],
        ([nonempty], ``gf_goal : bool``)),
       ("AUTO does so when two cited theorems speak of that x",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Intro of_that_x, clasetLib.Intro brought],
        ([nonempty], ``gf_goal /\ ?y : num. y IN gf_set``)),
       ("AUTO does so when one of them only has it free",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Intro above_x, clasetLib.Intro free_x],
        ([nonempty], ``gf_goal /\ ?y : num. y IN gf_set``)),
       ("CLARSIMP leaves a member and an x that a cited theorem brings",
        [brought],
        clasimpLib.CLARSIMP_TAC [members, clasetLib.Simp brings],
        ([nonempty], ``gf_goal /\ ?y : num. y IN gf_set``)),
       ("AUTO takes members of two sets beside two cited hypotheses",
        [fact, other],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Intro fact, clasetLib.Intro other],
        ([nonempty, ``gf_other <> {} : num -> bool``],
         ``(?y z : num. gf_m (y : num) z) /\ (?y : num. y IN gf_other) /\
           (?y z : num. gf_n (y : num) z)``)),
       ("AUTO rewrites once where it takes a member beside an x",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule,
           clasetLib.Simp (BoundedRewrites.Once names_goal)],
        ([nonempty], ``gf_named : bool``)),
       ("FORCE rewrites twice where it takes a member beside an x",
        [],
        clasimpLib.FORCE_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule,
           clasetLib.Simp (BoundedRewrites.Ntimes names_goal 2)],
        ([nonempty], ``gf_named /\ (gf_named \/ gf_extra)``)),
       ("AUTO rewrites once after it has taken a member beside an x",
        [],
        clasimpLib.AUTO_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro by_count,
           clasetLib.Simp (BoundedRewrites.Once counts), counted],
        ([nonempty], ``gf_goal : bool``)),
       ("CLARSIMP rewrites only once where it takes a member beside an x",
        [counted, uncounted],
        clasimpLib.CLARSIMP_TAC
          [members, clasetLib.Dest fact,
           clasetLib.Simp (BoundedRewrites.Once counts)],
        ([nonempty], ``gf_count 0n /\ gf_count 1n``)),
       ("CLARSIMP does not rewrite again where it later takes a member",
        [counted, uncounted],
        clasimpLib.CLARSIMP_TAC
          (clasetLib.Simp stands_for :: reversible_dest (directions ready) @
           [clasetLib.Simp opens, clasetLib.Dest inside,
            clasetLib.Simp (BoundedRewrites.Once counts)]),
        ([``gf_first 0n : bool``, ``gf_shut 0n : bool``],
         ``gf_count 0n /\ gf_count 1n``)),
       ("asm_full_simp takes a member once beside a hypothesis about an x",
        [fact, rule],
        clasimpLib.asm_full_simp (clasimpLib.clasimp_ss ())
          [BoundedRewrites.Once (Conv.GSYM MEMBER_NOT_EMPTY), fact],
        ([nonempty], ``gf_goal : bool``)),
       ("CLARSIMP takes a member once beside a hypothesis about an x",
        [fact, rule],
        clasimpLib.CLARSIMP_TAC
          [clasetLib.Simp
             (BoundedRewrites.Once (Conv.GSYM MEMBER_NOT_EMPTY)),
           clasetLib.Dest fact],
        ([nonempty], ``gf_goal : bool``)),
       ("asm_full_simp takes a member once by a rewrite of its simpset",
        [fact, rule],
        clasimpLib.asm_full_simp
          (simpLib.++
             (clasimpLib.clasimp_ss (),
              simpLib.rewrites
                [BoundedRewrites.Once (Conv.GSYM MEMBER_NOT_EMPTY)])) [fact],
        ([nonempty], ``gf_goal : bool``)),
       ("CLARSIMP takes a member once where implications are rewritten",
        [fact, rule_to_0],
        clasimpLib.CLARSIMP_TAC
          [clasetLib.Simp
             (BoundedRewrites.Once (Conv.GSYM MEMBER_NOT_EMPTY)),
           clasetLib.Simp boolTheory.IMP_DISJ_THM, clasetLib.Dest fact],
        ([nonempty], ``(gf_r : num -> bool) 0n``)),
       ("CLARSIMP does so beside a hypothesis about a q",
        [beside_q, rule_to_0],
        clasimpLib.CLARSIMP_TAC
          [clasetLib.Simp
             (BoundedRewrites.Once (Conv.GSYM MEMBER_NOT_EMPTY)),
           clasetLib.Simp boolTheory.IMP_DISJ_THM, clasetLib.Dest beside_q],
        ([nonempty], ``(gf_r : num -> bool) 0n``)),
       ("FORCE takes a member beside a hypothesis about an x",
        [],
        clasimpLib.FORCE_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule],
        ([nonempty], ``gf_goal : bool``)),
       ("FORCE takes a member when the goal has lost the hypothesis' x",
        [],
        clasimpLib.FORCE_TAC
          [members, clasetLib.Dest fact, clasetLib.Intro rule],
        ([``x = 0n``, nonempty], ``gf_goal : bool``))]
  end

(* The rule leaves the type of [i] open, and with it the type of the member
   the simplifier takes from [gt_set i]. *)
val _ =
  check
    ("BESTSIMP takes a member before it knows of which type",
     in_new_theory "member_of_unknown_type"
       (fn () =>
         let
           val set = new_definition
             ("gt_set_def", ``gt_set (i : 'c) (y : 'c) = T``)
           val left = new_definition ("gt_left_def", ``gt_left (i : 'c) = T``)
           val right = new_definition
             ("gt_right_def", ``gt_right (i : 'c) = T``)
           val goal = new_definition ("gt_goal_def", ``gt_goal = T``)
           val rule =
             Tactical.prove
               (``!i : 'c.
                    (gt_set i <> {} ==> ?y. gt_set i y) /\
                    gt_left i /\ gt_right i ==> gt_goal``,
                Rewrite.REWRITE_TAC [goal])
         in
           closes_within 20
             (clasimpLib.BESTSIMP_TAC
                [clasetLib.Simp (Conv.GSYM MEMBER_NOT_EMPTY),
                 clasetLib.Intro rule])
             ([``gt_right (gt_n : num)``, ``gt_left (gt_n : num)``],
              ``gt_goal``)
         end))

(* The search reduces [UNCURRY f (a, b)] to [f a b].  A rule or an equation
   about [UNCURRY f z] still applies to the goal as the user wrote it, also
   after the passes that come before the search. *)
val _ =
  List.app
    (fn (name, tactic) =>
      check
        (name ^ " applies rules and equations to a pair as it was written",
         in_new_theory "written_pair"
           (fn () =>
             let
               val A = new_definition ("up_A_def", ``up_A (x : 'c) = (x = x)``)
               val P = new_definition ("up_P_def", ``up_P (x : 'c) = (x = x)``)
               fun rule tm =
                 Tactical.prove (tm, Rewrite.REWRITE_TAC [A, P])
               val (intro, dest) = directions
                 (rule ``!z. up_P z <=>
                             up_A (UNCURRY (f : 'a -> 'b -> 'c) z)``)
               val pair = ``up_P (a : 'a, b : 'b)``
               val atom = ``up_A (UNCURRY (f : 'a -> 'b -> 'c) (a, b))``
             in
               List.all
                 (fn (rules, goal) => closes_within 10 (tactic rules) goal)
                 [([clasetLib.Intro intro], ([pair], atom)),
                  (reversible_intro (intro, dest), ([pair], atom)),
                  ([clasetLib.Dest dest], ([atom], pair)),
                  ([],
                   ([``!z. UNCURRY (f : 'a -> 'b -> 'c) z = g z``,
                     ``Q (UNCURRY (f : 'a -> 'b -> 'c) (a, b)) : bool``],
                    ``Q ((g : 'a # 'b -> 'c) (a, b)) : bool``))]
             end)))
    [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
     ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC),
     ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC)]

(* The engine states [$? p] as [?x. p x], so the proof holds each assumption
   in another spelling than the goal. *)
val _ =
  check
    ("FORCE_TAC restates assumptions at a cost that follows their number",
     fn () =>
       let
         fun cost exists =
           let
             val p = exists ``rs_p : num -> bool``
             val q = exists ``rs_q : num -> bool``
             fun implication i =
               ``^p /\ ^q ==> rs_r ^(numSyntax.term_of_int i)``
           in
             inferences (clasimpLib.FORCE_TAC [])
               (``rs_a : bool`` :: List.tabulate (40, implication),
                ``rs_a /\ rs_a``)
           end
         val written_out = cost (fn p => ``?x. ^p x``)
         val contracted = cost (fn p => ``$? ^p``)
       in
         2 * contracted < 3 * written_out
       end)

(* An implication about a pair the search has yet to find is taken apart as
   one about a known pair is. *)
val _ =
  List.app
    (fn (name, tactic) =>
      check
        (name ^ " takes an implication about an unknown pair apart",
         fn () =>
           let
             val implication =
               ``\(x : 'a, y : 'b). unk_p x ==> (unk_q y : bool)``
           in
             List.all (fn goal => closes_within 10 (tactic []) goal)
               [([``~unk_p (a : 'a)``], ``?z. ^implication z``),
                ([``unk_q (b : 'b) : bool``], ``?z. ^implication z``),
                ([``~unk_p (a : 'a)``, ``!z. ~(^implication z)``],
                 ``unk_g : bool``)]
           end))
    [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
     ("FORCE_TAC", clasimpLib.FORCE_TAC),
     ("AUTO_TAC", clasimpLib.AUTO_TAC)]

(* A rule that concludes [UNCURRY f z] says nothing of [f] and [z], so
   every formula would meet it written out, [f a b], and the subgoal it
   leaves would be the same formula of other variables, without end. *)
val _ =
  check
    ("FORCE_TAC ends beside a rule for UNCURRY at an unknown relation",
     in_new_theory "unknown_relation"
       (fn () =>
         let
           val turns =
             new_definition
               ("ur_turns_def", ``ur_turns (y : 'a) (w : 'b) = (y = y)``)
           val cited =
             Tactical.prove
               (``!x z. p x z ==>
                        (x : 'a, z : 'b) IN {(y, w) | ur_turns y w /\ p y w}``,
                simpLib.SIMP_TAC (BasicProvers.srw_ss ()) [turns])
           val general =
             Tactical.prove
               (``!(f : 'a -> 'b -> bool) z.
                    (!x y. (z = (x, y)) ==> f x y) ==> UNCURRY f z``,
                simpLib.SIMP_TAC (BasicProvers.srw_ss ())
                  [pairTheory.FORALL_PROD])
         in
           closes_within (if Systeml.ML_SYSNAME = "mosml" then 120 else 10)
             (clasimpLib.FORCE_TAC
                [clasetLib.Intro cited, clasetLib.SIntro general])
             ([``p (a : 'a) (b : 'b) : bool``],
              ``?s. (a : 'a, b : 'b) IN s /\
                    !y w. (y, w) IN s ==> ur_turns y w``)
         end))

(* The rule is about a set builder over pairs, at an unknown set. *)
val _ =
  check
    ("FASTFORCE_TAC finds the set of a cited rule about a set builder",
     in_new_theory "cited_builder"
       (fn () =>
         let
           val turns =
             new_definition
               ("cb_turns_def", ``cb_turns (y : 'a) (w : 'b) = (y = y)``)
           val cited =
             Tactical.prove
               (``!x z. p x z ==>
                        (x : 'a, z : 'b) IN {(y, w) | cb_turns y w /\ p y w}``,
                simpLib.SIMP_TAC (BasicProvers.srw_ss ()) [turns])
         in
           closes_within 20
             (clasimpLib.FASTFORCE_TAC [clasetLib.Intro cited])
             ([``p (a : 'a) (b : 'b) : bool``],
              ``?s. (a : 'a, b : 'b) IN s /\
                    !y w. (y, w) IN s ==> cb_turns y w``)
         end))

(* The rule for the abstraction meets the goal before the simplifier and the
   safe steps take the pair apart. *)
val _ =
  List.app
    (fn (name, tactic) =>
      check
        (name ^ " uses a rule about a tupled abstraction at a pair",
         in_new_theory "cited_abstraction"
           (fn () =>
             let
               val _ = new_constant ("ca_r", ``:'b -> 'a -> bool``)
               val _ = new_constant ("ca_q", ``:'a -> bool``)
               val holds =
                 new_definition
                   ("ca_holds_def",
                    ``ca_holds (z : 'a # 'b) =
                        (\(x, y). ca_r y x /\ ca_q x) z``)
               val cited =
                 #2 (EQ_IMP_RULE (Drule.SPEC_ALL (boolLib.GSYM holds)))
             in
               closes_within 10 (tactic [clasetLib.Intro cited])
                 ([``ca_holds (a : 'a, b : 'b)``],
                  ``(\(x, y). ca_r (y : 'b) (x : 'a) /\ ca_q x) (a, b)``)
             end)))
    [("FASTFORCE_TAC", clasimpLib.FASTFORCE_TAC),
     ("SLOWSIMP_TAC", clasimpLib.SLOWSIMP_TAC),
     ("BESTSIMP_TAC", clasimpLib.BESTSIMP_TAC)]

(* The goals left to the user have every pair reduced. *)
val _ =
  List.app
    (fn (name, tactic) =>
      check
        (name ^ " leaves pairs reduced",
         fn () =>
           leaves
             [([``(B : 'b -> bool) b``],
               ``(A : 'c -> bool) (f (a : 'a) (b : 'b))``),
              ([``(B : 'b -> bool) b``], ``p : bool``)]
             (tactic [])
             ([``(B : 'b -> bool) b``],
              ``(A : 'c -> bool) (UNCURRY f (a : 'a, b : 'b)) /\ p``)))
    [("SAFE_TAC", classicalLib.SAFE_TAC),
     ("AUTO_TAC", clasimpLib.AUTO_TAC)]

(* Where the first pass has spent its tableau on the rules it is given, the
   second still proves the goal: a cited rewrite has rewritten the goal, and
   only with the simplifier's views does the rule meet it. *)
val _ =
  in_new_theory "second_pass"
    (fn () =>
      let
        val _ = new_constant ("second_p", ``:num -> bool``)
        val second_e_def =
          new_definition ("second_e_def", ``second_e (x:num) (y:num) = F``)
        val second_a_def =
          new_definition ("second_a_def", ``second_a (x:num) = T``)
        val second_b_def =
          new_definition ("second_b_def", ``second_b (x:num) = T``)
        fun rule tm =
          Tactical.prove
            (tm,
             Rewrite.REWRITE_TAC [second_e_def, second_a_def, second_b_def])
        val numeral = numSyntax.term_of_int
        fun chain n = rule ``!x. second_e ^(numeral n) x ==> second_p x``
      in
        check
          ("FORCE goes on to the simplifier's views from a spent tableau",
           fn () =>
             closes
               (clasimpLib.FORCE_TAC
                  (clasetLib.Simp (rule ``!x. second_a x <=> second_b x``) ::
                   clasetLib.Intro (rule ``!x. second_e 7 x ==> second_a x``)
                   :: map (clasetLib.Intro o chain) [1, 2, 3, 4, 5]))
               ([``second_e 7 3``, ``~second_p 0``, ``second_e 5 1``],
                ``second_a 3``))
      end) ()

(* The tupled abstractions, [FST] and [SND] of assumptions the proof does
   not use are reduced together.  One by one, the simplifier would read all
   the other assumptions again after each. *)
val _ =
  in_new_theory "idle_pairs"
    (fn () =>
      let
        val _ = new_constant ("idle_p", ``:num -> bool``)
        val _ = new_constant ("idle_e", ``:num -> num -> bool``)
        val idle_q_def = new_definition ("idle_q_def", ``idle_q (x:num) = T``)
        val rule =
          Tactical.prove
            (``!x. idle_p x ==> idle_q x``, Rewrite.REWRITE_TAC [idle_q_def])
        val numeral = numSyntax.term_of_int
        fun beside kind n =
          (``idle_p 0`` ::
             List.tabulate
               (n, fn i => kind (numeral i, numeral (i + 1))),
           ``idle_q 0``)
        fun atom (x, y) = ``idle_e ^x ^y``
        fun tupled (x, y) = ``UNCURRY idle_e (^x, ^y)``
        fun projected (x, y) = ``idle_e (FST (^x, T)) (SND (F, ^y))``
        fun reduction tactic kind n =
          inferences tactic (beside kind n) -
          inferences tactic (beside atom n)
        fun in_proportion tactic kind =
          2 * reduction tactic kind 100 < 5 * reduction tactic kind 50
      in
        List.app
          (fn (name, tactic) =>
            check
              (name ^ " reduces the pairs of many assumptions at once",
               fn () =>
                 List.all (in_proportion (tactic [clasetLib.Dest rule]))
                   [tupled, projected]))
          [("FORCE", clasimpLib.FORCE_TAC), ("AUTO", clasimpLib.AUTO_TAC)];
        check
          ("FORCE proves a goal beside 200 pairs",
           fn () =>
             closes (clasimpLib.FORCE_TAC [clasetLib.Dest rule])
               (beside tupled 200))
      end) ()

(* A rewrite stated about a pair as a whole meets [UNCURRY R (a, b)], and
   not [R a b]: wherever the rewrite is given, the assumption stays as it
   is written. *)
val _ =
  in_new_theory "whole_pairs"
    (fn () =>
      let
        val whole_r_def =
          new_definition ("whole_r_def", ``whole_r (x:num) (y:num) = (x = y)``)
        val whole_f_def =
          new_definition ("whole_f_def", ``whole_f (x:num) (y:num) = x + y``)
        val whole_g_def =
          new_definition
            ("whole_g_def", ``whole_g z = whole_r (FST z) (SND z)``)
        val whole_h_def =
          new_definition
            ("whole_h_def", ``whole_h z = whole_f (FST z) (SND z)``)
        val _ = new_constant ("whole_q", ``:num -> bool``)
        val _ = new_constant ("whole_c", ``:bool``)
        fun rule tm =
          Tactical.prove
            (tm,
             Rewrite.REWRITE_TAC
               [whole_g_def, whole_h_def, pairTheory.UNCURRY])
        val relation = ``!z. UNCURRY whole_r z <=> whole_g z``
        val function = ``!z. UNCURRY whole_f z = whole_h z``
        val cases =
          [(relation, ``UNCURRY whole_r (3, 5)``, ``whole_g (3, 5)``),
           (function, ``whole_q (UNCURRY whole_f (3, 5))``,
            ``whole_q (whole_h (3, 5))``)]
        fun both tactic more (_, left, right) =
          closes tactic (left :: more, right) andalso
          closes tactic (right :: more, left)
        fun cited tactic wrap (case_ as (statement, _, _)) =
          both (tactic [clasetLib.Simp (wrap (rule statement))]) [] case_
        fun assumed tactic (case_ as (statement, _, _)) =
          both (tactic []) [statement] case_ andalso
          both (tactic []) [``whole_c ==> ^statement``, ``whole_c``] case_
      in
        List.app
          (fn (name, tactic) =>
            check
              (name ^ " keeps a pair that a rewrite is stated about",
               fn () =>
                 List.all
                   (fn case_ =>
                     cited tactic Lib.I case_ andalso
                     cited tactic BoundedRewrites.Once case_ andalso
                     assumed tactic case_)
                   cases))
          [("FORCE", clasimpLib.FORCE_TAC), ("AUTO", clasimpLib.AUTO_TAC),
           ("FASTFORCE", clasimpLib.FASTFORCE_TAC),
           ("CLARSIMP", clasimpLib.CLARSIMP_TAC)]
      end) ()

(* The replay of a tableau leaves out the steps its proof does not use; what
   remains has to be a proof of the goal, whatever such a step did. *)
val _ =
  in_new_theory "idle_steps"
    (fn () =>
       let
         val definitions =
           map
             (fn (name, equation) =>
                new_definition ("gu_" ^ name ^ "_def", equation))
             [("idle", ``gu_idle (n : num) = T``),
              ("left", ``gu_left (n : num) = T``),
              ("right", ``gu_right (n : num) = T``),
              ("first", ``gu_first (n : num) = T``),
              ("next", ``gu_next (n : num) = T``),
              ("last", ``gu_last (n : num) = T``)]
         fun fact statement =
           Tactical.prove (statement, Rewrite.REWRITE_TAC definitions)
         val rules =
           map (clasetLib.Dest o fact)
             [``!n. gu_idle n ==> gu_left n``,
              ``!n. gu_first n ==> gu_next n \/ gu_last n``,
              ``!n. gu_next n ==> gu_last n``]
         val idle = [``gu_idle 1``, ``gu_idle 2``]
       in
         List.app
           (fn (tactic_name, tactic) =>
              List.app
                (fn (goal_name, goal) =>
                   check
                     (tactic_name ^ " proves " ^ goal_name ^
                      " beside formulas opened for nothing",
                      fn () => closes_within 20 (tactic rules) goal))
                [("a goal that splits",
                  (``gu_first 0`` :: idle, ``gu_last 0``)),
                 ("a goal with an unknown",
                  (idle @ [``gu_first 0``], ``?n. gu_last n``)),
                 ("a goal that needs one of them",
                  (``gu_first 0`` :: idle,
                   ``?m n. gu_left m /\ gu_last n``))])
           [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC)]
       end) ()

(* The simplifier writes [t + 2] with successors, and an unknown summand
   takes the number that is added. *)
val _ =
  List.app
    (fn (tactic_name, tactic) =>
       List.app
         (fn (goal_name, goal) =>
            check
              (tactic_name ^ " finds " ^ goal_name,
               fn () => closes_within 20 (tactic []) goal))
         [("the number a sum adds",
           ([``P (t + 2 : num) : bool``], ``?n. P (n + t : num) : bool``)),
          ("the number a sum adds in front",
           ([``P (t + 2 : num) : bool``], ``?n. P (t + n : num) : bool``)),
          ("the summand under a successor",
           ([``P (SUC (m + t)) : bool``], ``?n. P (n + t : num) : bool``)),
          ("the number added in one of two places",
           ([``R (t + 2 : num) (t : num) : bool``],
            ``?n m. R (n + m : num) (m : num) : bool``))])
    [("AUTO", clasimpLib.AUTO_TAC), ("FORCE", clasimpLib.FORCE_TAC),
     ("FASTFORCE", clasimpLib.FASTFORCE_TAC)]

val _ =
  check
    ("FASTFORCE replays a successor match beside a pair projection",
     in_new_theory "offsetProjection" (fn () =>
       let
         val _ = new_constant ("sum_pair", ``:num # num``)
         val facts = [``P (u + FST sum_pair) : bool``,
                      ``P (SUC (FST sum_pair)) : bool``]
         val goal = ``?n. P (n + FST sum_pair) : bool``
       in
         List.all (fn asl => valid_closes (clasimpLib.FASTFORCE_TAC [])
                                          (asl, goal))
           [facts, rev facts, tl facts]
       end))

(* A fact gives an unknown summand one value, and another goal may ask for
   another: the search comes back to that goal then. *)
val _ =
  List.app
    (fn (tactic_name, tactic) =>
       List.app
         (fn (goal_name, facts) =>
            check
              (tactic_name ^ " takes a summand from another goal, " ^
               goal_name,
               fn () =>
                 closes_within 20 (tactic [])
                   (facts, ``?n. P (n + t : num) /\ Q n : bool``)))
         [("a number",
           [``P (t + 2 : num) : bool``, ``P (t + 3 : num) : bool``,
            ``Q (3 : num) : bool``]),
          ("a number, the facts the other way round",
           [``P (t + 3 : num) : bool``, ``P (t + 2 : num) : bool``,
            ``Q (3 : num) : bool``]),
          ("zero",
           [``P (t + 1 : num) : bool``, ``P (t : num) : bool``,
            ``Q (0 : num) : bool``]),
          ("a sum",
           [``P (SUC t) : bool``, ``P (b + (c + t) : num) : bool``,
            ``Q (b + c : num) : bool``])])
    [("FORCE", clasimpLib.FORCE_TAC),
     ("FASTFORCE", clasimpLib.FASTFORCE_TAC)]

val _ =
  check ("The last rule can fix the type of several cited implications",
    in_new_theory "citedTypes" (fn () =>
      let
        val laws =
          [new_definition ("result_def", ``result = T``),
           new_definition ("ready_def", ``ready (x:'a) = T``),
           new_definition ("initial_def", ``initial (x:'a) = T``)]
        fun fact t = Tactical.prove (t, Rewrite.REWRITE_TAC laws)
        val args =
          [fact ``!x:'a. ready x ==> result``,
           fact ``!x:'a. initial x ==> ready x``,
           clasetLib.Intro (fact ``initial ([]:num list)``)]
        val cs = clasetLib.the_claset ()
        val ss = clasimpLib.clasimp_ss ()
        fun both (tac,explicit) =
          valid_closes (tac args) ([], ``result``) andalso
          valid_closes (explicit cs ss args) ([], ``result``)
      in
        List.all both
          [(clasimpLib.FORCE_TAC,clasimpLib.CS_FORCE_USING_TAC),
           (clasimpLib.FASTFORCE_TAC,clasimpLib.CS_FASTFORCE_USING_TAC)]
      end))

val _ =
  check ("A reflexive introduction can name a function after simplification",
    in_new_theory "functionIntro" (fn () =>
      let
        val rel = new_definition ("points_def",
          ``points (x:num) y <=> x = y \/ x = 0``)
        val rule = Tactical.prove (``!x. points x x``,
          simpLib.SIMP_TAC boolSimps.bool_ss [rel])
        val args = [clasetLib.Intro rule]
        val w = ``?f. !y. points (f y) y``
        val cs = clasetLib.the_claset ()
        val ss = clasimpLib.clasimp_ss ()
        fun solved tactic =
          case test_valid tactic ([],w) of
              ([],v) =>
                let val th = v []
                in null (hyp th) andalso aconv w (concl th) andalso
                   (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
                end
            | _ => false
        fun both (tac,explicit) =
          solved (tac args) andalso solved (explicit cs ss args) andalso
          tactic_fails (explicit clasetLib.empty_cs ss args) ([],w)
      in
        List.all both
          [(clasimpLib.FASTFORCE_TAC,clasimpLib.CS_FASTFORCE_USING_TAC),
           (clasimpLib.SLOWSIMP_TAC,clasimpLib.CS_SLOWSIMP_USING_TAC),
           (clasimpLib.BESTSIMP_TAC,clasimpLib.CS_BESTSIMP_USING_TAC)]
      end))
