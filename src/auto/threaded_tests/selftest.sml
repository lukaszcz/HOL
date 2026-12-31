(* The six tactics keep their search state per thread.  Four threads run
   them at once on goals of the shapes their own suites use.  In each
   round one thread's tries are cut at random limits, and every try that
   finishes, the cut thread's later ones included, must give the result
   the tactic gave alone.  The threads also take Skolem names all along,
   and no name may come out twice.  Poly/ML only. *)
open HolKernel Parse boolLib testutils
open listTheory pred_setTheory

val thread_count = 4
val round_count = 100

datatype outcome = Left of goal list | Refused | Raised of string

type problem = {name : string, tactic : tactic, goal : goal}

fun problems_for (tactic_name, tactic) goals : problem list =
  Lib.mapi
    (fn index => fn goal =>
      {name = tactic_name ^ " " ^ Int.toString (index + 1),
       tactic = tactic, goal = goal})
    goals

fun closed tm : goal = ([], tm)

val problems =
  problems_for ("AUTO_TAC", clasimpLib.AUTO_TAC [])
    [closed ``!x:'a l. MEM x (x::l) /\ (LENGTH (x::l) = SUC (LENGTH l))``,
     closed ``(x:'a) IN s /\ s SUBSET t ==> x IN t``,
     closed ``(!x:'a. p x ==> q x) /\ p a ==> q a /\ ?y. q y``,
     closed ``(m:num) < n /\ n < p ==> m + 1 < p /\ unknown m``] @
  problems_for ("FORCE_TAC", clasimpLib.FORCE_TAC [])
    [closed ``(!x:'a. p x ==> p (f x)) /\ p a ==> p (f (f (f a)))``,
     closed ``(?x:'a. p x) /\ (!x. p x ==> q x) ==> ?y. q y``,
     closed ``!l:'a list. (l = []) ==> (LENGTH (x::l) = 1)``,
     closed ``(x:'a) IN s ==> x IN s UNION t``] @
  problems_for ("BLAST_TAC", tableauLib.BLAST_TAC [])
    [closed ``?y:'a. !x. P y ==> P x``,
     closed
       ``~(?x:'a. ss x /\ Q x) /\ (!x. P x ==> Q x \/ R x) /\
         (~(?x. P x) ==> ?x. Q x) /\ (!x. Q x \/ R x ==> ss x) ==>
         ?x. P x /\ R x``,
     closed
       ``((?x:'a. !y. p x <=> p y) <=> ((?x. q x) <=> (!y. q y))) <=>
         ((?x. !y. q x <=> q y) <=> ((?x. p x) <=> (!y. p y)))``,
     closed
       ``(!x:'a. f x /\ (g x ==> h x) ==> j x) /\
         (!x. j x /\ h x ==> k x) /\ (!x. f x ==> g x) /\
         (!x. f x ==> h x) ==> !x. f x ==> k x``] @
  problems_for ("AESOP_TAC", aesopLib.AESOP_TAC [])
    [closed ``(p:bool) /\ q ==> q /\ p``,
     closed ``(p ==> q) /\ (q ==> r) /\ p ==> (r:bool)``,
     closed ``(!x:'a. p x ==> q x) /\ p a ==> ?y. q y``,
     closed ``(x:'a) IN s INTER t ==> x IN t UNION u``] @
  problems_for ("LINARITH_TAC", linarithLib.LINARITH_TAC [])
    [closed ``(m:num) < n /\ n < p ==> m + 1 < SUC p - 1``,
     closed ``(a:num) + b <= c ==> c < a ==> F``,
     closed ``(x:num) DIV 4 <= x /\ x MOD 4 < 4``,
     closed ``(x:num) < y ==> y < x``] @
  problems_for ("ORDER_TAC", orderLib.ORDER_TAC [])
    [closed
       ``relation$WeakLinearOrder le ==> le a b /\ le b c ==>
         le (a:'a) c``,
     closed
       ``!R a b c d.
           relation$transitive R ==> R a b ==> R b c ==> R c d ==>
           R (a:'a) d``,
     closed ``!R a b c. R a b ==> R b c ==> R (a:'a) c``] @
  (* Supplied rules and facts, which each call keeps state for. *)
  problems_for ("AUTO_TAC supplied", clasimpLib.AUTO_TAC
                  [clasetLib.Intro SUBSET_TRANS])
    [closed ``s SUBSET t /\ t SUBSET u ==> (s:'a set) SUBSET u``] @
  problems_for ("AUTO_TAC unfolded", clasimpLib.AUTO_TAC [SUBSET_DEF])
    [closed ``(s:'a set) SUBSET t /\ t SUBSET u ==> s SUBSET u``] @
  problems_for ("FORCE_TAC bounded",
                clasimpLib.FORCE_TAC [Once arithmeticTheory.ADD_COMM])
    [closed ``P ((a:num) + b) ==> (P (b + a) : bool)``] @
  problems_for ("LINARITH_TAC supplied",
                linarithLib.LINARITH_TAC [arithmeticTheory.ZERO_LESS_EQ])
    [closed ``(f:'a -> num) x < f x + 1 + g x``] @
  problems_for ("LINARITH_TAC other facts",
                linarithLib.LINARITH_TAC [arithmeticTheory.LESS_EQ_REFL])
    [closed ``(a:num) <= b /\ b <= c ==> a <= c``]

(* An interrupt is the limit cutting the try, never a result of it. *)
fun attempt ({tactic, goal, ...} : problem) =
  Left (fst (Tactical.VALID tactic goal (Context.snapshot ())))
  handle Portable.Interrupt => raise Portable.Interrupt
       | HOL_ERR _ => Refused
       | e => Raised (General.exnMessage e)

fun same_goal ((asl1, w1) : goal) ((asl2, w2) : goal) =
  aconv w1 w2 andalso Lib.list_eq aconv asl1 asl2

fun same (Left goals1) (Left goals2) = Lib.list_eq same_goal goals1 goals2
  | same Refused Refused = true
  | same _ _ = false

fun describe (Left []) = "closes"
  | describe (Left goals) =
      "leaves " ^ Int.toString (length goals) ^ " goal(s)"
  | describe Refused = "refuses"
  | describe (Raised message) = "raises " ^ message

(* The tactic alone, and how long a try of it takes once warm. *)
fun alone problem =
  let
    val expected = attempt problem
    val timer = Timer.startRealTimer ()
    val _ = attempt problem
    val warm = Time.toMicroseconds (Timer.checkRealTimer timer)
  in
    print (#name problem ^ ": " ^ describe expected ^ "\n");
    {problem = problem, expected = expected, warm = LargeInt.toInt warm}
  end

val references = map alone problems

val _ =
  List.app
    (fn {problem, expected = Raised message, ...} =>
          die (#name problem ^ " raises " ^ message)
      | _ => ())
    references

(* A goal whose free variables a search names as Skolems. *)
val named_goal =
  closed
    (list_mk_conj
       (List.tabulate
          (40, fn i => mk_var ("free" ^ Int.toString i, bool))))

fun skolem_names () =
  let
    val cache = blastRule.newCache traceUtil.silent
    val _ =
      blastRule.initialBranch cache (blastRule.crossed_goal named_goal)
  in
    map fst (Redblackmap.listItems (blastRule.goalFrees cache))
  end

(* A search is charged for each constructor pair it derives, so what
   one thread has derived is not free to another. *)
fun pairs_derived () =
  let
    val equality = ``(x:'a option) = y``
    val count = ref 0
    fun none () = ()
    val _ =
      clasetLib.unify_elim_candidates_with
        {checkpoint = none, derive = fn () => count := !count + 1}
        (clasetLib.safe0_part (clasetLib.the_claset ()))
        (clasetNet.termView none is_genvar true) (equality, [])
        (SOME
           {q = equality, qvars = Term.FVL [equality] Term.empty_tmset,
            flexible_type = K true})
  in
    !count
  end

fun fork compute =
  Standard_Thread.fork
    {name = "tactics", stack_limit = NONE, interrupts = true} compute

fun on_new_thread compute =
  let
    val slot = ref NONE
  in
    Standard_Thread.join (fork (fn () => slot := SOME (compute ())));
    valOf (!slot)
  end

val own = (pairs_derived (), pairs_derived ())
val others = List.tabulate (40, fn _ => on_new_thread pairs_derived)
val own_after = pairs_derived ()

fun meeting count =
  let val arrived = Sref.new 0
  in
    fn () =>
      (Sref.update arrived (fn n => n + 1);
       while Sref.value arrived < count do
         OS.Process.sleep (Time.fromMilliseconds 1))
  end

(* Two threads ask for a simpset's derived value before it is there, and
   each then writes in its own part of what it got.  Both must find that
   again, as a tactic finds the rewrites it has spent. *)
val kept =
  let
    val deriving = meeting 2
    val wrote = meeting 2
    val {get, ...} =
      BasicProvers.make_simpset_derived_value "threaded_selftest.shared"
        (fn _ => fn _ =>
           (deriving (); memoUtil.per_thread_held (fn () => ref false)))
        (fn () => ref false)
    fun write slot =
      fork (fn () => (get () () := true; wrote (); slot := !(get () ())))
    val slots = [ref false, ref false]
    val _ = List.app Standard_Thread.join (map write slots)
  in
    List.all (op !) slots
  end

val _ = tprint "threads deriving a simpset's value together share it"
val _ = if kept then OK () else die "a thread lost what it wrote"

type report =
  {finished : int, cut : int, wrong : string list, names : string list}

fun worker index =
  let
    val seed = ref (index * 7919 + 1)
    fun random bound =
      (seed := (!seed * 1103515245 + 12345) mod 2147483648;
       !seed div 16 mod bound)
    val finished = ref 0
    val cut = ref 0
    val wrong = ref []
    val names = ref []
    fun check round {problem, expected, warm} =
      let
        fun judge outcome =
          (finished := !finished + 1;
           if same expected outcome then ()
           else
             wrong :=
               (#name problem ^ " in round " ^ Int.toString round ^
                " of thread " ^ Int.toString index ^ " " ^
                describe outcome) :: !wrong)
      in
        names := skolem_names () @ !names;
        if round mod thread_count <> index then judge (attempt problem)
        else
          let
            val limit =
              Time.fromMicroseconds (LargeInt.fromInt (random (2 * warm + 1)))
          in
            judge (Timeout.apply limit attempt problem)
            handle Timeout.TIMEOUT _ => cut := !cut + 1
          end
      end
    (* Each thread starts elsewhere, so that different tactics overlap. *)
    val offset = index * (length references div thread_count)
    val order =
      List.drop (references, offset) @ List.take (references, offset)
    fun run round =
      if round = round_count then ()
      else (List.app (check round) order; run (round + 1))
  in
    run 0;
    {finished = !finished, cut = !cut, wrong = !wrong, names = !names}
  end

val reports =
  let
    val slots = List.tabulate (thread_count, fn _ => ref NONE)
    fun start (index, slot) =
      fork (fn () => slot := SOME (worker index : report))
    val threads = Lib.mapi (fn i => fn slot => start (i, slot)) slots
    val _ = List.app Standard_Thread.join threads
  in
    map (fn slot => valOf (!slot)) slots
  end

fun total count = foldl (fn (r : report, sum) => count r + sum) 0 reports
val finished = total #finished
val cut = total #cut
val wrong = List.concat (map #wrong reports)
val names = List.concat (map #names reports)
val distinct =
  Redblackset.numItems
    (Redblackset.addList (Redblackset.empty String.compare, names))

val _ =
  print
    (Int.toString thread_count ^ " threads, " ^
     Int.toString round_count ^ " rounds of " ^
     Int.toString (length problems) ^ " goals: " ^
     Int.toString finished ^ " tries finished, " ^ Int.toString cut ^
     " cut by their limit, " ^ Int.toString (length wrong) ^
     " differing from the tactic alone\n" ^
     Int.toString (length names) ^ " Skolem names taken, " ^
     Int.toString distinct ^ " distinct\n")

val _ = tprint "every finished try gives its single-thread result"
val _ =
  if null wrong then OK ()
  else die (String.concatWith "\n" (List.take (wrong, Int.min (20,
              length wrong))))

val _ = tprint "the limits cut some tries"
val _ = if cut > 0 then OK () else die "no try was cut"

val _ = tprint "no Skolem name is handed out twice"
val _ =
  if distinct = length names then OK ()
  else die (Int.toString (length names - distinct) ^ " repeats")

val _ = tprint "each thread derives the constructor pairs it is charged for"
val _ =
  if #2 own = 0 andalso own_after = 0 andalso
     List.all (fn count => count > 0) others
  then OK ()
  else die ("derived again: " ^ Int.toString (#2 own) ^
            ", after other threads: " ^ Int.toString own_after ^
            ", on new threads: " ^
            String.concatWith "," (map Int.toString others))
