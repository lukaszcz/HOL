structure benchLinarith =
struct

open HolKernel autoSeedTheory

val commit = "f7e02b7e"

fun lookup number goals =
  case List.find (fn (item, _, _) => item = number) goals of
      SOME (_, _, goal) => goal
    | NONE => raise Fail ("missing Arith_Examples goal " ^
                          Int.toString number)

val carrier_goals =
  [(2, “(i:int) <= int_max i j”),
   (4, “int_min i j <= (i:int)”),
   (6, “int_min (i:int) j <= int_max i j”),
   (8, “int_min (i:int) j + int_max i j = i + j”),
   (10, “(i:int) < j ==> int_min i j < int_max i j”),
   (11, “(0:int) <= ABS i”),
   (12, “(i:int) <= ABS i”),
   (13, “ABS (ABS (i:int)) = ABS i”),
   (19, “(x:int) < y ==> x - y < 0”),
   (20,
    “Num (int_max ((i:int) + j) 0) <=
     Num (int_max i 0) + Num (int_max j 0)”),
   (21, “(i:int) < j ==> Num (int_max (i - j) 0) = 0”),
   (27, “(i:int) % 42 <= 41”),
   (28, “-(i:int) * 1 = 0 ==> i = 0”),
   (29,
    “(0:int) < ABS i /\ ABS i * 1 < ABS i * j ==>
     1 < ABS i * j”),
   (50, “(0:int) < 1”),
   (52, “(47:int) + 11 < 8 * 15”),
   (53,
    “(a:num) <> b /\ (i:int) <> j /\ a < 2 /\ b < 2 ==>
     a + b <= Num (int_max (ABS i) (ABS j))”),
   (54,
    “(i:int) <> j /\ (a:num) <> b /\ a < 2 /\ b < 2 ==>
     a + b <= Num (int_max (ABS i) (ABS j))”)]

fun goal number =
  case List.find (fn (item, _) => item = number) carrier_goals of
      SOME (_, result) => result
    | NONE => lookup number linarithCorpus.core_arith_examples

fun entry number line representative : benchLib.source_goal =
  {id = "linarith_L" ^ Int.toString line, goal = goal number,
   source_method = "by linarith",
   provenance =
     {file = "src/HOL/ex/Arith_Examples.thy", line = line,
      commit = commit},
   representative = representative}

(* Goals whose translation is aconv-identical to an earlier goal's, each
   with that goal: goal 32 is goal 30 once Isabelle's meta equality is
   translated, and goal 34 is goal 33 once Isabelle's premise brackets
   become a conjunction.  They carry no goal of their own. *)
val collapsed_goals = [(32, 30), (34, 33)]

(* Goals 22, 23, 25, and 26 use an additional split fact; goals 47 and
   48 are oops examples; collapsed_goals lists the rest. *)
val source_index =
  [(1, 35), (2, 38), (3, 41), (4, 44), (5, 47), (6, 50),
   (7, 53), (8, 56), (9, 59), (10, 62), (11, 65), (12, 68),
   (13, 71), (14, 76), (15, 79), (16, 82), (17, 85),
   (18, 88), (19, 91), (20, 94), (21, 97), (24, 111),
   (27, 124), (28, 127), (29, 130), (30, 136), (31, 139),
   (33, 148), (35, 157), (36, 160), (37, 163),
   (38, 166), (39, 169), (40, 172), (41, 175), (42, 178),
   (43, 181), (44, 184), (45, 187), (46, 190), (49, 215),
   (50, 218), (51, 221), (52, 224), (53, 229), (54, 235)]

fun representative number =
  List.exists (equal number) [1, 3, 5, 19]

(* PresburgerEx.thy's one [arith] proof. *)
val presburger_ex_arith : benchLib.source_goal =
  {id = "presburger_L102",
   goal =
     ``x3 = ABS x2 - x1 ==> x4 = ABS x3 - x2 ==>
       x5 = ABS x4 - x3 ==> x6 = ABS x5 - x4 ==>
       x7 = ABS x6 - x5 ==> x8 = ABS x7 - x6 ==>
       x9 = ABS x8 - x7 ==> x10 = ABS x9 - x8 ==>
       x11 = ABS x10 - x9 ==> x1 = x10 /\ x2 = (x11 : int)``,
   source_method = "by arith",
   provenance =
     {file = "src/HOL/ex/PresburgerEx.thy", line = 102, commit = commit},
   representative = false}

(* PresburgerEx.thy's [by presburger] proofs, each at its lemma's line.
   The lemmas at lines 14 and 64 state lines 12's and 61's again,
   letter for letter, and are not repeated.  The two
   [apply (presburger elim) oops] at lines 50 and 57 prove nothing and
   are not goals.  Free variables stay free, as in the source, and
   premise brackets become curried implications, as at line 102. *)
val presburger_ex_goals =
  [(11,
    ``!m n ja ia.
        ~(m <= j) ==> ~((n:num) <= i) ==> (e:num) <> 0 ==> SUC j <= ja ==>
        ?m. !ja ia. m <= ja ==> (if j = ja /\ i = ia then e else 0) = 0``),
   (12,
    ``(0:num) < emBits MOD 8 ==>
      8 + emBits DIV 8 * 8 - emBits = 8 - emBits MOD 8``),
   (17, ``(!y:int. 3 int_divides y) ==> !x:int. b < x ==> a <= x``),
   (20,
    ``!(y:int) (z:int) (n:int).
        3 int_divides z ==> 2 int_divides y ==>
        (?x:int. 2 * x = y) /\ (?k:int. 3 * k = z)``),
   (24,
    ``!(y:int) (z:int) n.
        SUC (n:num) < 6 ==> 3 int_divides z ==> 2 int_divides y ==>
        (?x:int. 2 * x = y) /\ (?k:int. 3 * k = z)``),
   (28, ``!x:num. ?y:num. 0n <= 5 ==> y = 5 + x``),
   (32, ``!x:num. ?y:num. y = 5 + x \/ x DIV 6 + 1 = 2``),
   (35, ``?x:int. 0 < x``),
   (38, ``!(x:int) y. x < y ==> 2 * x + 1 < 2 * y``),
   (41, ``!(x:int) y. 2 * x + 1 <> 2 * y``),
   (44, ``?(x:int) y. 0 < x /\ 0 <= y /\ 3 * x - 5 * y = 1``),
   (47, ``~(?(x:int) (y:int) (z:int). 4 * x + -6 * y = 1)``),
   (54, ``~(?x:int. F)``),
   (61, ``!x:int. 2 int_divides x ==> ?y:int. x = 2 * y``),
   (67, ``!x:int. 2 int_divides x <=> ?y:int. x = 2 * y``),
   (70, ``!x:int. (2 int_divides x <=> !y:int. x <> 2 * y + 1)``),
   (73,
    ``~(!x:int.
          ((2 int_divides x <=> !y:int. x <> 2 * y + 1) \/
           (?(q:int) (u:int) i. 3 * i + 2 * q - u < 17)) ==>
          0 < x \/ ~(3 int_divides x) /\ x + 8 = 0)``),
   (79,
    ``~(!i:int.
          4 <= i ==> ?x y. 0 <= x /\ 0 <= y /\ 3 * x + 5 * y = i)``),
   (82,
    ``!i:int. 8 <= i ==> ?x y. 0 <= x /\ 0 <= y /\ 3 * x + 5 * y = i``),
   (85,
    ``?j:int. !i. j <= i ==>
        ?x y. 0 <= x /\ 0 <= y /\ 3 * x + 5 * y = i``),
   (88,
    ``~(!j (i:int).
          j <= i ==> ?x y. 0 <= x /\ 0 <= y /\ 3 * x + 5 * y = i)``),
   (91, ``(?m:num. n = 2 * m) ==> (n + 1) DIV 2 = n DIV 2``)]

fun presburger_entry (line, goal) : benchLib.source_goal =
  {id = "presburger_L" ^ Int.toString line, goal = goal,
   source_method = "by presburger",
   provenance =
     {file = "src/HOL/ex/PresburgerEx.thy", line = line,
      commit = commit},
   representative = false}

val raw_goals =
  map
    (fn (number, line) => entry number line (representative number))
    source_index @
  [presburger_ex_arith] @
  map presburger_entry presburger_ex_goals

val goals = benchDerive.prepare "linarith" raw_goals

val shortfalls : benchLib.shortfall list = []

fun run level =
  benchLib.run_corpus_family
    {family = "linarith", goals = goals, shortfalls = shortfalls,
     budget = benchLib.default_budget,
     battery = [benchLib.Auto, benchLib.Aesop], level = level}

end
