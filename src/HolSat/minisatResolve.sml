
structure minisatResolve = struct

local

open Globals Parse HolKernel
open Array boolSyntax boolTheory Drule Conv Rewrite
open satCommonTools dimacsTools satTheory


in

(* One switch is shared with minisatProve's opt-in HolSatLib profile. *)
val {get = sat_profile, flag = sat_profile_flag, ...} =
    HOLFlags.create_btrace ({group = "HolSatLib", name = "profile"}, false)
fun profile_stage name action input =
    if sat_profile () then
      Profile.profile_with_exn_name ("HolSat(" ^ name ^ ")") action input
    else action input
(* One environment check per call; when disabled, messages are never
   constructed (no per-message RTS call or formatting). *)
fun sat_tracer () =
    if OS.Process.getEnv "HOL4_SAT_TRACE" = SOME "1" then
      (fn message => (Feedback.HOL_MESG ("HOL SAT: " ^ message ());
                      TextIO.flushOut TextIO.stdOut))
    else (fn _ => ())
val replay_counts = ThreadCell.new (fn () => ([] : (string * int) list))
fun count name amount =
    if not (sat_profile ()) then () else
      let val prior = case List.find (fn (saved, _) => saved = name)
          (!(replay_counts ())) of SOME (_, value) => value | NONE => 0 in
        replay_counts () := (name, prior + amount) ::
          List.filter (fn (saved, _) => saved <> name) (!(replay_counts ()))
      end
fun reset_replay_counts () = replay_counts () := []
fun get_replay_counts () = !(replay_counts ())

fun l2hh (h0::h1::t) = (h0,h1,t)
  | l2hh _ = raise Match

(*+1 because minisat var numbers start at 0,SatLib at 1*)
fun trace_variable sva n =
    Array.sub (sva,n+1)
    handle Subscript => failwith("mk_sat_var"^(int_to_string (n+1))^"\n")

fun mk_sat_var lfn sva n =
    let val rv = trace_variable sva n
    in rbapply lfn rv handle NotFound => rv end

fun mk_resolution_var _ sva n = trace_variable sva n

type root_context =
  {conjunction : term,
   projections : thm array,
   assumption : thm Portable.HOLSusp.susp}

val empty_root_context : root_context =
    {conjunction = T, projections = Array.array (0, TRUTH),
     assumption = Portable.HOLSusp.delay (fn () => ASSUME T)}

fun balanced_array empty leaf join clauses =
    let
      fun build start count =
          if count = 1 then leaf (Array.sub (clauses, start))
          else
            let val half = count div 2 in
              join (build start half, build (start + half) (count - half))
            end
      val count = Array.length clauses
    in if count = 0 then empty else build 0 count end

fun balanced_clause_proof clauses =
    balanced_array TRUTH snd (fn (left, right) => CONJ left right) clauses

local
fun make_root_context eager clauseth =
    let
      val conjunction = balanced_array T fst mk_conj clauseth
      val count = Array.length clauseth
      val projections = Array.array (count, TRUTH)
      (* Sparse traces may never request a projection. *)
      val assumption = Portable.HOLSusp.delay (fn () => ASSUME conjunction)
      (* The proof log indexes the original clauses. Follow the same splits
         as balanced_array to store their projections in that order. *)
      fun collect start count theorem =
          if count = 1 then Array.update (projections, start, theorem)
          else
            let val half = count div 2 in
              collect start half (CONJUNCT1 theorem);
              collect (start + half) (count - half) (CONJUNCT2 theorem)
            end
      val _ = if eager andalso count <> 0
              then collect 0 count (Portable.HOLSusp.force assumption)
              else ()
    in {conjunction = conjunction, projections = projections,
        assumption = assumption} end

fun root_projection ({projections,assumption,...} : root_context) index =
    let
      val cached = Array.sub (projections,index)
      fun project start count th =
          if count = 1 then th
          else
            let val half = count div 2
                val mid = start + half
            in if index < mid then project start half (CONJUNCT1 th)
               else project mid (count - half) (CONJUNCT2 th)
            end
    in
      (* Only the sparse context leaves unrequested entries as TRUTH. *)
      if not (Portable.pointer_eq (cached,TRUTH)) then cached
      else
        let val th = project 0 (Array.length projections)
                       (Portable.HOLSusp.force assumption)
        in Array.update (projections,index,th); th end
    end

val A = mk_var("A",bool)
val B = mk_var("B",bool)
val AND_INV_IMP2 = SPEC_ALL AND_INV_IMP
(* The dual clause always concludes an implication to F. *)
val NEGATED_LAST_LITERAL =
    LAND_CONV NOT_NOT_CONV (mk_imp (mk_neg (mk_neg A), F))
in
fun root_context clauseth = make_root_context true clauseth
fun sparse_root_context clauseth = make_root_context false clauseth

(* let
     - xi denote cnf definition variables such that pi is the rhs of the
       definition
     - clauseth[i] gives i'th clause of CNF, as a pair (t,[tm] |- t')
   where t = (x0 \/ ... \/ xn) and t' = (p0 \/ ... \/ pn),
   i.e. the "expanded" t
*)
local
fun root_entry clauseth orc ci =
    Array.sub (clauseth,orc)
    handle Subscript => failwith("dualise"^(int_to_string (ci))^"\n")

fun dualise_entry lfn roots orc (t1,th1) =
    let
      fun dualise' th =
          let
            val c = rand (land (concl th))
          in
            if is_disj c then
              let val (d0,d1) = dest_disj c
                  val th1 =
                      if is_neg d0
                      then EQ_MP (INST [A |-> dest_neg d0,B |-> d1] OR_DUAL3) th
                      else EQ_MP (INST [A|->d0,B |-> d1] OR_DUAL2) th
              in dualise' (UNDISCH th1) end
            else
              UNDISCH (if is_neg c
                       then EQ_MP (INST [A |-> dest_neg c]
                                       NEGATED_LAST_LITERAL) th
                       else MP (INST [A |-> c] AND_INV2) th)
            end
        val res =
            if RBM.numItems lfn = 0 then
              (* original problem in CNF, so th1 is [tm] |- t *)
              let val th2 = MP (INST [A|->t1] AND_INV_IMP2) th1
                               (*[tm] |- ~t ==> F*)
              in dualise' th2 end
            else
              let
                  val root = root_projection roots orc
                  val th2 = MP (INST [A|->t1] AND_INV_IMP2) root
                  (* All compact clauses are projections of one balanced CNF
                     assumption.  Resolution therefore carries one shared
                     hypothesis instead of accumulating one per root. *)
              in dualise' th2 end
     in res end
in
fun dualise lfn roots orc clauseth ci =
    dualise_entry lfn roots orc (root_entry clauseth orc ci)

(* Retain one root beyond the last-use releases. Public replay callers may
   update the clause array, so validate the entry itself on every hit. *)
fun cached_root_preparation lfn roots clauseth cl =
    let
      val last_origin = ref ~1
      val last_entry = ref (T,TRUTH)
      val last_dual = ref TRUTH
      fun prepare orc ci =
          let
            val entry = root_entry clauseth orc ci
            val th =
                if orc = !last_origin andalso
                   Portable.pointer_eq (entry,!last_entry) then !last_dual
                else
                  let val dual = dualise_entry lfn roots orc entry
                  in last_origin := orc; last_entry := entry;
                     last_dual := dual; dual end
          in Dynarray.update (cl,ci,th) end
    in prepare end
end

fun finish_compact_cnf_with prove_premise conjunction lfn th =
    if RBM.numItems lfn = 0 then th
    else
      let
        val sat_trace = sat_tracer ()
        fun trace message = sat_trace (fn () => "finish " ^ message)
        val _ = trace "discharge start"
        val discharged = profile_stage "replay-finish/discharge"
          (DISCH conjunction) th
        val _ = trace "discharge done"
        val insts = RBM.foldl
          (fn (variable, term, result) =>
            (variable |-> term) :: result) [] lfn
        val _ = sat_trace (fn () => "finish instantiate start count=" ^
          Int.toString (List.length insts))
        val instantiated = profile_stage "replay-finish/instantiate"
          (INST insts) discharged
        val _ = trace "instantiate done"
        val _ = trace "premise start"
        val premise =
            profile_stage "replay-finish/premises" prove_premise ()
        val _ = trace "premise done"
        val result = profile_stage "replay-finish/apply"
          (MP instantiated) premise
        val _ = trace "MP done"
      in result end

fun finish_compact_cnf conjunction lfn clauseth =
    finish_compact_cnf_with (fn () => balanced_clause_proof clauseth)
      conjunction lfn

fun finish_resolution ({conjunction, ...} : root_context) =
    finish_compact_cnf conjunction
end

(* convert clause term to dualised thm form on first use *)
fun prepareRootClause lfn roots orc clauseth cl ci =
    let
        val th = dualise lfn roots orc clauseth ci
        val _ = Dynarray.update(cl,ci,th)
     in th end

(* will return clause thm at index ci *)
fun getClause cl ci = Dynarray.sub(cl,ci)
    handle Subscript => failwith("getClause"^(int_to_string (ci))^"\n")

(* ground resolve clauses c0 and c1 on v,
   where v is the only var that occurs with opposite signs in c0 and c1 *)
(* if n0 then v negated in c0 (but remember we are working with dualised
   clauses)*)
fun resolve v n0 rth0 rth1 =
    let
        val th' = if n0 then DISCH v rth0 else DISCH v rth1
        val th = PROVE_HYP th' (if n0 then rth1 else rth0)
     in th end

val counter = ThreadCell.new (fn () => 0)

local
(* resolve c0 against c1 wrt v *)
fun resolve_clause steps lfn sva cl piv rth0 c1i =
    let
      val rth1 = getClause cl c1i
      (* piv is the pivot lit in c1i. if piv mode 2 = 0, then must be
         negated in c0i *)
      val n0 = (piv mod 2 = 0)
      val v = mk_resolution_var lfn sva (piv div 2)
      val rth  = resolve v n0 rth0 rth1
      val _ = steps := !steps + 1
      val _ =
        if !steps mod 50000 = 0 then
          sat_tracer () (fn () =>
            "resolution steps=" ^ Int.toString (!steps))
        else ()
    in rth end
in

fun resolveClause lfn sva cl piv rth0 c1i =
    resolve_clause (counter ()) lfn sva cl piv rth0 c1i

fun resolveChain lfn sva cl (nl,lnl) rci =
    let val ((_,c0i),(vi,c1i),nlt) = l2hh nl
        val r0 = getClause cl c0i
        val resolve_step = resolve_clause (counter ()) lfn sva cl
        val r1 = resolve_step vi r0 c1i
        val res = List.foldl (fn ((vi,ci),th) =>
                                 resolve_step vi th ci) r1 nlt
        (* This diagnostic counts surviving literals and the root context
           together because dual clauses carry both as hypotheses. *)
        val _ = if not (sat_profile ()) then () else
          count "derived-dual-hypotheses" (HOLset.numItems (hypset res))
        val _ = Dynarray.update(cl,rci,res)
    in () end
end

end
end
