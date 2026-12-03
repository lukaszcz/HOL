structure satTools = struct

local

open Lib boolLib Globals Parse Term Type Thm Drule Psyntax Conv Feedback
open SatSolvers satCommonTools satTheory

in

infix |->;

(*
** Use Binaryset to encode mapping between HOL variable names
** and DIMACS  variable numbers as a set of string*int pairs.
*)

(* Functions for parsing the output of SAT solvers *)

(*
** substringContains s ss
** tests whether substring ss contains string s
*)

fun substringContains s ss =
    not(Substring.isEmpty(snd(Substring.position s ss)));

(*
** parseSat (s1,s2) ss
** returns a list of numbers corresponding to the tokenised
** substring of ss (tokenised wrt Char.isSpace) that starts immediately
** after the first occurrence of s1 and ends just before the first
** occurrence of s2 that is after the first occurrence of s1
*)

local
fun fold_sat step initial (s1,s2) ss =
 let val (_,start) = Substring.position s1 ss
     val rest = Substring.triml (String.size s1) start
     val (numbers,_) = Substring.position s2 rest
     val (source,offset,length) = Substring.base numbers
     val limit = offset + length
     fun getc i =
         if i < limit then SOME (String.sub (source,i),i+1) else NONE
     val scan = Int.scan StringCvt.DEC getc
     fun skip_space i =
         if i < limit andalso Char.isSpace (String.sub (source,i)) then
           skip_space (i+1)
         else i
     (* Int.fromString accepts an integer prefix. Skip any remainder of
        that token before scanning the next integer. *)
     fun skip_suffix i =
         if i < limit andalso not (Char.isSpace (String.sub (source,i))) then
           skip_suffix (i+1)
         else i
     fun loop i acc =
         let val start = skip_space i in
           if start = limit then acc
           else
             let val (number,next) = valOf (scan start)
             in loop (skip_suffix next) (step (number,acc)) end
         end
 in loop offset initial end
 handle e => if dimacsTools.is_terminal e then raise e
             else failwith("parseSat");
in

fun parseSat markers output = List.rev (fold_sat (op ::) [] markers output)

fun isSuccess s = Process.isSuccess s

(*
** invokeSat solver t
** invokes solver on t and returns SOME s (where s is the satisfying instance
** as a string of integers) or NONE, if unsatisfiable
*)

(* Optional coarse benchmark observations of the actual secondary solver.
   Default NONE leaves the old command path literal. *)
type solver_statistics = {external_calls : int,internal_calls : int}
local
type solver_meter = {external_calls : int ref,internal_calls : int ref}
val solver_meter : unit -> solver_meter option ref =
  ThreadCell.new (fn () => NONE)
in
fun with_solver_statistics action =
  let
    val _ = case !(solver_meter ()) of NONE => () | SOME _ =>
      raise Feedback.mk_HOL_ERR "satTools" "with_solver_statistics"
        "observation reentry"
    val fields : solver_meter =
      {external_calls = ref 0,internal_calls = ref 0}
    val _ = solver_meter () := SOME fields
    val result = Exn.capture action ()
    val _ = solver_meter () := NONE
    val observed : solver_statistics =
      {external_calls = !(#external_calls fields),
       internal_calls = !(#internal_calls fields)}
  in (Exn.release result,observed) end
fun count_call field =
    case !(solver_meter ()) of NONE => ()
       | SOME fields => let val r = field fields in r := !r + 1 end
fun make_solver_tmp () =
    let val base = OS.FileSys.tmpName ()
        val dir = base ^ ".d"
    in (Posix.FileSys.mkdir (dir,Posix.FileSys.S.irwxu); (base,dir))
       handle e => (dimacsTools.clean_files [base]; Exn.reraise e)
    end

fun remove_solver_tmp (base,dir) =
    let
      fun drain retries =
        (dimacsTools.clean_files
           (map (fn file => OS.Path.concat (dir,file)) (Portable.listDir dir));
         OS.FileSys.rmDir dir
         handle e as OS.SysErr (_,SOME code) =>
           (* A create already in progress when the group was killed can
              complete after the directory was read. *)
           if code = Posix.Error.notempty andalso retries > 0
           then drain (retries-1) else raise e)
    in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files [base])
         drain 2
    end

fun run_minisat command =
    let
      fun quote s = "'" ^ String.translate
        (fn #"'" => "'\\''" | c => str c) s ^ "'"
      val cleaned = ref (Exn.Res ())
      val status = Portable.bracket make_solver_tmp
        (fn tmp => cleaned := Exn.capture remove_solver_tmp tmp)
        (fn (_,dir) =>
          SatProcess.system ("export TMPDIR=" ^ quote dir ^ "; " ^ command))
    in Exn.release (!cleaned); status end

fun sat_sysl name command =
    (count_call #external_calls;
     if Systeml.isUnix andalso name = getSolverName minisatp
     then run_minisat command
     else SatProcess.system command)
fun observed_internal_solver action =
    (count_call #internal_calls; action ())
end

local
fun invoke_sat parse sat_solver infile =
 let
   val (name,executable,notime_run,only_true,failure_string,start_string,
        end_string) =
       (getSolverName sat_solver,getSolverExe sat_solver,
        getSolverRun sat_solver, getSolverTrue sat_solver,
        getSolverFail sat_solver, getSolverStart sat_solver,
        getSolverEnd sat_solver)
   val outfile    = infile ^ "." ^ name
   val run_cmd    = notime_run executable (infile,outfile)
   val code       = sat_sysl name run_cmd
   val _          = if isSuccess code orelse
                       (name="minisat" orelse name="minisatp")
                    then () (* minisat returns non-std exit code on success *)
                    else print("Warning:\n Process.system reports failure \
                               \signal returned by\n " ^ run_cmd ^ "\n")
   val ins        = TextIO.openIn outfile
   val sat_res_ss = Substring.full
     (dimacsTools.with_cleanup (fn () => TextIO.closeIn ins)
        TextIO.inputAll ins)
   val result     = substringContains failure_string sat_res_ss
 in
  if result
   then NONE
   else
    SOME (parse only_true (start_string,end_string) sat_res_ss)
 end
handle e as Io _ => if dimacsTools.is_terminal e then raise e else NONE

fun reported_numbers limit numbers =
  let
    fun in_range n = n > 0 andalso n < limit
    fun at_least 0 _ = true
      | at_least _ [] = false
      | at_least n (_ :: rest) = at_least (n-1) rest
  in
    (* DIMACS headers can overstate the number of used variables. Keep the
       sparse representation for small reports and for nonstandard indices. *)
    if at_least (limit div 8) numbers andalso List.all in_range numbers then
      let
        val present = Word8Array.array (limit,0w0)
        val _ = List.app (fn n => Word8Array.update (present,n,0w1)) numbers
      in fn n => in_range n andalso Word8Array.sub (present,n) <> 0w0 end
    else
      let val present = Redblackset.fromList Int.compare numbers
      in fn n => Redblackset.member (present,n) end
  end
in

fun invokeSat_result model =
  invoke_sat (fn only_true => fn markers => fn output =>
    model only_true (parseSat markers output))

fun invokeSat_model sat_solver svm sva infile =
  let
    fun complete svm numbers =
      let
        (* Keep the reported numbers verbatim for literal conversion.
           Only an exact DIMACS number excludes a variable from completion. *)
        val reported = reported_numbers (Array.length sva) numbers
        val missing = dimacsTools.SVM.foldr
          (fn (_,(_,n),rest) =>
            if reported n then rest else ~n :: rest)
          [] (snd svm)
      in if null missing then numbers else numbers @ missing end
    fun model _ numbers =
      map (dimacsTools.intToLiteral sva)
        (case svm of NONE => numbers | SOME vars => complete vars numbers)
  in invokeSat_result model sat_solver infile end

fun invokeSat sat_solver tm vc nr svm sva infile =
  invokeSat_model sat_solver
    (if getSolverTrue sat_solver then SOME svm else NONE) sva infile

(* Keep parsing and variable-number validation for proof-only SAT answers.
   Missing variables for only_true solvers come from the valid DIMACS map;
   completing that assignment is only needed when returning a model. *)
fun invokeSat_status sat_solver sva infile =
  let
    val limit = Array.length sva
    fun check (number,NONE) =
          if number <= ~limit orelse number >= limit then SOME number else NONE
      | check (_,invalid) = invalid
    (* Finish scanning before reporting a bad index so parse errors still
       take precedence. Let the original lookup report the first bad index. *)
    fun status _ markers output =
        case fold_sat check NONE markers output of
            NONE => ()
          | SOME number =>
              ignore (dimacsTools.lookup_sat_num sva (abs number))
  in invoke_sat status sat_solver infile end

end
end

(*
** satCheck [l1,...,ln] t
** attempts to prove (l1 /\ ... /\ ln) ==> t
** if it succeeds then the theorem is returned, else
** exception satCheckError is raised
*)

exception satCheckError;

local
(* Use the same template substitution as SUBST_CONV, with an ordered set
   to keep the last equality for duplicate atoms in large models. *)
fun substitute_model model t =
    let
      fun project premise left = if left then CONJUNCT1 premise else premise

      fun retain premise left atom implication
          (state as (seen,placeholders,replacements)) =
          let
            (* Test for a new atom with a single tree traversal. *)
            val seen' = HOLset.add (seen,atom)
          in
            if HOLset.numItems seen' = HOLset.numItems seen then state
            else
              let
                val equality = MP (SPEC atom implication) (project premise left)
                val variable = genvar (type_of atom)
              in
                (seen', (atom |-> variable) :: placeholders,
                 (variable |-> equality) :: replacements)
              end
          end
      (* Descend right first so the last assignment wins. Keep each leaf's
         projection deferred until its assignment is needed. *)
      fun collect literal premise left state =
          if is_comb literal then
            let val (operator,operand) = dest_comb literal in
              if is_comb operator andalso
                 Term.same_const boolSyntax.conjunction (rator operator) then
                let val th = project premise left
                    val right = CONJUNCT2 th
                    val state' = collect operand right false state
                in collect (rand operator) th true state' end
              else if Term.same_const boolSyntax.negation operator then
                retain premise left operand EQF_Imp1 state
              else retain premise left literal EQT_Imp1 state
            end
          else retain premise left literal EQT_Imp1 state
      val (_,placeholders,replacements) =
          collect (concl model) model false (Term.empty_tmset,[],[])
    in SUBST replacements (mk_eq (t,Term.subst placeholders t)) (REFL t) end

in
fun satCheck model t =
   let
      val mtm  = list_mk_conj model (*  (l1 /\ ... /\ ln) *)
      val th1  = ASSUME mtm (* l1 /\ ... /\ ln |- l1 /\ ... /\ ln *)
      val th2 = substitute_model th1 t
                (* l1 /\ ... /\ ln |- t = t[l1/T,...] *)
      val th3 = CONV_RULE (RHS_CONV computeLib.EVAL_CONV) th2
                (* l1 /\ ... /\ ln |- t = T *)
      val th4 = EQT_ELIM th3 (* l1 /\ ... /\ ln |- t *)
   in
      DISCH mtm th4 (* |- l1 /\ ... /\ ln ==> t *)
   end
   handle Interrupt => raise Interrupt
        | HOL_ERR herr =>
            if top_function_of herr = "EQT_ELIM" andalso is_neg t then
                 (UNDISCH (EQF_ELIM (REWRITE_CONV [] t))
                  handle HOL_ERR _ => raise satCheckError)
            else raise satCheckError
        | otherwise => if dimacsTools.is_terminal otherwise
                       then raise otherwise else raise satCheckError;

end
end
end
