
structure dimacsTools = struct

local

open Lib boolLib Globals Parse Term Type Thm Drule Conv Feedback
open satCommonTools


in

(* Resource scopes preserve the first exception, including terminal ones.
   A failed cleanup must not replace an exception from the protected action. *)
fun with_cleanup cleanup action input =
    let val result = Exn.capture action input
        val cleaned = Exn.capture cleanup ()
    in case result of
           Exn.Exn _ => Exn.release result
         | Exn.Res value => (Exn.release cleaned; value)
    end

fun is_terminal e =
    case e of
        Interrupt => true
      | Timeout.TIMEOUT _ => true
      | IO.Io {cause,...} => is_terminal cause
      | _ => false

(* Removal remains best-effort for ordinary filesystem errors.  Even if a
   terminal exception occurs, attempt every removal before re-raising it. *)
fun clean_files paths =
    let fun remove path =
            OS.FileSys.remove path
            handle e => if is_terminal e then raise e else ()
        fun loop [] result = Exn.release result
          | loop (path::rest) result =
              let val removed = Exn.capture remove path
              in loop rest (case result of Exn.Exn _ => result
                                          | Exn.Res _ => removed)
              end
    in loop paths (Exn.Res ()) end

(*
** DIMACS-variable bookkeeping.  The mapping from HOL variables to
** DIMACS variable numbers is threaded through the conversion
** functions as a pair (svm, sva):
**
**   svm = (int, (term, term * int) Redblackmap.dict)
**     - first component is the next available DIMACS number;
**     - second component maps each HOL variable t to (t, n), with
**       n the assigned positive number.  Sign of literals is
**       carried separately at the call site (see literalToInt),
**       not in this map.
**   sva : term Array.array
**     Reverse map from DIMACS number to HOL term, used by
**     lookup_sat_num.
**
** A fresh (svm, sva) pair is built per translation: DIMACS variable
** numbers must form an initial segment of {1, 2, 3, ...} (some
** solvers reject gaps), so reuse across translations is unsafe.
** Numbering starts at 1 because 0 is the DIMACS clause separator.
*)

structure SVM = Redblackmap

val var_to_string = fst o dest_var

fun rbmcomp (t0,t1) =
    Term.compare(t0,t1)
    handle Out_of_memory => (print "rbmcomp\n"; raise Out_of_memory)



(*
** Lookup the var number corresponding to a +ve literal s, possibly extending
   sat_var_map
*)

fun set_sat_var sva (c,s) =
    Array.update (sva,c,s)
    handle Subscript =>
      failwith ("lookup_sat_varError: " ^ term_to_string s ^ "::" ^
                Int.toString c ^ "\n")

fun lookup_sat_var svm sva s =
 let val (c,svm1) = svm
     val respeek = SVM.peek(svm1,s)
 in
   case respeek of
       SOME(_,n) => (n,svm)
     | NONE      =>
       let val svm2 = SVM.insert(svm1,s,(s,c))
           val svm' = (c+1,svm2)
           val _    = set_sat_var sva (c,s)
       in (c,svm')
       end
 end;

(*
** Lookup the +ve lit corresponding to a var number
*)
fun lookup_sat_num sva n =
    Array.sub(sva,n)
    handle Subscript =>
           failwith ("lookup_sat_numError: "^(int_to_string n)^"\n")


(*
** Show sat_var_map as a list of its elements
*)

fun showSatVarMap svm =
 let val (c,st) = svm
 in
  (c, List.map snd (SVM.listItems st))
 end;

(*
** Print a term showing types
*)

val print_all_term = HOLFlags.with_bflags[(show_types,true)]print_term;

(*
** Convert a literal to a (bool * integer) pair, where
** the boolean is true iff the literal is negated,
** if necessary extend sat_var_map
*)

exception literalToIntError;
local
fun number_atom svm sva negative atom =
    let val (number,svm') = lookup_sat_var svm sva atom
    in ((negative,number),svm') end

fun check_literal_type literal negative atom =
    if type_of atom = bool then ()
    else
      (print "``"; print_all_term literal;
       print (if negative then "`` is not a literal"
              else "``\n is not a clause or literal\n");
       raise literalToIntError)

fun number_literal svm sva literal negative atom =
    (check_literal_type literal negative atom;
     number_atom svm sva negative atom)
in
fun literalToInt svm sva literal =
    if is_comb literal then
      let val (operator,operand) = dest_comb literal in
        if same_const negation operator then
          number_literal svm sva literal true operand
        else number_literal svm sva literal false literal
      end
    else number_literal svm sva literal false literal

(*
** Convert an integer (a possibly negated var number) to a literal,
** raising lookup_sat_numError if the absolute value of
** the integer isn't in sat_var_map
*)
fun intToLiteral sva n =
    let val t = lookup_sat_num sva (abs n)
    in if n>=0 then t else mk_neg t end

(*
** termToDimacs t
** checks t is CNF of the form
**  ``(v11 \/ ... \/ v1p) /\ (v21 \/ ... \/ v2q) /\ ... /\ (vr1 \/ ... \/vrt)``
** where vij is a literal, i.e. a boolean variable or a negated
** boolean variable.
** If t is such a CNF then termToDimacs t returns a list of lists of integers
** [[n11,...,n1p],[n21,...,n2q], ... , [nr1,...,nrt]]
** If vij is a boolean variable ``v`` then nij is the entry
** for v in sat_var_map. If vij is ``~v``, then nij is the negation
** of the entry for v in sat_var_map
** N.B. Definition of termToDimacs processes last clause first,
**      so variables are not numbered in the left-to-right order.
**      Not clear if this matters.
*)
(* FIXME: if is_cnf, then assume the .cnf file is already present, and use
   that *)
fun termToDimacs0 svm sva t =
    foldr
    (fn (c,(d,svm)) =>
        let val (l,svm') = (foldr (fn (p,(d,svm)) =>
                                      let val (n,svm') = literalToInt svm sva p
                                      in (n::d,svm') end) ([],svm)
                                  (strip_disj c))
        in (l :: d,svm') end)
            ([],svm)
            (strip_conj t)

(*
** reference containing prefix used to make variables from numbers
** when reading DIMACS
*)
val prefix = ref "v";

fun intToPrefixedLiteral n =
 if n >= 0
  then mk_var(((!prefix) ^ Int.toString n), Type.bool)
  else mk_neg(mk_var(((!prefix) ^ Int.toString(Int.abs n)), Type.bool));

(*
** buildClause [n1,...,np] builds
** ``(!prefix)np /\ ... /\ (!prefix)n1``
** Raises exception Empty on the empty list
*)

local
fun build_clause literal l =
    List.foldl (fn (n,t) => mk_disj(literal n,t))
      (literal (hd l)) (tl l)
in
val buildClause = build_clause intToPrefixedLiteral
val buildMappedClause = build_clause o intToLiteral

(*
** dimacsToTerm l
** converts a list of integers
** [n11,...,n1p,0,n21,...,n2q,0, ... , 0,nr1,...,nrt,0]
** into a term in CNF of the form
**  ``(v11 \/ ... \/ v1p) /\ (v21 \/ ... \/ v2q) /\ ... /\ (vr1 \/ ... \/vrt)``
** where vij is a literal, i.e. a boolean variable or a negated boolena
   variable.
** If nij is non-negative then vij is ``(!prefix)nij``;
** If nij is negative ~mij then vij is ``~(!prefix)mij``;
*)

local (* dimacsToTerm_aux splits off one clause, dimacsToTerm iterates it *)
fun dimacsToTerm_aux []     acc = (buildClause acc,[])
 |  dimacsToTerm_aux (0::l) acc = (buildClause acc,l)
 |  dimacsToTerm_aux (x::l) acc = dimacsToTerm_aux l (x::acc)
in
fun dimacsToTerm l =
 let val (t,l1) = dimacsToTerm_aux l []
 in
  if null l1 then t else mk_conj(t, dimacsToTerm l1)
 end
end;

(*
** Convert (true,n) to "-n" and (false,n) to "n"
*)

fun LiteralToString(b,n) =
    if b then ("-" ^ (Int.toString n)) else Int.toString n;


(*
** Name of the temporary file used for the last invocation of a SAT
** solver on this thread
*)

val tmp_name = ThreadCell.new (fn () => "undefined");

(*
** termToDimacsFile t, where t is in CNF,
** converts t to DIMACS  and then writes out a
** file into the temporary directory.
** the name of the temporary file (without extension ".cnf") is returned,
** as well as a map from vars to DIMACS numbers, and an array inverting the map
*)

local
fun fold_numbered_clause lookup collect clause initial svm =
    let
      fun walk literal pending numbered svm =
          if is_comb literal then
            let val (operator,right) = dest_comb literal in
              if is_comb operator then
                let val (head,left) = dest_comb operator in
                  if same_const disjunction head then
                    walk right (left :: pending) numbered svm
                  else add false literal pending numbered svm
                end
              else if same_const negation operator then
                add true right pending numbered svm
              else add false literal pending numbered svm
            end
          else add false literal pending numbered svm
      and add negative atom pending numbered svm =
          let
            val (n,svm') = lookup svm negative atom
            val numbered' = collect (n,numbered)
          in
            case pending of
                [] => (numbered',svm')
              | next :: rest => walk next rest numbered' svm'
          end
    (* Boolean disjunction and negation guarantee Boolean operands.
       Visit from the right to preserve the existing variable numbering. *)
    in check_literal_type clause false clause;
       walk clause [] initial svm end

fun number_clause sva clause svm =
    fold_numbered_clause (fn m => number_atom m sva) (op ::)
      clause [] svm

fun fold_clauses count clause_at step initial =
    let fun loop i state =
          if i = count then state
          else loop (i+1) (step (i,clause_at i,state))
    in loop 0 initial end

fun numbering var_count =
    ((1,SVM.mkDict rbmcomp),Array.array (var_count+1,T))

fun number_clauses count clause_at svm sva numclauses =
    fold_clauses count clause_at
      (fn (i,clause,svm) =>
        let val (numbered,svm') = number_clause sva clause svm
        in Array.update (numclauses,i,numbered); svm' end)
      svm

fun write_dimacs fname clause_count var_count sva write_clauses =
    let
      val tmp = FileSys.tmpName ()
      val cnfname = case fname of SOME path => path | NONE => tmp ^ ".cnf"
      fun write_file () =
          let
            (* Cache the trailing space with the spelling so each cached
               occurrence takes one slot in the output buffer. *)
            val capacity = Int.min (Array.length sva,4096)
            val spellings = Array.array (capacity,NONE)
            fun prepend (literal as (negative,number)) parts =
                if number >= capacity then
                  " " :: LiteralToString literal :: parts
                else
                  let val (pos,neg) =
                        case Array.sub (spellings,number) of
                            SOME pair => pair
                          | NONE =>
                              let val pos = Int.toString number ^ " "
                                  val pair = (pos,"-" ^ pos)
                              in Array.update (spellings,number,SOME pair);
                                 pair end
                  in (if negative then neg else pos) :: parts end
            val outstr = TextIO.openOut cnfname
            fun out s = TextIO.output (outstr,s)
            fun flush parts = out (String.concat (List.rev parts))
            (* Bound the pending text independently of clause width.
               Include the separator so runs of short clauses batch together. *)
            val chunk_size = 1024
            fun emit parts count =
                if count = chunk_size then (flush parts; ([],0))
                else (parts,count)
            fun add_literal (literal,(parts,count)) =
                emit (prepend literal parts) (count+1)
            fun add_clause (literals,buffer) =
                let val (parts,count) =
                      List.foldl add_literal buffer literals
                in emit ("\n0\n" :: parts) (count+1) end
            val svm = with_cleanup (fn () => TextIO.closeOut outstr)
              (fn () =>
                let
                  val _ = (out "c File "; out cnfname;
                           out " generated by HolSatLib\n";
                           out "c\n";
                           out "p cnf ";
                           out (Int.toString var_count); out " ";
                           out (Int.toString clause_count); out "\n")
                  val (svm,buffer) = write_clauses add_clause ([],0)
                in flush (#1 buffer); TextIO.flushOut outstr; svm end) ()
          in tmp_name () := tmp; (tmp,cnfname,svm,sva) end
    in write_file () handle e =>
         (ignore (Exn.capture clean_files
            (if isSome fname then [tmp] else [cnfname,tmp]));
          Exn.reraise e)
    end

fun term_to_dimacs_file fname clause_count var_count count clause_at =
    let
      val (svm,sva) = numbering var_count
      fun stream add_clause buffer =
          fold_clauses count clause_at
            (fn (_,clause,(svm,pending)) =>
              let val (numbered,svm') = number_clause sva clause svm
              in (svm',add_clause (numbered,pending)) end)
            (svm,buffer)
    in
      if var_count = 0 then ("","",svm,sva)
      else if isSome fname orelse clause_count <> count then
        (* Validate clauses before opening a caller-owned file.  Preserve
           array-bound and padding behaviour for count overrides. *)
        let
          val numbered = Array.array (clause_count,[(false,0)])
          val svm' = number_clauses count clause_at svm sva numbered
        in write_dimacs fname clause_count var_count sva
             (fn add_clause => fn buffer =>
               (svm',Array.foldl add_clause buffer numbered))
        end
      else write_dimacs fname clause_count var_count sva stream
    end

in

fun termToDimacs svm sva clauses numclauses =
    number_clauses (Array.length clauses) (fn i => Array.sub (clauses,i))
      svm sva numclauses

fun termToDimacsFile fname clause_count var_count clauses =
    term_to_dimacs_file fname clause_count var_count (Array.length clauses)
      (fn i => Array.sub (clauses,i))

(* Signed models and certificate replay need only the reverse map.
   Use the same literal walk as the public two-way DIMACS interface. *)
local
fun reverse_numbering var_count =
    let
      val sva = Array.array (var_count+1,T)
      val (number,_) = atom_numbering var_count (set_sat_var sva)
      fun lookup () negative atom = ((negative,number atom),())
    in (sva,fold_numbered_clause lookup) end
in
fun number_dimacs_clauses var_count clauses =
    let
      val (sva,fold) = reverse_numbering var_count
      fun number (clause,_) = ignore (fold (fn _ => ()) clause () ())
    in Array.app number clauses; sva end

fun write_dimacs_clauses var_count clauses =
    let
      val (sva,fold) = reverse_numbering var_count
      fun stream add_clause buffer =
          let fun add ((clause,_),pending) =
                add_clause (#1 (fold (op ::) clause [] ()),pending)
          in ((),Array.foldl add buffer clauses) end
    in
      if var_count = 0 then ("","",sva)
      else
        let val (tmp,cnf,(),_) =
              write_dimacs NONE (Array.length clauses) var_count sva stream
        in (tmp,cnf,sva) end
    end
end

(*Write out DIMACS file and build svm and sva*)
fun generateDimacs vc t clauseth nr =
    let
      val var_count = case vc of SOME count => count
                               | NONE => length (all_vars t)
      val (count,clause_at) =
          case clauseth of
              SOME clauses =>
                (Array.length clauses,fn i => fst (Array.sub (clauses,i)))
            | NONE =>
                let val clauses = Array.fromList (strip_conj t)
                in (Array.length clauses,fn i => Array.sub (clauses,i)) end
      val clause_count = case nr of SOME count => count | NONE => count
      val (tmp,cnf,svm,sva) =
          term_to_dimacs_file NONE clause_count var_count count clause_at
    in (tmp,cnf,sva,svm) end

end

(*
** readDimacs filename
** reads a DIMACS  file called filename and returns
** a term in CNF in which each number n in the DIMACS file
** is a boolean variable (!prefix)n
** Code below by Ken Larsen (replaces earlier implementation by MJCG)
** Changed by HA to not reverse order of clauses, and to return var count
*)


fun isNewline #"\n" = true
  | isNewline _     = false;

fun dropLine get src =
    StringCvt.dropl isNewline get (StringCvt.dropl (not o isNewline) get src);

fun skip_p get src i =
    if i=5 then SOME src
    else case get src of
             SOME (c,src') => skip_p get src' (i+1)
           | NONE => NONE

fun getInt get = Int.scan StringCvt.DEC get;

fun stripPreamble get src =
    case get src of
        SOME(c, src') =>
        (case c of
             #"c" => stripPreamble get (dropLine get src')
           | #"p" =>
             let val src'' = skip_p get src 0
                 val res = getInt get (valOf src'')
             in case res of
                    SOME (vc,src') => SOME (dropLine get src',vc)
                  | _ =>  NONE
             end
           | _ => NONE)
      | _ => NONE

exception readDimacsError

local
fun insert_dimacs_var (c,svm) sva v i =
    let
      val svm' = SVM.insert (svm,v,(v,i))
      val next = Int.max (i,c)+1
      val _ = Array.update (sva,i,v)
              handle Subscript =>
                failwith ("update_mapsError: " ^ term_to_string v ^ "::" ^
                          int_to_string i ^ "\n")
    in (next,svm') end
fun get_int_clause remember sva state next src =
    let fun loop src (acc,state) =
            case next src of
                SOME(i, src) => if i = 0 then SOME((acc,state), src)
                                else
                                    let val ai = Int.abs i
                                        val state' =
                                            if is_T (Array.sub(sva,ai)) then
                                              remember sva
                                                (intToPrefixedLiteral ai)
                                                ai state
                                            else state
                                    in loop src ((i::acc),state') end
              | NONE         => if List.null acc then NONE
                                else SOME((acc,state), src)
    in  loop src ([],state)
    end

fun count_int_clause sva count =
    get_int_clause (fn sva => fn v => fn i => fn count =>
      (Array.update (sva,i,v); count+1)) sva count

fun map_int_clause sva svm =
    get_int_clause (fn sva => fn v => fn i => fn svm =>
      insert_dimacs_var svm sva v i) sva svm

in

fun update_maps svm sva s i =
    if is_T (Array.sub (sva,i)) then insert_dimacs_var svm sva s i else svm

fun getIntClause sva svm get = map_int_clause sva svm (getInt get)

(* This implementation is inspired by (and hopefully faithful to)
** dimacsToTerm.
*)

local
fun get_terms read_clause build sva state get src =
    let fun loop src (acc,state) =
            let val res = read_clause sva state get src
            in case res of
                SOME((ns,state'), src) => loop src (build ns::acc,state')
              | NONE          => SOME((acc,state,sva), src)
            end
    in case read_clause sva state get src of
           SOME((ns,state'), src) => loop src ([build ns],state')
         | NONE          => NONE
    end;

fun read_terms read_clause state get next src =
    case stripPreamble get src of
        SOME (src,var_count) =>
                  let val sva = Array.array(var_count+1,T) (* sat_var_arr *)
                      (* Repeated negative literals can share a term, too.
                         Keep the extra space bounded for sparse headers. *)
                      val capacity = Int.min (Array.length sva, 4096)
                      val negated = Portable.HOLSusp.delay
                        (fn () => Array.array (capacity,T))
                      fun literal n =
                          if n >= 0 orelse n <= ~capacity then
                            intToLiteral sva n
                          else
                            let val i = ~n
                                val terms = Portable.HOLSusp.force negated
                                val cached = Array.sub (terms,i)
                            in
                              if Portable.pointer_eq (cached,T) then
                                let val term = intToLiteral sva n
                                in Array.update (terms,i,term); term end
                              else cached
                            end
                  in get_terms read_clause (build_clause literal)
                       sva state next src
                  end
      | NONE     => NONE

(* Use immutable positions so Int.scan can retry at the original byte.
   Advance the owning stream too, so it can release earlier blocks. *)
fun file_char ins (block,i,rest) =
    if i < String.size block then SOME (String.sub (block,i),(block,i+1,rest))
    else let val (block,rest) = TextIO.StreamIO.input rest in
           TextIO.setInstream (ins,rest);
           if String.size block = 0 then NONE else file_char ins (block,0,rest)
         end

(* Common DIMACS integers fit in one block. Leave split, nonstandard
   and longer spellings to the ordinary scanner. Nine decimal digits
   fit even in a 31-bit Int. *)
fun file_integer get (src as (block,start,rest)) =
    let
      val limit = String.size block
      fun slow () = getInt get src
      fun digits negative first i n =
          if i = limit then slow ()
          else
            let val c = String.sub (block,i) in
              if Char.isDigit c then
                if i-first = 9 then slow ()
                else digits negative first (i+1)
                  (10*n + (Char.ord c - Char.ord #"0"))
              else if i = first then slow ()
              else SOME (if negative then ~n else n,(block,i,rest))
            end
      fun skip i =
          if i = limit then slow ()
          else case String.sub (block,i) of
              #"-" => digits true (i+1) (i+1) 0
            | c => if Char.isSpace c then skip (i+1)
                   else digits false i i 0
    in skip start end

fun read_dimacs read_clause state filename =
 let val fullfilename = Path.mkAbsolute{path = filename,
                                        relativeTo = FileSys.getDir()}
     val ins          = TextIO.openIn fullfilename
     val get          = file_char ins
 in  with_cleanup (fn () => TextIO.closeIn ins)
       (fn () =>
         case read_terms read_clause state get (file_integer get)
                ("",0,TextIO.getInstream ins) of
             SOME ((last::earlier,state,sva),_) =>
               (List.foldl mk_conj last earlier,state,sva)
           | SOME (([],state,sva),_) => (list_mk_conj [],state,sva)
           | NONE => raise readDimacsError) ()
 end;

in
fun getTerms sva = get_terms getIntClause (buildMappedClause sva) sva

fun readTerms get src =
    read_terms map_int_clause (0,SVM.mkDict rbmcomp) get (getInt get) src

val genReadDimacs = read_dimacs map_int_clause (0,SVM.mkDict rbmcomp)

val readDimacsWithCount = read_dimacs count_int_clause 0

fun readDimacs filename = #1 (readDimacsWithCount filename)
end
end
end

end
end
end
