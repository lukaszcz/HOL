(* Copyright (c) 2026 The HOL4 contributors.
   No top-level jobs: Unittest runs run. *)
(* HolSmt calls may run on several threads at once, so the library files
   of HolSmt and HolSat keep no mutable value that threads would share by
   accident.  run fails on any ref, array, mutable table or suspension a
   library file allocates when it is loaded (outside a fn or fun body),
   unless allowed below with why threads may share it.  Per-call state is
   a ThreadCell instead, and a shared counter a Synchronized.var.  It reads
   tokens, not types: a ref passed as a function value (List.map ref xs),
   a fn body that runs at load (List.tabulate (n, fn _ => ref 0)) and a
   case arm after one whose value is an unbracketed fn go unreported; the
   library uses none of them. *)
structure SmtStateLintTests =
struct

  (* (file, value declared, why threads may share it) *)
  val allowed = [
    ("HolSat/def_cnf.sml", "cnfv_ref",
     "setting: the CNF converter's name, set by a user between calls"),
    ("HolSat/dimacsTools.sml", "prefix",
     "setting: the DIMACS variable prefix, set by a user between calls"),
    ("HolSat/minisatProve.sml", "sat_limit",
     "setting: the SAT size limit, set by a user between calls"),
    ("HolSat/minisatResolve.sml", "empty_root_context",
     "a zero-length array, never written"),
    ("HolSmt/CPC_ProofParser.sml", "graph_ordinary_var_head",
     "the input buffer of a parse run while the file loads"),
    ("HolSmt/CPC_ProofReplay.sml", "array_set_echo_conv",
     "a suspension of a pure value: a race only computes it twice"),
    ("HolSmt/Library.sml", "warned_solver_versions",
     "versions already warned about: a race only repeats a warning"),
    ("HolSmt/SmtLib.sml", "operator_availabilities",
     "setting: operator availability, registered when files load"),
    ("HolSmt/SmtLib.sml", "include_theorems",
     "setting: whether to send theorems, set by a user between calls"),
    ("HolSmt/SmtLib_Datatypes.sml", "cache",
     "datatypes defined so far, used under the elaboration lock"),
    ("HolSmt/SmtLib_Logics.sml", "dialect_dictionary_registrations",
     "setting: dialect dictionaries, registered when files load"),
    ("HolSmt/SmtLib_Logics.sml", "default_dialect_dictionary_registrations",
     "setting: dialect dictionaries, registered when files load"),
    ("HolSmt/SmtLib_Parser.sml", "datatype_elaborator",
     "setting: installed when SmtLib_Datatypes loads"),
    ("HolSmt/SmtReplayConj.sml", "producer",
     "never assigned"),
    ("HolSmt/SolverSpec.sml", "timeout_milliseconds",
     "setting: the solver timeout, set by a user between calls"),
    ("HolSmt/SolverSpec.sml", "wall_timeout_command",
     "the timeout command found once: a race only looks it up twice")
  ]

  datatype token = Id of string | Punct of string | Sym of string | Lit

  fun is_id_char c =
    Char.isAlphaNum c orelse c = #"_" orelse c = #"'" orelse c = #"."
  val is_sym_char = Char.contains "!%&$#+-/:<=>?@\\~`^|*"

  (* the tokens of SML source [s], each with its line *)
  fun tokens s =
    let
      val n = size s
      fun at i = String.sub (s, i)
      fun starts i a b = i + 1 < n andalso at i = a andalso at (i + 1) = b
      fun next_line i line = if at i = #"\n" then line + 1 else line
      fun comment i line depth =
        if i >= n then (i, line)
        else if starts i #"(" #"*" then comment (i + 2) line (depth + 1)
        else if starts i #"*" #")" then
          if depth = 1 then (i + 2, line) else comment (i + 2) line (depth - 1)
        else comment (i + 1) (next_line i line) depth
      fun string i line =
        if i >= n then (i, line)
        else case at i of
            #"\"" => (i + 1, line)
          | #"\\" =>
              if i + 1 < n andalso Char.isSpace (at (i + 1))
              then gap (i + 1) line
              else string (i + 2) line
          | _ => string (i + 1) (next_line i line)
      and gap i line =
        if i >= n then (i, line)
        else if at i = #"\\" then string (i + 1) line
        else gap (i + 1) (next_line i line)
      fun span p i = if i < n andalso p (at i) then span p (i + 1) else i
      fun go i line acc =
        if i >= n then List.rev acc
        else
          let val c = at i
          in
            if Char.isSpace c then go (i + 1) (next_line i line) acc
            else if starts i #"(" #"*" then
              let val (j, l) = comment (i + 2) line 1 in go j l acc end
            else if c = #"\"" orelse starts i #"#" #"\"" then
              let val (j, l) = string (if c = #"\"" then i + 1 else i + 2) line
              in go j l ((Lit, line) :: acc) end
            else if Char.isAlpha c orelse c = #"_" orelse c = #"'" then
              let
                val j = span is_id_char i
                val w = String.substring (s, i, j - i)
                val w = if String.isSuffix "." w
                        then String.substring (w, 0, size w - 1) else w
              in go j line ((Id w, line) :: acc) end
            else if Char.isDigit c then go (span is_id_char i) line
              ((Lit, line) :: acc)
            else if Char.contains "()[]{},;" c then
              go (i + 1) line ((Punct (str c), line) :: acc)
            else if is_sym_char c then
              let val j = span is_sym_char i
              in go j line ((Sym (String.substring (s, i, j - i)), line) :: acc)
              end
            else go (i + 1) line acc
          end
    in
      go 0 1 []
    end

  val keywords = [
    "abstype", "and", "andalso", "as", "case", "datatype", "do", "else",
    "end", "eqtype", "exception", "fn", "fun", "functor", "handle", "if",
    "in", "include", "infix", "infixr", "let", "local", "nonfix", "of",
    "op", "open", "orelse", "raise", "rec", "sharing", "sig", "signature",
    "struct", "structure", "then", "type", "val", "where", "while", "with",
    "withtype"]
  val declarations = [
    "val", "fun", "type", "datatype", "abstype", "exception", "local",
    "open", "structure", "signature", "functor", "infix", "infixr",
    "nonfix", "eqtype", "include"]
  (* declarations whose right-hand sides are not evaluated when they are *)
  val deferring = [
    "fun", "type", "datatype", "abstype", "exception", "eqtype", "functor",
    "signature"]
  fun member x l = List.exists (fn y => x = y) l

  (* does the identifier [w] allocate a mutable value when applied? *)
  fun allocates w =
    let
      val parts = String.fields (fn c => c = #".") w
      val last = List.last parts
      val owner = if length parts > 1
                  then List.nth (parts, length parts - 2) else ""
    in
      w = "ref" orelse w = "Unsynchronized.ref" orelse
      ((String.isSuffix "Array" owner orelse owner = "Array2") andalso
       member last ["array", "tabulate", "fromList"]) orelse
      (String.isSuffix "Susp" owner andalso last = "delay") orelse
      member last ["mkTable", "mkPolyTable"]
    end

  datatype kind = Top | Struct | Sig | Local | LetDecl | LetBody | Bracket
  type frame =
    {kind : kind ref, deferred : bool, decl : string ref, fnbody : bool ref}

  (* (line, allocating identifier, name of the enclosing top-level value)
     for each allocation evaluated when the source [s] is loaded *)
  fun load_time_allocations s =
    let
      fun frame kind deferred : frame =
        {kind = ref kind, deferred = deferred, decl = ref "",
         fnbody = ref false}
      val stack = ref [frame Top false]
      val name = ref ""
      val naming = ref false
      val found = ref []
      fun top () = hd (!stack)
      fun push kind deferred = stack := frame kind deferred :: !stack
      fun pop () = case !stack of [_] => () | _ :: rest => stack := rest
                                  | [] => ()
      fun deferred () =
        let val {deferred, decl, fnbody, ...} = top ()
        in deferred orelse !fnbody orelse member (!decl) deferring end
      fun declaring () =
        member (!(#kind (top ()))) [Top, Struct, Local, LetDecl]
      (* outside any let and brackets: a val here names a module value *)
      fun module_level () =
        List.all (fn {kind, ...} => member (!kind) [Top, Struct, Local])
          (!stack)
      fun type_position prev =
        case prev of
            SOME (Id p) => not (member p keywords)
          | SOME (Punct ")") => true
          | _ => false
      fun step ((tok, line), prev) =
        (case (!(#kind (top ())), tok) of
             (Sig, Id w) =>
               if member w ["sig", "struct", "let"] then push Sig true
               else if w = "end" then pop () else ()
           | (_, Id "struct") => push Struct (deferred ())
           | (_, Id "sig") => push Sig true
           | (_, Id "local") =>
               (if declaring () then #decl (top ()) := "" else ();
                push Local (deferred ()))
           | (_, Id "let") => push LetDecl (deferred ())
           | (k, Id "in") =>
               if k = LetDecl orelse k = Local then
                 (#kind (top ()) := (if k = LetDecl then LetBody else Local);
                  #decl (top ()) := ""; #fnbody (top ()) := false)
               else ()
           | (_, Id "end") => pop ()
           | (_, Id "fn") => #fnbody (top ()) := true
           | (_, Id "else") => #fnbody (top ()) := false
           | (_, Id "and") =>
               (* a sibling binding: an fn body before it has ended *)
               if declaring () then
                 (#fnbody (top ()) := false;
                  if module_level () then
                    naming := (!(#decl (top ())) = "val")
                  else ())
               else ()
           | (_, Id w) =>
               if member w declarations andalso declaring () then
                 (#decl (top ()) := w; #fnbody (top ()) := false;
                  if module_level () then naming := (w = "val") else ())
               else
                 (if !naming andalso w <> "rec" then
                    (name := w; naming := false)
                  else ();
                  if allocates w andalso not (deferred ()) andalso
                     not (type_position prev)
                  then found := (line, w, !name) :: !found
                  else ())
           | (_, Punct p) =>
               if member p ["(", "[", "{"] then push Bracket (deferred ())
               else if member p [")", "]", "}"] then pop ()
               else
                 (#fnbody (top ()) := false;
                  if p = ";" andalso declaring () then #decl (top ()) := ""
                  else ())
           | _ => ();
         SOME tok)
    in
      List.foldl step NONE (tokens s);
      List.rev (!found)
    end

  fun read path =
    let val stream = TextIO.openIn path
    in TextIO.inputAll stream before TextIO.closeIn stream end

  (* the library files of [dir] (relative to src): not tests, scripts or
     drivers *)
  fun library_files dir =
    let
      val path = OS.Path.concat (Globals.HOLDIR, OS.Path.concat ("src", dir))
      val stream = OS.FileSys.openDir path
      fun library f =
        String.isSuffix ".sml" f andalso
        not (List.exists (fn s => String.isSuffix s f)
               ["Tests.sml", "Script.sml", "driver.sml", "Theory.sml"]) andalso
        not (member f ["selftest.sml", "Unittest.sml", "testutils.sml"])
      fun loop acc =
        case OS.FileSys.readDir stream of
            NONE => (OS.FileSys.closeDir stream; acc)
          | SOME f => loop (if library f then (dir ^ "/" ^ f) :: acc else acc)
    in
      loop []
    end

  fun run () =
    let
      val files = library_files "HolSat" @ library_files "HolSmt"
      fun shared file =
        List.map (fn (line, w, name) => (file, line, w, name))
          (load_time_allocations
             (read (OS.Path.concat (Globals.HOLDIR, "src/" ^ file))))
      fun is_allowed (file, _, _, name) =
        List.exists (fn (f, n, _) => f = file andalso n = name) allowed
      val unlisted = List.filter (not o is_allowed)
        (List.concat (List.map shared files))
      fun show (file, line, w, name) =
        file ^ ":" ^ Int.toString line ^ ": " ^ w ^ " in " ^ name
    in
      if null unlisted then ()
      else raise Fail ("module-level mutable state shared between threads " ^
                       "(make it a ThreadCell, or list it in " ^
                       "SmtStateLintTests.allowed):\n" ^
                       String.concatWith "\n" (List.map show unlisted))
    end

end
