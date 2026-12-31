structure blastTerm :> blastTerm =
struct

  open listUtil

  datatype term =
      Const of KernelSig.kernelname * term list
    | Skolem of string * term option ref list * term
    | Fvar of string * term
    | Goal
    | False
    | Var of term option ref * term
    | Bound of int
    | Abs of string * term
    | $ of term * term

  infix 9 $

  type var = term option ref

  (* No type is the goal marker, so it marks the absence of one. *)
  val untyped = Goal

  (* [locals] and [guards] serve one unification at a time: see
     [assign_local]. *)
  datatype state = State of
    {trail : var list ref,
     ntrail : int ref,
     locals : var list ref,
     guards : int ref}

  fun mkGoal p = Goal $ p

  fun isGoal (Goal $ _) = true
    | isGoal _ = false

  fun newState () =
    State {trail = ref [], ntrail = ref 0, locals = ref [], guards = ref 0}

  fun trailSize (State {ntrail, ...}) = !ntrail

  fun trailVars (State {trail, ...}) = !trail

  fun is_Var (Var _) = true
    | is_Var _ = false

  fun dest_Var (Var (v, _)) = v
    | dest_Var _ = raise Fail "blastTerm.dest_Var"

  fun rand (_ $ x) = x
    | rand _ = raise Fail "blastTerm.rand"

  (* An unchanged function part certifies that a traversal has already
     visited its last argument. Substitution can make adjacent arguments
     share a large subterm at every level. *)
  fun sharedArgument (_ $ x) y = Portable.pointer_eq (x, y)
    | sharedArgument _ _ = false

  fun list_comb (f, []) = f
    | list_comb (f, x :: xs) = list_comb (f $ x, xs)

  fun strip_comb term =
    let
      fun strip (f $ x, xs) = strip (f, x :: xs)
        | strip result = result
    in
      strip (term, [])
    end

  fun head_of (f $ _) = head_of f
    | head_of term = term

  fun aconv terms = Portable.pointer_eq terms orelse aconv_structural terms

  and aconv_structural (Const (a, ts), Const (b, us)) =
        a = b andalso aconvs (ts, us)
    | aconv_structural (Skolem (a, _, _), Skolem (b, _, _)) = a = b
    | aconv_structural (Fvar (a, _), Fvar (b, _)) = a = b
    | aconv_structural (Goal, Goal) = true
    | aconv_structural (False, False) = true
    | aconv_structural (left as Var (v, _), u) =
        (case !v of
             SOME t => aconv (t, u)
           | NONE =>
               (case u of
                    Var (w, _) =>
                      (case !w of
                           SOME t => aconv (left, t)
                         | NONE => v = w)
                  | _ => false))
    | aconv_structural (t, Var (v, _)) =
        (case !v of
             SOME u => aconv (t, u)
           | NONE => false)
    | aconv_structural (Bound i, Bound j) = i = j
    | aconv_structural (Abs (_, t), Abs (_, u)) = aconv (t, u)
    | aconv_structural (f $ t, g $ u) = aconv (f, g) andalso aconv (t, u)
    | aconv_structural _ = false

  and aconvs ([], []) = true
    | aconvs (t :: ts, u :: us) =
        aconv (t, u) andalso aconvs (ts, us)
    | aconvs _ = false

  fun aconvMeasured checkpoint =
    let
      fun equal (left, right) =
        (checkpoint ();
         case (left, right) of
             (Const (a, ts), Const (b, us)) =>
               a = b andalso equals (ts, us)
           | (Skolem (a, _, _), Skolem (b, _, _)) => a = b
           | (Fvar (a, _), Fvar (b, _)) => a = b
           | (Goal, Goal) => true
           | (False, False) => true
           | (left as Var (v, _), u) =>
               (case !v of
                    SOME t => equal (t, u)
                  | NONE =>
                      (case u of
                           Var (w, _) =>
                             (case !w of
                                  SOME t => equal (left, t)
                                | NONE => v = w)
                         | _ => false))
           | (t, Var (v, _)) =>
               (case !v of SOME u => equal (t, u) | NONE => false)
           | (Bound i, Bound j) => i = j
           | (Abs (_, t), Abs (_, u)) => equal (t, u)
           | (f $ t, g $ u) => equal (f, g) andalso equal (t, u)
           | _ => false)
      and equals ([], []) = true
        | equals (t :: ts, u :: us) =
            (checkpoint (); equal (t, u) andalso equals (ts, us))
        | equals _ = false
    in
      equal
    end

  fun mem_var (_, []) = false
    | mem_var (v, w :: ws) = v = w orelse mem_var (v, ws)

  fun ins_var (v, vars) =
    if mem_var (v, vars) then vars else v :: vars

  (* An unknown's type holds unknowns of the term too. *)
  fun add_term_vars (Skolem (_, args, _), vars) =
        add_vars_vars (args, vars)
    | add_term_vars (Var (v, ty), vars) =
        (case !v of
             NONE =>
               if mem_var (v, vars) then vars
               else add_term_vars (ty, v :: vars)
           | SOME term => add_term_vars (term, vars))
    | add_term_vars (Const (_, terms), vars) =
        add_terms_vars (terms, vars)
    | add_term_vars (Abs (_, body), vars) = add_term_vars (body, vars)
    | add_term_vars (f $ x, vars) =
        add_term_vars (f, add_term_vars (x, vars))
    | add_term_vars (_, vars) = vars

  and add_terms_vars ([], vars) = vars
    | add_terms_vars (term :: terms, vars) =
        add_terms_vars (terms, add_term_vars (term, vars))

  and add_vars_vars ([], vars) = vars
    | add_vars_vars (v :: vs, vars) =
        (case !v of
             SOME term => add_vars_vars (vs, add_term_vars (term, vars))
           | NONE => add_vars_vars (vs, ins_var (v, vars)))

  fun vars_in_vars vars = add_vars_vars (vars, [])

  fun add_term_vars_measured checkpoint (term, vars) =
    let
      fun add_term (item, accumulated) =
        (checkpoint ();
         case item of
             Skolem (_, args, _) => add_vars (args, accumulated)
           | Var (v, ty) =>
               (case !v of
                    NONE =>
                      if existsMeasured checkpoint (fn w => v = w)
                           accumulated
                      then accumulated
                      else add_term (ty, v :: accumulated)
                  | SOME body => add_term (body, accumulated))
           | Const (_, terms) => add_terms (terms, accumulated)
           | Abs (_, body) => add_term (body, accumulated)
           | f $ x => add_term (f, add_term (x, accumulated))
           | _ => accumulated)
      and add_terms ([], accumulated) = accumulated
        | add_terms (item :: items, accumulated) =
            (checkpoint ();
             add_terms (items, add_term (item, accumulated)))
      and add_vars ([], accumulated) = accumulated
        | add_vars (v :: vs, accumulated) =
            (checkpoint ();
             case !v of
                 SOME body => add_vars (vs, add_term (body, accumulated))
               | NONE => add_vars (vs, add_var (v, accumulated)))
      and add_var (v, values) =
        let
          val member = existsMeasured checkpoint (fn w => v = w) values
        in
          if member then values else v :: values
        end
    in
      add_term (term, vars)
    end

  fun add_terms_vars_measured checkpoint (terms, vars) =
    let
      fun add ([], accumulated) = accumulated
        | add (term :: rest, accumulated) =
            (checkpoint ();
             add (rest,
                  add_term_vars_measured checkpoint (term, accumulated)))
    in
      add (terms, vars)
    end

  fun vars_in_vars_measured checkpoint vars =
    let
      fun add ([], accumulated) = accumulated
        | add (v :: vs, accumulated) =
            (checkpoint ();
             case !v of
                 SOME term =>
                   add
                     (vs,
                      add_term_vars_measured checkpoint
                        (term, accumulated))
               | NONE =>
                   add
                     (vs,
                      add_term_vars_measured checkpoint
                        (Var (v, untyped), accumulated)))
    in
      add (vars, [])
    end

  fun incr_bv increment =
    let
      fun inc level (term as Bound i) =
            if i >= level then Bound (i + increment) else term
        | inc level (term as Abs (name, body)) =
            let val body' = inc (level + 1) body
            in
              if Portable.pointer_eq (body, body') then term
              else Abs (name, body')
            end
        | inc level (term as f $ x) =
            let
              val f' = inc level f
              val x' = inc level x
            in
              if Portable.pointer_eq (f, f') andalso
                 Portable.pointer_eq (x, x') then term
              else f' $ x'
            end
        | inc _ term = term
    in
      inc
    end

  fun incr_boundvars 0 term = term
    | incr_boundvars increment term = incr_bv increment 0 term

  fun subst_bound (arg, term) =
    let
      (* Adjacent uses at the same depth can share the raised argument.
         Keep only the most recent depth and reuse the unchanged argument
         outside binders. *)
      val cached = ref (0, arg)
      fun raise_compound level =
        let val (previous, raised) = !cached
        in
          if level = previous then raised
          else
            let val next = incr_boundvars level arg
            in cached := (level, next); next end
        end
      fun raise_arg level =
        case arg of
            Abs _ => raise_compound level
          | _ $ _ => raise_compound level
          | _ => incr_boundvars level arg
      fun subst (body as Bound i, level) =
            if i < level then body
            else if i = level then
              if level = 0 then arg else raise_arg level
            else Bound (i - 1)
        | subst (term as Abs (name, body), level) =
            let val body' = subst (body, level + 1)
            in
              if Portable.pointer_eq (body, body') then term
              else Abs (name, body')
            end
        | subst (term as f $ x, level) =
            let
              val f' = subst (f, level)
              val x' = subst (x, level)
            in
              if Portable.pointer_eq (f, f') andalso
                 Portable.pointer_eq (x, x') then term
              else f' $ x'
            end
        | subst (body, _) = body
    in
      subst (term, 0)
    end

  (* These are separate from the ordinary de-Bruijn operations so production
     normalization remains callback-free.  Every recursive term or accumulator
     item is a cooperative boundary. *)
  fun incr_boundvars_measured checkpoint increment term =
    if increment = 0 then term
    else
      let
        fun inc level item =
          (checkpoint ();
           case item of
               Bound i =>
                 if i >= level then Bound (i + increment) else item
             | Abs (name, body) => Abs (name, inc (level + 1) body)
             | f $ x => inc level f $ inc level x
             | _ => item)
      in
        inc 0 term
      end

  fun loose_bnos_measured checkpoint term =
    let
      fun member value = existsMeasured checkpoint (fn item => value = item)
      fun add (item, level, values) =
        (checkpoint ();
         case item of
             Bound i =>
               if i < level orelse member (i - level) values then values
               else i - level :: values
           | Abs (_, body) => add (body, level + 1, values)
           | f $ x => add (f, level, add (x, level, values))
           | _ => values)
    in
      add (term, 0, [])
    end

  fun subst_bound_measured checkpoint (arg, term) =
    let
      fun subst (item, level) =
        (checkpoint ();
         case item of
             Bound i =>
               if i < level then item
               else if i = level then
                 incr_boundvars_measured checkpoint level arg
               else Bound (i - 1)
           | Abs (name, body) => Abs (name, subst (body, level + 1))
           | f $ x => subst (f, level) $ subst (x, level)
           | _ => item)
    in
      subst (term, 0)
    end

  (* [IN] is a boolTheory constant, [IN = \x f. f x], so [item IN (\y. b)]
     is the beta redex [(\y. b) item] written through that definition.  The
     engines hold membership as the normal form of an application, which puts
     that redex out of reach of the [f $ x] cases below: a set former an
     instantiation puts behind a membership would stay an atom no rule can
     see.  Every point that reduces one spelling reduces the other; [aconv]
     reduces neither. *)
  fun membership (Const ({Thy = "bool", Name = "IN"}, _)) = true
    | membership _ = false

  (* A membership in a connective short of its last argument is the
     formula, as [clasetNorm.reduce_conv] reduces it: eta contracts
     [\x. a = x] to [$= a], and [S IN $= a] is [a = S].  Such a set is
     the connective itself or the connective applied once. *)
  fun connective_set (Const (name, _)) = clasetNorm.formula_connective name
    | connective_set (Const (name, _) $ _) =
        clasetNorm.formula_connective name
    | connective_set _ = false

  fun norm term =
    case term of
        Skolem (_, [], _) => term
      | Skolem (name, args, ty) => Skolem (name, vars_in_vars args, ty)
      | Const (_, []) => term
      | Const (name, terms) =>
          let
            fun normalize argument =
              let val result = norm argument
              in
                if Portable.pointer_eq (argument, result) then Portable.SAME
                else Portable.DIFF result
              end
          in
            case Portable.delta_map normalize terms of
                Portable.SAME => term
              | Portable.DIFF result => Const (name, result)
          end
      | Var (v, _) =>
          (case !v of
               NONE => term
             | SOME body => norm body)
      | f $ x =>
          (case norm f of
               Abs (_, body) => norm (subst_bound (x, body))
             | nf =>
                 let
                   fun application nx =
                     if Portable.pointer_eq (f, nf) andalso
                        Portable.pointer_eq (x, nx)
                     then term
                     else nf $ nx
                 in
                   case nf of
                       head $ item =>
                         let
                           val nx =
                             if Portable.pointer_eq (item, x) andalso
                                Portable.pointer_eq (f, nf)
                             then x else norm x
                         in
                           if not (membership head) then application nx
                           else case nx of
                               Abs (_, body) => norm (subst_bound (item, body))
                             | _ => if connective_set nx then nx $ item
                                    else application nx
                         end
                     | _ => application (norm x)
                 end)
      | _ => term

  fun normMeasured checkpoint term =
    let
      val substitute = subst_bound_measured checkpoint

      fun normalize item =
        (checkpoint ();
         case item of
             Skolem (name, args, ty) =>
               Skolem (name, vars_in_vars_measured checkpoint args, ty)
           | Const (name, terms) =>
               Const (name, mapMeasured checkpoint normalize terms)
           | Var (v, _) =>
               (case !v of NONE => item | SOME body => normalize body)
           | f $ x =>
               (case normalize f of
                    Abs (_, body) => normalize (substitute (x, body))
                  | nf =>
                      let
                        val nx = normalize x
                      in
                        case (nf, nx) of
                            (head $ item, Abs (_, body)) =>
                              if membership head then
                                normalize (substitute (item, body))
                              else nf $ nx
                          | (head $ item, _) =>
                              if membership head andalso connective_set nx
                              then nx $ item
                              else nf $ nx
                          | _ => nf $ nx
                      end)
           | _ => item)
    in
      normalize term
    end

  (* The eta test only needs the variable bound outside this term. *)
  fun mentions_binder depth (Bound i) = i = depth
    | mentions_binder depth (Abs (_, body)) =
        mentions_binder (depth + 1) body
    | mentions_binder depth (f $ x) =
        mentions_binder depth f orelse mentions_binder depth x
    | mentions_binder _ _ = false

  fun wkNormAux term =
    case term of
        Var (v, _) =>
          (case !v of
               SOME body => wkNorm body
             | NONE => term)
      | f $ x =>
          (case wkNormAux f of
               Abs (_, body) => wkNorm (subst_bound (x, body))
             | nf => if Portable.pointer_eq (f, nf) then term else nf $ x)
      | Abs (name, body) =>
          let
            val nb = wkNormAux body
            fun abstraction () =
              if Portable.pointer_eq (body, nb) then term else Abs (name, nb)
          in
            case nb of
                f $ x =>
                  if mentions_binder 0 f
                     orelse not (aconv (wkNorm x, Bound 0))
                  then abstraction ()
                  else wkNorm (incr_boundvars ~1 f)
              | _ => abstraction ()
          end
      | _ => term

  and wkNorm term =
    case membership_redex term of
        SOME reduced => wkNorm reduced
      | NONE =>
        (case head_of term of
             Const _ => term
           | Skolem _ => term
           | Fvar _ => term
           | Goal => term
           | False => term
           | _ => wkNormAux term)

  and membership_redex ((head $ item) $ set) =
        if membership head then
          (case wkNorm set of
               Abs (_, body) => SOME (subst_bound (item, body))
             | predicate =>
                 if connective_set predicate then SOME (predicate $ item)
                 else NONE)
        else NONE
    | membership_redex _ = NONE

  fun wkNormMeasured checkpoint term =
    let
      val increment = incr_boundvars_measured checkpoint
      val substitute = subst_bound_measured checkpoint

      fun head item =
        (checkpoint ();
         case item of f $ _ => head f | _ => item)

      fun weak_aux item =
        (checkpoint ();
         case item of
             Var (v, _) =>
               (case !v of SOME body => weak body | NONE => item)
           | f $ x =>
               (case weak_aux f of
                    Abs (_, body) => weak (substitute (x, body))
                  | nf => nf $ x)
           | Abs (name, body) =>
               (case weak_aux body of
                    nb as (f $ x) =>
                      if existsMeasured checkpoint (fn i => i = 0)
                           (loose_bnos_measured checkpoint f) orelse
                         not (aconvMeasured checkpoint (weak x, Bound 0))
                      then Abs (name, nb)
                      else weak (increment ~1 f)
                  | nb => Abs (name, nb))
           | _ => item)

      and weak item =
        (checkpoint ();
         case weak_membership_redex item of
             SOME reduced => weak reduced
           | NONE =>
             (case head item of
                  Const _ => item
                | Skolem _ => item
                | Fvar _ => item
                | Goal => item
                | False => item
                | _ => weak_aux item))

      and weak_membership_redex item =
        (checkpoint ();
         case item of
             (operator $ argument) $ set =>
               if membership operator then
                 (case weak set of
                      Abs (_, body) => SOME (substitute (argument, body))
                    | predicate =>
                        if connective_set predicate then
                          SOME (predicate $ argument)
                        else NONE)
               else NONE
           | _ => NONE)
    in
      weak term
    end

  fun encodeTypeWith poll variable =
    let
      fun encode ty =
        (poll ();
         if Type.is_vartype ty then variable ty
         else
           let val {Thy, Tyop, Args} = Type.dest_thy_type ty
           in
             list_comb
               (Const ({Thy = Thy, Name = Tyop}, []),
                mapMeasured poll encode Args)
           end)
    in
      encode
    end

  (* Beside a constant's generic type, the type encoded with [Bound i]
     for its [i]th type variable, which its [i]th argument instantiates:
     no type has a bound variable. *)
  val generic_cache :
    unit -> (KernelSig.kernelname, (Type.hol_type * Type.hol_type list) * term)
              Redblackmap.dict ref =
    memoUtil.per_thread (fn () =>
      ref (Redblackmap.mkDict KernelSig.name_compare))

  fun generic_entry (name as {Thy, Name}) =
    case Redblackmap.peek (!(generic_cache ()), name) of
        SOME entry => entry
      | NONE =>
          let
            val generic =
              Term.type_of (Term.prim_mk_const {Thy = Thy, Name = Name})
            val variables = Type.type_vars generic
            fun index (ty, i, variable :: rest) =
                  if ty = variable then Bound i else index (ty, i + 1, rest)
              | index _ = raise Fail "blastTerm.generic_entry"
            val template =
              encodeTypeWith no_checkpoint
                (fn ty => index (ty, 0, variables)) generic
            val entry = ((generic, variables), template)
          in
            generic_cache () :=
              Redblackmap.insert (!(generic_cache ()), name, entry);
            entry
          end

  fun generic_info name = #1 (generic_entry name)

  val fun_name = {Thy = "min", Name = "fun"}
  val bool_type = Const ({Thy = "min", Name = "bool"}, [])

  (* The type of [term], read off its head: the type an atom carries or
     a constant's generic type instantiated by its arguments, less one
     domain for each argument the head is applied to.  [weak] is weak
     normalization; [poll] runs at each type it reaches. *)
  fun typeOfWith (poll, weak) term =
    let
      fun range (ty, 0) = ty
        | range (ty, n) =
            (poll ();
             case weak ty of
                 (Const (name, _) $ _) $ result =>
                   if name = fun_name then range (result, n - 1)
                   else untyped
               | _ => untyped)

      fun constant (name, arguments, n) =
        let
          fun instantiate ty =
            (poll ();
             case ty of
                 Bound i => List.nth (arguments, i)
               | f $ x =>
                   let
                     val f' = instantiate f
                     val x' = instantiate x
                   in
                     if Portable.pointer_eq (f, f') andalso
                        Portable.pointer_eq (x, x') then ty
                     else f' $ x'
                   end
               | _ => ty)
          fun peel (ty, 0) = instantiate ty
            | peel ((Const (head, _) $ _) $ result, n) =
                if head = fun_name then (poll (); peel (result, n - 1))
                else untyped
            | peel (Bound i, n) = range (List.nth (arguments, i), n)
            | peel _ = untyped
          val template =
            SOME (#2 (generic_entry name))
            handle Feedback.HOL_ERR _ => NONE
        in
          case template of
              SOME generic => peel (generic, n)
            | NONE => untyped
        end

      fun head (f $ _, n) = (poll (); head (f, n + 1))
        | head (Var (_, ty), n) = range (ty, n)
        | head (Skolem (_, _, ty), n) = range (ty, n)
        | head (Fvar (_, ty), n) = range (ty, n)
        | head (Const (name, arguments), n) = constant (name, arguments, n)
        | head (False, n) = range (bool_type, n)
        | head _ = untyped
    in
      head (weak term, 0)
    end

  val typeOf = typeOfWith (no_checkpoint, wkNorm)

  fun varOccur v =
    let
      fun occ_vars _ [] = false
        | occ_vars level (w :: ws) =
            occ_var level w orelse occ_vars level ws
      and occ_var level w =
        v = w orelse
        (case !w of
             NONE => false
           | SOME term => occ level term)
      and occ level (Var (w, _)) = occ_var level w
        | occ level (Skolem (_, args, _)) = occ_vars level args
        | occ level (Bound i) = level <= i
        | occ level (Abs (_, body)) = occ (level + 1) body
        | occ level (f $ x) = occ level x orelse occ level f
        | occ _ _ = false
    in
      occ 0
    end

  (* The Skolem case polls once per dependency argument, in occ_vars. *)
  fun varOccurMeasured checkpoint v =
    let
      fun occ level term =
        (checkpoint ();
         case term of
             Var (w, _) =>
               v = w orelse
               (case !w of
                    NONE => false
                  | SOME body => occ level body)
           | Skolem (_, args, _) => occ_vars level args
           | Bound i => level <= i
           | Abs (_, body) => occ (level + 1) body
           | f $ x => occ level x orelse occ level f
           | _ => false)
      and occ_vars level =
        existsMeasured checkpoint
          (fn variable => occ level (Var (variable, untyped)))
    in
      occ 0
    end

  exception UNIFY

  (* A set is a predicate, so [item IN set] and [set item] are one
     proposition.  Blast holds membership as the spelling of an application
     of a variable to one argument, but [Q x y] stays applied, and a rule
     about [Sigma] states [y IN Q x]; a rule about a compound set states
     [UNCURRY c p] where blast holds [p IN UNCURRY f]; a rule's [?P ?x]
     faces a branch's [x IN P].  The classical engine's unifier
     meets the two by unfolding a membership that faces an application,
     and so does this one, where the set and the application have the
     same rigid head or a head an assignment could give.  The terms are
     compared as they stand first, so every unifier found before is found
     the same way, and the membership is unfolded only where that fails:
     [?P ?x] against [x IN P] as it stands gives
     [?P := $IN x], which the unknowns' types reject, and unfolded gives
     [?P := P] and [?x := x].  The types keep an unfolding whose set is an
     unknown honest too: [?x IN ?S] meets [~A] only where [?x] can be a
     boolean.  Where the heads are the same and rigid, the set has to be
     an application itself, as [Q x] and [UNCURRY f] are.  A set that is
     a constant alone is how blast spells a predicate on the way in, so it
     faces an application of itself only where an instantiation has built
     one: a set rule then reaches a predicate the search introduced, which
     Isabelle, whose sets and predicates have distinct types, never
     applies to it.  Only where neither side holds an unknown do the two
     spellings of one proposition still meet ([meet]). *)
  fun membership_parts ((head $ item) $ set) =
        if membership head then SOME (item, set) else NONE
    | membership_parts _ = NONE

  fun is_membership ((head $ _) $ _) = membership head
    | is_membership _ = false

  fun same_rigid_head (Const (left, _), Const (right, _)) = left = right
    | same_rigid_head (Fvar (left, _), Fvar (right, _)) = left = right
    | same_rigid_head (Skolem (left, _, _), Skolem (right, _, _)) =
        left = right
    | same_rigid_head _ = false

  fun rigid (Const _) = true
    | rigid (Fvar _) = true
    | rigid (Skolem _) = true
    | rigid _ = false

  (* Whether a term holds no unassigned unknown.  A constant's type
     instantiation is not read: the proposition does not depend on it. *)
  fun free_of_unknowns term =
    case wkNorm term of
        Var _ => false
      | f $ x => free_of_unknowns f andalso free_of_unknowns x
      | Abs (_, body) => free_of_unknowns body
      | _ => true

  (* How two applications meet when one is a membership.  Where its set
     is an application with the other application's rigid head, they are
     [Crossed]: as they stand they can unify only where that head is
     membership itself.  So too where the set is that head alone and
     neither term holds an unknown: an instantiation has built [S t], and
     whether it states [t IN S] is a question with one answer, which
     assigns nothing.  With an unknown there, as [?x IN S] against
     [S ?y], they are [Awaiting] its value and meet only as they stand,
     as they do, [Positional], where both heads are rigid but differ or
     both terms are memberships.  Elsewhere the
     membership is [Unfolded].  Either way the two are compared unfolded
     where they fail as they stand.
     [unfold] gives the pair with the membership unfolded. *)
  datatype meeting = Positional | Awaiting | Crossed | Unfolded

  fun meets_as_it_stands Positional = true
    | meets_as_it_stands Awaiting = true
    | meets_as_it_stands _ = false

  (* [meet] also gives the set weak normal, and [meetingWithSet] which
     side's set it is, for a caller that reads the set next and has
     assigned nothing in between. *)
  datatype set_side = NoSet | LeftSet of term | RightSet of term

  fun meet (membership, set, other, other_membership) =
    let
      val set = wkNorm set
      val set_head = head_of set
      val other_head = head_of other
    in
      (if same_rigid_head (set_head, other_head) then
         case set of
             _ $ _ => Crossed
           | _ =>
               if free_of_unknowns membership andalso free_of_unknowns other
               then Crossed
               else Awaiting
       else if other_membership orelse
               (rigid set_head andalso rigid other_head)
       then Positional
       else Unfolded,
       set)
    end

  fun meeting_right (left, right as (head $ _) $ set) =
        if membership head then
          let val (meeting, set) = meet (right, set, left, false)
          in (meeting, RightSet set) end
        else (Positional, NoSet)
    | meeting_right _ = (Positional, NoSet)

  fun meetingWithSet (terms as (left as (head $ _) $ set, right)) =
        if membership head then
          let val (meeting, set) = meet (left, set, right, is_membership right)
          in (meeting, LeftSet set) end
        else meeting_right terms
    | meetingWithSet terms = meeting_right terms

  fun meeting terms = #1 (meetingWithSet terms)

  (* A membership unfolded.  A rule's template leaves out the type of an
     unknown that heads none of its applications ([blastRule]'s
     [leave_types_out]), as the unknown of an instance of [!s. P s] does,
     and such an unknown can be the set of a membership another rule
     states.  Unfolded, it heads an application, where its type is
     compared, so it takes the one the membership's type instantiation
     gives it: a predicate on the item's type. *)
  fun applied (Const (_, [item_type]), item, set) =
        let
          fun reached (Var (variable, ty)) =
                (case !variable of
                     SOME assigned => reached assigned
                   | NONE =>
                       case ty of
                           Goal =>
                             Var (variable,
                                  (Const (fun_name, []) $ item_type) $
                                  Const ({Thy = "min", Name = "bool"}, []))
                         | _ => set)
            | reached _ = set
        in
          reached set $ item
        end
    | applied (_, item, set) = set $ item

  fun unfold (left, right) =
    case left of
        (head $ item) $ set =>
          if membership head then (applied (head, item, set), right)
          else unfold_right (left, right)
      | _ => unfold_right (left, right)
  and unfold_right (left, (head $ item) $ set) =
        (left, applied (head, item, set))
    | unfold_right _ = raise Fail "blastTerm.unfold: no membership"

  (* Two memberships as they are stated, assigned unknowns read through,
     one of them in an abstraction: a rule keeps the membership it is met
     at so ([blastRule.stated_crossed_with]).  [wkNorm] reduces it to the
     abstraction's body, which a membership in an unknown set, [a IN ?S],
     meets only unfolded, as [?S a], along the body's spine.  Where the
     two fail reduced, the unifiers compare them as they stand, item with
     item and set with set, as Isabelle's blast meets [a : ?S] with
     [x : {y. B y}]. *)
  fun stated_membership term =
    case term of
        Var (v, _) =>
          (case !v of
               SOME assigned => stated_membership assigned
             | NONE => NONE)
      | (head $ item) $ set =>
          if membership head then SOME (item, set) else NONE
      | _ => NONE

  fun abstraction_set set =
    case set of
        Abs _ => true
      | Var (v, _) =>
          (case !v of
               SOME assigned => abstraction_set assigned
             | NONE => false)
      | _ => false

  fun stated_memberships (t, u) =
    case stated_membership t of
        NONE => NONE
      | SOME (left as (_, left_set)) =>
          case stated_membership u of
              NONE => NONE
            | SOME (right as (_, right_set)) =>
                if abstraction_set left_set orelse abstraction_set right_set
                then SOME (left, right)
                else NONE

  (* Whether [unify] could succeed on the two terms, read without
     assigning anything or reading types, or could once their unknowns
     have values: an unassigned variable, or an application of one, could
     become anything, and so could a membership that meets an application
     [Unfolded] or [Awaiting].  Below the root, an assignment made in an
     earlier argument can also reduce a membership whose set has a
     variable head to anything else, and contract an abstraction,
     [\x. f (?h x)] to [f] where it gives [?h] the identity, so either
     might meet anything there.  At the root nothing is assigned first.
     Two stated memberships might also meet as they are stated.
     Only rigid structure the two do not share is a no. *)
  (* [settled] says that [weak] is [wkNorm], which leaves a weak normal
     term as it is, the function part of a weak normal application
     included; and since nothing is assigned here, a set [meet] read
     stays as it read it.  The measured reading polls in [weak], at
     every term. *)
  fun mightUnifyWith (poll, weak, same, settled) =
    let
      fun flexible term = is_Var (head_of term)
      fun flexible_set term =
        case membership_parts term of
            SOME (_, set) => flexible (weak set)
          | NONE => false
      fun might nested (t, u) =
        Portable.pointer_eq (t, u) orelse
        (poll (); compare nested (weak t, weak u)) orelse
        (case stated_memberships (t, u) of
             SOME ((item, set), (item', set')) =>
               might true (item, item') andalso might true (set, set')
           | NONE => false)
      and read nested (t, u) (nt, nu) =
        Portable.pointer_eq (t, u) orelse (poll (); compare nested (nt, nu))
      and functions (f, g) =
        if settled then read true (f, g) (f, g) else might true (f, g)
      and arguments (t, u) side =
        if settled then
          case side of
              LeftSet set => read true (t, u) (set, weak u)
            | RightSet set => read true (t, u) (weak t, set)
            | NoSet => might true (t, u)
        else might true (t, u)
      and compare nested (nt, nu) =
          flexible nt orelse flexible nu orelse
          nested andalso (flexible_set nt orelse flexible_set nu) orelse
          (case (nt, nu) of
               (Const (a, ats), Const (b, bts)) =>
                 a = b andalso mights (ats, bts)
             | (Abs (_, t'), Abs (_, u')) => might true (t', u')
             | (f $ t', g $ u') =>
                 (case meetingWithSet (nt, nu) of
                      (Positional, side) =>
                        functions (f, g) andalso arguments (t', u') side
                    | (Crossed, side) =>
                        (functions (f, g) andalso arguments (t', u') side)
                        orelse might nested (unfold (nt, nu))
                    | _ => true)
             | (Abs _, _) => nested
             | (_, Abs _) => nested
             | _ => same (nt, nu))
      (* Spelled out, not [ListPair.allEq (might true)], which would build
         a closure at every constant the two share. *)
      and mights (t :: ts, u :: us) =
            might true (t, u) andalso mights (ts, us)
        | mights ([], []) = true
        | mights _ = false
    in
      might false
    end

  val mightUnify = mightUnifyWith (fn () => (), wkNorm, aconv, true)
  fun mightUnifyMeasured checkpoint =
    mightUnifyWith
      (checkpoint, wkNormMeasured checkpoint, aconvMeasured checkpoint,
       false)

  fun noHook () = ()

  (* [poll] runs before each trail item is inspected, [note] after its
     assignment has been restored. *)
  fun clearTrail (poll, note, message) (State {ntrail, trail, ...}) mark =
    while !ntrail <> mark do
      (poll ();
       case !trail of
           [] => raise Fail message
         | v :: vs =>
             (v := NONE;
              trail := vs;
              ntrail := !ntrail - 1;
              note ()))

  fun clearTo state mark =
    clearTrail (noHook, noHook, "blastTerm.clearTo: invalid trail mark")
      state mark

  fun clearToWith note state mark =
    clearTrail (noHook, note, "blastTerm.clearToWith: invalid trail mark")
      state mark

  fun clearToMeasuredWith cleanup checkpoint state mark =
    (clearTrail
       (checkpoint, noHook,
        "blastTerm.clearToMeasured: invalid trail mark")
       state mark
     handle exn => (cleanup exn state mark; raise exn))

  fun clearToMeasured checkpoint state mark =
    clearToMeasuredWith
      (fn _ => fn cleanup_state => fn cleanup_mark =>
         clearTo cleanup_state cleanup_mark)
      checkpoint state mark

  fun assignmentsSince (State {trail, ntrail, ...}) mark =
    List.map (fn variable => (variable, !variable))
      (List.take (!trail, !ntrail - mark))

  fun restoreAssignments (state as State {trail, ntrail, ...})
        (mark, assignments) =
    (clearTo state mark;
     List.app
       (fn (variable, value) =>
          (variable := value;
           trail := variable :: !trail;
           ntrail := !ntrail + 1))
       (List.rev assignments))

  fun typed Goal = false
    | typed _ = true

  (* An assignment to a rule's variable is off the trail.  One made while
     a spelling the unifier may give up is compared is also kept in
     [locals], newest first, so that giving the spelling up can undo it:
     [guards] counts the spellings being compared.  A unification starts
     both afresh. *)
  fun local_assignments (State {locals, guards, ...}) =
    (locals := []; guards := 0; (locals, guards))

  fun assign_local (locals, guards) (v, value) =
    (v := SOME value;
     if !guards = 0 then () else locals := v :: !locals)

  fun undo_locals locals mark =
    case !locals of
        v :: vs =>
          if Portable.pointer_eq (!locals, mark) then ()
          else (v := NONE; locals := vs; undo_locals locals mark)
      | [] => ()

  fun unify state (vars, left, right) =
    let
      val State {ntrail, trail, ...} = state
      val mark = !ntrail
      val locals as (local_list, guards) = local_assignments state

      fun update (term as Var (v, ty), other, head) =
            if aconv (term, other) then true
            else if varOccur v other then false
            else if head andalso not (unify_types (ty, other)) then false
            else if mem_var (v, vars) then
              (assign_local locals (v, other); true)
            else if is_Var other andalso
                    mem_var (dest_Var other, vars)
            then (assign_local locals (dest_Var other, term); true)
            else
              (v := SOME other;
               trail := v :: !trail;
               ntrail := !ntrail + 1;
               true)
        | update _ = false

      and unify_types (ty, other) =
        not (typed ty) orelse
        (let val other_type = typeOf other
         in not (typed other_type) orelse unifyAux (ty, other_type) end)

      and unifyAux (t, u) = unifyAt (false, t, u)

      (* Identical subterms see the same variable assignments. They need
         no bindings, even if weak normalization would expose a redex.
         [head] says the heads of two applications that met: only there
         can an assignment's types differ (see blastRule.can_head),
         so only there are they compared.  Those are the function parts
         of two weak normal applications, met before anything is
         assigned, and [wkNorm] would leave them as they are. *)
      and unifyAt (head, t, u) =
        Portable.pointer_eq (t, u) orelse
        (case if head then NONE else stated_memberships (t, u) of
             NONE => unifyReduced (head, t, u)
           | SOME ((item, set), (item', set')) =>
               let
                 val trail_mark = !ntrail
                 val local_mark = !local_list
                 val _ = guards := !guards + 1
                 val reduced = unifyReduced (false, t, u)
               in
                 guards := !guards - 1;
                 reduced orelse
                 (clearTo state trail_mark;
                  undo_locals local_list local_mark;
                  unifyAux (item, item') andalso unifyAux (set, set'))
               end)

      and unifyReduced (head, t, u) =
        (case if head then (t, u) else (wkNorm t, wkNorm u) of
             (nt as Var _, nu) => update (nt, nu, head)
           | (nu, nt as Var _) => update (nt, nu, head)
           | (Const (a, ats), Const (b, bts)) =>
               a = b andalso unifysAux (ats, bts)
           | (Abs (_, t'), Abs (_, u')) => unifyAux (t', u')
           | (nt as f $ t', nu as g $ u') =>
               if meets_as_it_stands (meeting (nt, nu)) then
                 unifyAt (true, f, g) andalso unifyAux (t', u')
               else
                 let
                   val trail_mark = !ntrail
                   val local_mark = !local_list
                   val _ = guards := !guards + 1
                   val as_they_stand =
                     unifyAt (true, f, g) andalso unifyAux (t', u')
                 in
                   guards := !guards - 1;
                   as_they_stand orelse
                   (clearTo state trail_mark;
                    undo_locals local_list local_mark;
                    unifyAux (unfold (nt, nu)))
                 end
           | (nt, nu) => aconv (nt, nu))

      and unifysAux ([], []) = true
        | unifysAux (t :: ts, u :: us) =
            unifyAux (t, u) andalso unifysAux (ts, us)
        | unifysAux _ = false
    in
      unifyAux (left, right) orelse (clearTo state mark; false)
    end

  (* Unification compares operators first. Different rigid heads or
     arities fail without reaching the arguments. Membership, however,
     can unfold and expose a different head. *)
  fun clashCost (left, right) =
    let
      fun head (f $ _) n = head f (n + 1)
        | head f n = (f, n)
      val (a, n) = head left 0
      val (b, m) = head right 0
    in
      if rigid a andalso rigid b andalso
         not (membership a orelse membership b) andalso
         (n <> m orelse not (same_rigid_head (a, b)))
      then
        let
          (* wkNormMeasured polls on entry, for membership and once
             per spine node. The k+1 pairs thus cost n+m+6 down to
             n+m+6-2k. Each descent polls once, and the final mismatch
             uses aconvMeasured unless it compares two constants. *)
          val k = Int.min (n, m)
          val last =
            case (a, b) of
                (Const _, Const _) => if n = m then 0 else 1
              | _ => 1
        in
          SOME ((k + 1) * (n + m + 6 - k) + k + last)
        end
      else NONE
    end handle Overflow => NONE

  fun unifyMeasuredWith cleanup checkpoint state (vars, left, right) =
    let
      val State {ntrail, trail, ...} = state
      val mark = !ntrail
      val locals as (local_list, guards) = local_assignments state

      val weak = wkNormMeasured checkpoint
      val type_of = typeOfWith (checkpoint, weak)

      fun member_var value =
        existsMeasured checkpoint (fn other => value = other)

      val occurs = varOccurMeasured checkpoint

      fun update (term as Var (v, ty), other, head) =
            (checkpoint ();
             if aconvMeasured checkpoint (term, other) then ()
             else if occurs v other then raise UNIFY
             else
               (if head then unify_types (ty, other) else ();
                if member_var v vars then assign_local locals (v, other)
                else if is_Var other andalso
                        member_var (dest_Var other) vars
                then assign_local locals (dest_Var other, term)
                else
                  (v := SOME other;
                   trail := v :: !trail;
                   ntrail := !ntrail + 1)))
        | update _ = raise UNIFY

      and unify_types (ty, other) =
        if typed ty then
          let val other_type = type_of other
          in
            if typed other_type then unifyAux (true, ty, other_type)
            else ()
          end
        else ()

      and unifyAux (polled, t, u) = unifyAt (polled, false, t, u)

      (* [head] as in [unify]. *)

      and unifyAt (polled, head, t, u) =
        let
          val _ = if polled then checkpoint () else ()
        in
          case if head then NONE else stated_memberships (t, u) of
              NONE => unifyReduced (head, t, u)
            | SOME ((item, set), (item', set')) =>
                let
                  val trail_mark = !ntrail
                  val local_mark = !local_list
                in
                  (guards := !guards + 1;
                   unifyReduced (head, t, u);
                   guards := !guards - 1)
                  handle UNIFY =>
                    (guards := !guards - 1;
                     clearTrail
                       (checkpoint, noHook,
                        "blastTerm.unifyMeasuredWith: invalid trail mark")
                       state trail_mark;
                     undo_locals local_list local_mark;
                     unifyAux (true, item, item');
                     unifyAux (true, set, set'))
                end
        end

      and unifyReduced (head, t, u) =
          (case (weak t, weak u) of
              (nt as Var _, nu) => update (nt, nu, head)
            | (nu, nt as Var _) => update (nt, nu, head)
            | (Const (a, ats), Const (b, bts)) =>
                if a = b then unifysAux (ats, bts) else raise UNIFY
            | (Abs (_, t'), Abs (_, u')) => unifyAux (true, t', u')
            | (nt as f $ t', nu as g $ u') =>
                if meets_as_it_stands (meeting (nt, nu)) then
                  (unifyAt (true, true, f, g); unifyAux (true, t', u'))
                else
                  let
                    val trail_mark = !ntrail
                    val local_mark = !local_list
                  in
                    (guards := !guards + 1;
                     unifyAt (true, true, f, g);
                     unifyAux (true, t', u');
                     guards := !guards - 1)
                    handle UNIFY =>
                      (* An interrupted rollback is finished
                         by the cleanup below. *)
                      (guards := !guards - 1;
                       clearTrail
                         (checkpoint, noHook,
                          "blastTerm.unifyMeasuredWith: " ^
                          "invalid trail mark")
                         state trail_mark;
                       undo_locals local_list local_mark;
                       let val (t'', u'') = unfold (nt, nu)
                       in unifyAux (true, t'', u'') end)
                  end
            | (nt, nu) =>
                if aconvMeasured checkpoint (nt, nu) then ()
                else raise UNIFY)

      and unifysAux ([], []) = ()
        | unifysAux (t :: ts, u :: us) =
            (checkpoint ();
             unifyAux (true, t, u);
             unifysAux (ts, us))
        | unifysAux _ = raise UNIFY
    in
      ((unifyAux (false, left, right); true)
       handle UNIFY =>
                (clearToMeasuredWith cleanup checkpoint state mark; false)
            | exn => (cleanup exn state mark; raise exn))
    end

end
