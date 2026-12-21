structure blastTerm :> blastTerm =
struct

  open listUtil

  datatype term =
      Const of KernelSig.kernelname * term list
    | Skolem of string * term option ref list
    | Fvar of string
    | Goal
    | False
    | Var of term option ref
    | Bound of int
    | Abs of string * term
    | $ of term * term

  infix 9 $

  type var = term option ref

  datatype state = State of
    {trail : var list ref,
     ntrail : int ref}

  fun mkGoal p = Goal $ p

  fun isGoal (Goal $ _) = true
    | isGoal _ = false

  fun newState () = State {trail = ref [], ntrail = ref 0}

  fun trailSize (State {ntrail, ...}) = !ntrail

  fun trailVars (State {trail, ...}) = !trail

  fun is_Var (Var _) = true
    | is_Var _ = false

  fun dest_Var (Var v) = v
    | dest_Var _ = raise Fail "blastTerm.dest_Var"

  fun rand (_ $ x) = x
    | rand _ = raise Fail "blastTerm.rand"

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
    | aconv_structural (Skolem (a, _), Skolem (b, _)) = a = b
    | aconv_structural (Fvar a, Fvar b) = a = b
    | aconv_structural (Goal, Goal) = true
    | aconv_structural (False, False) = true
    | aconv_structural (left as Var v, u) =
        (case !v of
             SOME t => aconv (t, u)
           | NONE =>
               (case u of
                    Var w =>
                      (case !w of
                           SOME t => aconv (left, t)
                         | NONE => v = w)
                  | _ => false))
    | aconv_structural (t, Var v) =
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
           | (Skolem (a, _), Skolem (b, _)) => a = b
           | (Fvar a, Fvar b) => a = b
           | (Goal, Goal) => true
           | (False, False) => true
           | (Var v, u) =>
               (case !v of
                    SOME t => equal (t, u)
                  | NONE =>
                      (case u of
                           Var w =>
                             (case !w of
                                  SOME t => equal (Var v, t)
                                | NONE => v = w)
                         | _ => false))
           | (t, Var v) =>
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

  fun add_term_vars (Skolem (_, args), vars) =
        add_vars_vars (args, vars)
    | add_term_vars (Var v, vars) =
        (case !v of
             NONE => ins_var (v, vars)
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
             Skolem (_, args) => add_vars (args, accumulated)
           | Var v =>
               (case !v of
                    NONE => add_var (v, accumulated)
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
                        (Var v, accumulated)))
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

  fun norm term =
    case term of
        Skolem (_, []) => term
      | Skolem (name, args) => Skolem (name, vars_in_vars args)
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
      | Var v =>
          (case !v of
               NONE => term
             | SOME body => norm body)
      | f $ x =>
          (case norm f of
               Abs (_, body) => norm (subst_bound (x, body))
             | nf =>
                 let
                   val nx = norm x
                   fun application () =
                     if Portable.pointer_eq (f, nf) andalso
                        Portable.pointer_eq (x, nx)
                     then term
                     else nf $ nx
                 in
                   case (nf, nx) of
                       (head $ item, Abs (_, body)) =>
                         if membership head then
                           norm (subst_bound (item, body))
                         else application ()
                     | _ => application ()
                 end)
      | _ => term

  fun normMeasured checkpoint term =
    let
      val substitute = subst_bound_measured checkpoint

      fun normalize item =
        (checkpoint ();
         case item of
             Skolem (name, args) =>
               Skolem (name, vars_in_vars_measured checkpoint args)
           | Const (name, terms) =>
               Const (name, mapMeasured checkpoint normalize terms)
           | Var v =>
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
        Var v =>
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
             | _ => NONE)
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
             Var v =>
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
             (head $ argument) $ set =>
               if membership head then
                 (case weak set of
                      Abs (_, body) => SOME (substitute (argument, body))
                    | _ => NONE)
               else NONE
           | _ => NONE)
    in
      weak term
    end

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
      and occ level (Var w) = occ_var level w
        | occ level (Skolem (_, args)) = occ_vars level args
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
             Var w =>
               v = w orelse
               (case !w of
                    NONE => false
                  | SOME body => occ level body)
           | Skolem (_, args) => occ_vars level args
           | Bound i => level <= i
           | Abs (_, body) => occ (level + 1) body
           | f $ x => occ level x orelse occ level f
           | _ => false)
      and occ_vars level =
        existsMeasured checkpoint (fn variable => occ level (Var variable))
    in
      occ 0
    end

  exception UNIFY

  (* A set is a predicate, so [item IN set] and [set item] are one
     proposition.  Blast holds membership as the spelling of an application
     of a variable to one argument, but [Q x y] stays applied, and a rule
     about [Sigma] states [y IN Q x]; a rule about a compound set states
     [UNCURRY c p] where blast holds [p IN UNCURRY f].  The classical
     engine's unifier meets the two by unfolding a membership that faces an
     application, and so does this one.  It does so only where the set and
     the application have the same rigid head, the one case where the
     unfolded membership can unify with it, and only once comparing the
     terms as they stand has failed, so every unifier found before is found
     the same way.  The terms as they stand can unify only where that head
     is membership itself.  The set has to be an application itself, as
     [Q x] and [UNCURRY f] are.  A set that is a constant alone is how
     blast spells a predicate on the way in, so it faces an application of
     itself only where an instantiation has built one: a set rule then
     reaches a predicate the search introduced, which Isabelle, whose sets
     and predicates have distinct types, never applies to it.  A set that
     is an unassigned variable has no head to meet: [?x IN ?S] would meet
     any application, [?S] taking its function whatever its type, as [~A]
     gives [?S := $~] whatever [?x] ranges over, and the replay could only
     reject the proof. *)
  fun membership_parts ((head $ item) $ set) =
        if membership head then SOME (item, set) else NONE
    | membership_parts _ = NONE

  fun same_rigid_head (Const (left, _), Const (right, _)) = left = right
    | same_rigid_head (Fvar left, Fvar right) = left = right
    | same_rigid_head (Skolem (left, _), Skolem (right, _)) = left = right
    | same_rigid_head _ = false

  fun meets (set, other as _ $ _) =
        (case wkNorm set of
             set as _ $ _ => same_rigid_head (head_of set, head_of other)
           | _ => false)
    | meets _ = false

  fun crossing (left, right) =
    case membership_parts left of
        SOME (item, set) =>
          if meets (set, right) then SOME (set $ item, right) else NONE
      | NONE =>
          (case membership_parts right of
               SOME (item, set) =>
                 if meets (set, left) then SOME (left, set $ item) else NONE
             | NONE => NONE)

  (* Whether [unify] could succeed on the two terms, read without
     assigning anything: an unassigned variable, or an application of
     one, could become anything, and so could a membership whose set
     has a variable head, which an assignment could give a head to cross
     with.  Below the root, an assignment made in an earlier argument can
     also reduce such a membership to anything else, so it might meet an
     atom or an abstraction there too; at the root nothing is assigned
     first.  Only rigid structure the two do not share is a no. *)
  fun mightUnifyWith (poll, weak, same) =
    let
      fun flexible term = is_Var (head_of term)
      fun flexible_set term =
        case membership_parts term of
            SOME (_, set) => flexible (weak set)
          | NONE => false
      fun might nested (t, u) =
        Portable.pointer_eq (t, u) orelse
        let
          val _ = poll ()
          val (nt, nu) = (weak t, weak u)
        in
          flexible nt orelse flexible nu orelse
          (case (nt, nu) of
               (Const (a, ats), Const (b, bts)) =>
                 a = b andalso mights (ats, bts)
             | (Abs (_, t'), Abs (_, u')) => might true (t', u')
             | (f $ t', g $ u') =>
                 (case crossing (nt, nu) of
                      SOME crossed =>
                        (might true (f, g) andalso might true (t', u')) orelse
                        might nested crossed
                    | NONE =>
                        flexible_set nt orelse flexible_set nu orelse
                        (might true (f, g) andalso might true (t', u')))
             | _ =>
                 same (nt, nu) orelse
                 nested andalso (flexible_set nt orelse flexible_set nu))
        end
      (* Spelled out, not [ListPair.allEq (might true)], which would build
         a closure at every constant the two share. *)
      and mights (t :: ts, u :: us) =
            might true (t, u) andalso mights (ts, us)
        | mights ([], []) = true
        | mights _ = false
    in
      might false
    end

  val mightUnify = mightUnifyWith (fn () => (), wkNorm, aconv)
  fun mightUnifyMeasured checkpoint =
    mightUnifyWith
      (checkpoint, wkNormMeasured checkpoint, aconvMeasured checkpoint)

  fun noHook () = ()

  (* [poll] runs before each trail item is inspected, [note] after its
     assignment has been restored. *)
  fun clearTrail (poll, note, message) (State {ntrail, trail}) mark =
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

  (* Undo the assignments made since [mark] and since [locals]: those to
     trailed variables and those to the local [vars], which the trail does
     not record. *)
  fun undoSince state (mark, locals) local_bound =
    let
      fun undo [] = []
        | undo (bound as v :: vs) =
            if Portable.pointer_eq (bound, locals) then bound
            else (v := NONE; undo vs)
    in
      clearTo state mark;
      local_bound := undo (!local_bound)
    end

  fun unify state (vars, left, right) =
    let
      val State {ntrail, trail} = state
      val mark = !ntrail
      val local_bound = ref []
      fun bind_local v other =
        (v := SOME other; local_bound := v :: !local_bound)

      fun update (term as Var v, other) =
            if aconv (term, other) then true
            else if varOccur v other then false
            else if mem_var (v, vars) then (bind_local v other; true)
            else if is_Var other andalso
                    mem_var (dest_Var other, vars)
            then (bind_local (dest_Var other) term; true)
            else
              (v := SOME other;
               trail := v :: !trail;
               ntrail := !ntrail + 1;
               true)
        | update _ = false

      (* Identical subterms see the same variable assignments. They need
         no bindings, even if weak normalization would expose a redex. *)
      fun unifyAux (terms as (t, u)) =
        Portable.pointer_eq terms orelse
        (case (wkNorm t, wkNorm u) of
             (nt as Var _, nu) => update (nt, nu)
           | (nu, nt as Var _) => update (nt, nu)
           | (Const (a, ats), Const (b, bts)) =>
               a = b andalso unifysAux (ats, bts)
           | (Abs (_, t'), Abs (_, u')) => unifyAux (t', u')
           | (nt as f $ t', nu as g $ u') =>
               (case crossing (nt, nu) of
                    NONE => unifyAux (f, g) andalso unifyAux (t', u')
                  | SOME crossed =>
                      let val saved = (!ntrail, !local_bound)
                      in
                        (unifyAux (f, g) andalso unifyAux (t', u')) orelse
                        (undoSince state saved local_bound;
                         unifyAux crossed)
                      end)
           | (nt, nu) => aconv (nt, nu))

      and unifysAux ([], []) = true
        | unifysAux (t :: ts, u :: us) =
            unifyAux (t, u) andalso unifysAux (ts, us)
        | unifysAux _ = false
    in
      unifyAux (left, right) orelse (clearTo state mark; false)
    end

  fun unifyMeasuredWith cleanup checkpoint state (vars, left, right) =
    let
      val State {ntrail, trail} = state
      val mark = !ntrail
      val local_bound = ref []
      fun bind_local v other =
        (v := SOME other; local_bound := v :: !local_bound)

      val weak = wkNormMeasured checkpoint

      fun member_var value =
        existsMeasured checkpoint (fn other => value = other)

      val occurs = varOccurMeasured checkpoint

      fun update (term as Var v, other) =
            (checkpoint ();
             if aconvMeasured checkpoint (term, other) then ()
             else if occurs v other then raise UNIFY
             else if member_var v vars then bind_local v other
             else if is_Var other andalso
                     member_var (dest_Var other) vars
             then bind_local (dest_Var other) term
             else
               (v := SOME other;
                trail := v :: !trail;
                ntrail := !ntrail + 1))
        | update _ = raise UNIFY

      fun unifyAux polled (t, u) =
        let
          val _ = if polled then checkpoint () else ()
        in
          case (weak t, weak u) of
              (nt as Var _, nu) => update (nt, nu)
            | (nu, nt as Var _) => update (nt, nu)
            | (Const (a, ats), Const (b, bts)) =>
                if a = b then unifysAux (ats, bts) else raise UNIFY
            | (Abs (_, t'), Abs (_, u')) => unifyAux true (t', u')
            | (nt as f $ t', nu as g $ u') =>
                (case crossing (nt, nu) of
                     NONE => (unifyAux true (f, g); unifyAux true (t', u'))
                   | SOME crossed =>
                       let val saved = (!ntrail, !local_bound)
                       in
                         (unifyAux true (f, g); unifyAux true (t', u'))
                         handle UNIFY =>
                           (undoSince state saved local_bound;
                            unifyAux true crossed)
                       end)
            | (nt, nu) =>
                if aconvMeasured checkpoint (nt, nu) then ()
                else raise UNIFY
        end

      and unifysAux ([], []) = ()
        | unifysAux (t :: ts, u :: us) =
            (checkpoint ();
             unifyAux true (t, u);
             unifysAux (ts, us))
        | unifysAux _ = raise UNIFY
    in
      ((unifyAux false (left, right); true)
       handle UNIFY =>
                (clearToMeasuredWith cleanup checkpoint state mark; false)
            | exn => (cleanup exn state mark; raise exn))
    end

end
