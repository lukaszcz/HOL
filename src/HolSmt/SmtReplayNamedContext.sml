(* Shared compact syntax and fixed kernel rules. No operand is expanded. *)
structure SmtReplayNamedContext :> SmtReplayNamedContext =
struct
  structure O = SmtReplayRuleObservation
  val ERR = Feedback.mk_HOL_ERR "SmtReplayNamedContext"
  datatype boundary = Empty | Leaf of int | Split of boundary * boundary
  fun make_tree start count =
    if count = 0 then Empty
    else if count = 1 then Leaf start
    else let val half = count div 2 in
      Split (make_tree start half, make_tree (start + half) (count - half))
    end
  fun tree_term terms Empty = boolSyntax.T
    | tree_term terms (Leaf index) = Vector.sub (terms, index)
    | tree_term terms (Split (left, right)) =
        boolSyntax.mk_conj (tree_term terms left, tree_term terms right)
  fun project tree theorem =
    let
      fun collect Empty _ acc = acc
        | collect (Leaf _) proof acc = proof :: acc
        | collect (Split (left, right)) proof acc =
            let val acc = collect left (O.CONJUNCT1 proof) acc
            in collect right (O.CONJUNCT2 proof) acc end
    in List.rev (collect tree theorem []) end
  fun tree_proof proofs Empty = boolTheory.TRUTH
    | tree_proof proofs (Leaf index) = Vector.sub (proofs, index)
    | tree_proof proofs (Split (left, right)) =
        O.CONJ (tree_proof proofs left) (tree_proof proofs right)

  datatype 'node view = Atom | Constant of Term.term
    | Application of 'node * 'node
  fun constructor_rhs names (Application (operator,operand)) =
        SOME (Term.mk_comb (names operator,names operand))
    | constructor_rhs _ (Constant atom) = SOME atom
    | constructor_rhs _ Atom = NONE
  datatype 'node primitive = ReflexiveName of 'node
    | Symmetry | Transitivity | Congruence | EqualityMP
    | ApplyNamedArgument of 'node | ImplicationMP
  fun primitive_using invalid names recipe proofs =
    case (recipe,proofs) of
        (ReflexiveName node,[]) => O.REFL (names node)
      | (Symmetry,[proof]) => O.SYM proof
      | (Transitivity,[left,right]) => O.TRANS left right
      | (Congruence,[left,right]) => O.MK_COMB (left,right)
      | (EqualityMP,[equality,proof]) => O.EQ_MP equality proof
      | (ApplyNamedArgument node,[proof]) => O.AP_THM proof (names node)
      | (ImplicationMP,[law,premise]) => O.MP law premise
      | _ => raise invalid ()

  type profile =
    {raw:IntInf.int,inc:IntInf.int,ann:IntInf.int,ty:IntInf.int}
  datatype shape = HeldSyntax of Term.term
    | EqualitySyntax of shape * shape | ApplicationSyntax of shape * shape
  fun describe_shape observe (profile:Term.term -> profile)
      type_work same_type shape =
    (observe shape;case shape of
        HeldSyntax term=>let val p=profile term in(p,Term.type_of term)end
      | ApplicationSyntax(function,argument)=>
          let val(f,ty)=describe_shape observe profile type_work same_type
                function
              val(x,argument_type)=describe_shape observe profile
                type_work same_type argument
              val(domain,range)=Type.dom_rng ty
              val _=if same_type domain argument_type then ()else
                raise ERR "freeze" "constructor argument type differs"
              val own=type_work range
          in({raw=1+ #raw f+ #raw x,inc=1+ #inc f+ #inc x,
            ann=own+ #ann f+ #ann x,ty=own}:profile,range)end
      | EqualitySyntax(left,right)=>
          let val(a,ty)=describe_shape observe profile type_work same_type
                left
              val(b,wanted)=describe_shape observe profile type_work
                same_type right
              val _=if same_type ty wanted then ()else
                raise ERR "freeze" "constructor result type differs"
          in({raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
            ann=6+3* #ty a+ #ann a+ #ann b,ty=1}:profile,Type.bool)end)
  fun realize_shape observe shape=
    (observe shape;case shape of HeldSyntax term=>term
      | ApplicationSyntax(left,right)=>Term.mk_comb
          (realize_shape observe left,realize_shape observe right)
      | EqualitySyntax(left,right)=>boolSyntax.mk_eq
          (realize_shape observe left,realize_shape observe right))
  type admission =
    {pay:IntInf.int -> unit,member:Term.term -> bool,
     template_limit:int,type_work_limit:int,error:string -> exn}
  type fixed_admission =
    {pay:IntInf.int -> unit,
     template_limit:int,type_work_limit:int,error:string -> exn}
  fun type_weight_using pay error ceiling root =
    let val memo=ref ([]:(Type.hol_type * IntInf.int) list)
        fun spend amount=pay (IntInf.fromInt amount)
        fun find _ []=NONE
          | find ty ((old,n)::rest)=
              (spend 1;if Portable.pointer_eq (ty,old) then SOME n
               else find ty rest)
        fun visit ty=case find ty (!memo) of SOME n=>n | NONE=>
          let val _=spend 1
              val n=if Type.is_vartype ty then
                  let val bytes=String.size (Type.dest_vartype ty)
                      val _=spend bytes
                  in 1+IntInf.fromInt bytes end
                else List.foldl (fn(child,total)=>total+visit child) 1
                  (#2 (Type.dest_type ty))
              val _=if n<=ceiling then () else
                raise error "native Type work exceeded"
              val _=memo:=(ty,n):: !memo
          in n end
    in visit root end
  fun type_weight (admission:admission) = type_weight_using
    (#pay admission) (#error admission)
    (IntInf.fromInt (#type_work_limit admission))
  fun inspector_using (admission:admission) storage =
    let val cap=IntInf.fromInt (#template_limit admission)
        val ceiling=IntInf.fromInt (#type_work_limit admission)
        fun spend amount=(#pay admission) (IntInf.fromInt amount)
        fun fail message=raise (#error admission) message
        val {find,publish}=storage spend
        fun profile term=case find term of SOME value=>value
          | NONE=>
          let val _=spend 1
              val own=type_weight admission (Term.type_of term)
              val value:profile=if Term.is_comb term then
                  let val (a,b)=Term.dest_comb term
                      val x=profile a val y=profile b
                  in {raw=1+ #raw x+ #raw y,inc=1+ #inc x+ #inc y,
                      ann=own+ #ann x+ #ann y,ty=own} end
                else if Term.is_abs term then
                  fail "binder requires its actual local native admission"
                else if Term.is_var term then
                  if (#member admission) term then
                    {raw=1,inc=1,ann=own,ty=own}
                  else fail "unowned compact variable"
                else if Term.is_const term then
                  {raw=1,inc=1,ann=own,ty=own}
                else fail "unknown compact syntax"
              val _=if #raw value<=cap andalso #inc value<=cap then () else
                fail "native compact template exceeded"
              val _=if #ann value<=ceiling then () else
                fail "native annotations exceeded"
              val _=publish term value
          in value end
    in {profile=profile} end
  (* Public admission callbacks keep their original per-inspector list.
     Only an authentic frozen block selects the persistent private store. *)
  fun inspector admission = inspector_using admission (fn spend =>
    let val memo=ref ([]:(Term.term * profile) list)
        fun find _ []=NONE
          | find term ((old,value)::rest)=
              (spend 1;
               if Portable.pointer_eq (term,old) then SOME value
               else find term rest)
    in {find=fn term=>find term (!memo),
        publish=fn term=>fn value=>memo:=(term,value):: !memo} end)
  fun prepare_fixed_quoted quote conclusion proof_hypotheses
      (admission:fixed_admission) profile names
      recipe proofs =
    let val cap=IntInf.fromInt (#template_limit admission)
        val ceiling=IntInf.fromInt (#type_work_limit admission)
        fun fail message=raise (#error admission) message
        fun eq (a:profile) (b:profile):profile=
          {raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
           ann=6+3* #ty a+ #ann a+ #ann b,ty=1}
        fun app a b=
          let val f=profile a val x=profile b
              val ty= #2 (Type.dom_rng (Term.type_of a))
              val own=type_weight_using (#pay admission) (#error admission)
                ceiling ty
          in {raw=1+ #raw f+ #raw x,inc=1+ #inc f+ #inc x,
              ann=own+ #ann f+ #ann x,ty=own}:profile end
        val _=List.app (fn proof=>ignore (profile (conclusion proof))) proofs
        fun equation proof=boolSyntax.dest_eq (conclusion proof)
        fun held term=HeldSyntax term
        val (result,shape)=case (recipe,proofs) of
            (ReflexiveName node,[])=>
              let val x=names node val p=profile x
              in (eq p p,EqualitySyntax (held x,held x)) end
          | (Symmetry,[proof])=>let val(a,b)=equation proof
              in (eq (profile b) (profile a),
                  EqualitySyntax(held b,held a)) end
          | (Transitivity,[left,right])=>
              let val(a,_)=equation left val(_,c)=equation right
              in (eq (profile a) (profile c),
                  EqualitySyntax(held a,held c)) end
          | (Congruence,[left,right])=>
              let val(a,b)=equation left val(x,y)=equation right
              in (eq (app a x) (app b y),EqualitySyntax
                  (ApplicationSyntax(held a,held x),
                   ApplicationSyntax(held b,held y))) end
          | (EqualityMP,[equality,_])=>
              let val(_,b)=equation equality in (profile b,held b) end
          | (ApplyNamedArgument node,[proof])=>
              let val(a,b)=equation proof val x=names node
              in (eq (app a x) (app b x),EqualitySyntax
                  (ApplicationSyntax(held a,held x),
                   ApplicationSyntax(held b,held x))) end
          | (ImplicationMP,[law,_])=>
              let val(_,right)=boolSyntax.dest_imp_only (conclusion law)
              in (profile right,held right) end
          | _=>fail "incorrect fixed recipe arity"
        val _=if #raw result<=cap andalso #inc result<=cap then () else
          fail "native result template exceeded"
        val hypotheses=List.concat (List.map proof_hypotheses proofs)
        fun weight (p:profile)= #raw p+ #inc p+ #ann p
        val portfolio=List.foldl (fn(term,total)=>
          total+weight (profile term)) (1+weight result) hypotheses
        val _=if portfolio<=ceiling then () else
          fail "native result/Hyp/Type work exceeded"
        val count=IntInf.fromInt (List.length hypotheses)
        val amount=portfolio+count*(count+2)+20
        val _=quote amount
    in {proofs=proofs,shape=shape,hypotheses=hypotheses} end
  fun prepare_fixed_observed conclusion proof_hypotheses
      (admission:fixed_admission) profile names opcode proofs =
    prepare_fixed_quoted (#pay admission) conclusion proof_hypotheses
      admission profile names opcode proofs
  fun matches (HeldSyntax held) actual=
        Portable.pointer_eq(held,actual) orelse
        (Thm.kernelid="stdknl" andalso Term.aconv held actual)
    | matches (ApplicationSyntax(a,b)) actual=
        Term.is_comb actual andalso
        let val(x,y)=Term.dest_comb actual
        in matches a x andalso matches b y end
    | matches (EqualitySyntax(a,b)) actual=
        Term.is_comb actual andalso
        let val(f,y)=Term.dest_comb actual
        in Term.is_comb f andalso
          let val(c,x)=Term.dest_comb f
          in Term.is_const c andalso
            Term.same_const c boolSyntax.equality andalso
            matches a x andalso matches b y end end

  datatype boolean_rule = PolicyImplicationMP | PolicyConjunction
    | PolicyConjunctLeft | PolicyConjunctRight
  datatype boolean_shape = PBHeld of Term.term
    | PBConjunction of boolean_shape * boolean_shape
  (* Boolean expression grammar only. This does not select or execute a
     proof rule and cannot upgrade a model to a checked theorem. *)
  fun boolean_syntax observe shape=
    (observe shape;case shape of PBHeld term=>HeldSyntax term
      | PBConjunction(a,b)=>ApplicationSyntax(ApplicationSyntax
          (HeldSyntax boolSyntax.conjunction,boolean_syntax observe a),
          boolean_syntax observe b))
  fun prepare_boolean_quoted quote conclusion proof_hypotheses
      (admission:fixed_admission) profile
      opcode proofs =
    let val cap=IntInf.fromInt (#template_limit admission)
        val ceiling=IntInf.fromInt (#type_work_limit admission)
    val _=List.app (fn proof=>ignore(profile(conclusion proof))) proofs
    fun concl proof=conclusion proof
    val shape=case(opcode,proofs) of
        (PolicyImplicationMP,[law,_])=>
          PBHeld(#2(boolSyntax.dest_imp(concl law)))
      | (PolicyConjunction,[a,b])=>
          PBConjunction(PBHeld(concl a),PBHeld(concl b))
      | (PolicyConjunctLeft,[proof])=>
          PBHeld(#1(boolSyntax.dest_conj(concl proof)))
      | (PolicyConjunctRight,[proof])=>
          PBHeld(#2(boolSyntax.dest_conj(concl proof)))
      | _=>raise (#error admission) "incorrect fixed rule arity"
    fun binary (a:profile) (b:profile)
          :profile=
      {raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
       ann=9+ #ann a+ #ann b,ty=1}
    fun describe(PBHeld term)=profile term
      | describe(PBConjunction(a,b))=binary(describe a)(describe b)
    val result=describe shape
    val _=if #raw result<= cap andalso
        #inc result<= cap then () else
      raise (#error admission) "native compact result exceeded"
    val hypotheses=List.concat(List.map proof_hypotheses proofs)
    fun weight(p:profile)= #raw p+ #inc p+ #ann p
    val amount=List.foldl (fn(term,total)=>total+weight(profile term))
      (1+weight result) hypotheses
    val _=if amount<= ceiling then () else
      raise (#error admission) "native result/Hyp/Type work exceeded"
    val count=IntInf.fromInt(length hypotheses)
    val _=quote (amount+count*(count+2)+20)
    in {shape=shape,hypotheses=hypotheses} end
  fun prepare_boolean_observed conclusion proof_hypotheses
      (admission:fixed_admission) profile opcode proofs =
    prepare_boolean_quoted (#pay admission) conclusion proof_hypotheses
      admission profile opcode proofs
  fun boolean_using invalid opcode proofs =
    case(opcode,proofs) of
              (PolicyImplicationMP,[a,b])=>O.MP a b
            | (PolicyConjunction,[a,b])=>O.CONJ a b
            | (PolicyConjunctLeft,[proof])=>
                O.CONJUNCT1 proof
            | (PolicyConjunctRight,[proof])=>
                O.CONJUNCT2 proof
            | _=>raise invalid ()

  type ('node,'proof) equality_operations =
    {key:'node -> int,same:'node * 'node -> bool,
     application:'node -> ('node * 'node) option,
     reflexive:'node -> 'proof,symmetry:'proof -> 'proof,
     transitivity:'proof -> 'proof -> 'proof,
     congruence:'proof * 'proof -> 'proof,definition:'node -> 'proof,
     error:string -> exn}
  fun equality_programme (operations:('node,'proof) equality_operations)
      {rule,left,right,premises=compact} =
    let
    fun symmetric_chain () =
      let
        val neighbors = ref (Redblackmap.mkDict Int.compare)
        fun add (from,to,proof) =
          let val key = (#key operations) from in
            neighbors := Redblackmap.insert (!neighbors,key,
              (to,proof) :: Option.getOpt
                (Redblackmap.peek (!neighbors,key),[])) end
        val _ = List.app (fn ((a,b),proof) =>
          (add (a,b,proof);add (b,a,(#symmetry operations) proof))) compact
        fun search [] [] _ = raise (#error operations)
              "no symmetric transitivity path"
          | search [] back seen = search (List.rev back) [] seen
          | search ((node,path) :: rest) back seen =
              if (#same operations) (node,right) then path else
                let
                  fun enqueue ((next,proof),(back,seen)) =
                    if Redblackset.member (seen,(#key operations) next) then
                      (back,seen)
                    else ((next,(#transitivity operations) path proof) :: back,
                      Redblackset.add (seen,(#key operations) next))
                  val (back,seen) = List.foldl enqueue (back,seen)
                    (Option.getOpt (Redblackmap.peek
                      (!neighbors,(#key operations) node),[]))
                in search rest back seen end
      in search [(left,(#reflexive operations) left)] []
        (Redblackset.singleton Int.compare ((#key operations) left)) end
    val memo = ref (Redblackmap.mkDict
      (fn ((a,b),(c,d)) => case Int.compare (a,c) of
         EQUAL => Int.compare (b,d) | result => result))
    fun prove (lhs,rhs) =
      if (#same operations) (lhs,rhs) then (#reflexive operations) lhs
      else case List.find
          (fn ((a,b),_) => (#same operations) (a,lhs) andalso (#same
            operations) (b,rhs)) compact of
        SOME (_,proof) => proof
      | NONE => (case List.find
          (fn ((a,b),_) => (#same operations) (a,rhs) andalso (#same
            operations) (b,lhs)) compact of
            SOME (_,proof) => (#symmetry operations) proof
          | NONE =>
              let val key = ((#key operations) lhs,(#key operations) rhs) in
                case Redblackmap.peek (!memo,key) of SOME proof => proof
                | NONE =>
                    let
                      val proof = case ((#application operations)
                        lhs,(#application operations) rhs) of
                        (SOME (f,x),SOME (g,y)) =>
                          (#transitivity operations) ((#definition
                            operations) lhs)
                            ((#transitivity operations)
                              ((#congruence operations) (prove (f,g),prove
                                (x,y)))
                              ((#symmetry operations) ((#definition
                                operations) rhs)))
                      | _ => raise (#error operations)
                          "unproved congruence leaf"
                      val _ = memo := Redblackmap.insert (!memo,key,proof)
                    in proof end
              end)
    val proof = case rule of
        "refl" => if List.null compact andalso (#same operations)
          (left,right) then
            (#reflexive operations) left
          else raise (#error operations) "invalid reflexivity endpoints"
      | "symm" => (case compact of
            [((a,b),proof)] => if (#same operations) (a,right) andalso
              (#same operations) (b,left) then
                (#symmetry operations) proof else raise (#error operations)
                  "invalid symmetry endpoints"
          | _ => raise (#error operations) "symmetry expects one premise")
      | "trans" =>
          let
            (* Preserve solver premise order. The collection above is
               reversed solely while preparing checked projections. *)
            fun chain [] _ = raise (#error operations) "empty transitivity"
              | chain [((a,b),proof)] expected =
                  if (#same operations) (a,expected) andalso (#same
                    operations) (b,right) then proof else
                    raise (#error operations)
                      "transitivity endpoint mismatch"
              | chain (((a,b),proof) :: rest) expected =
                  if (#same operations) (a,expected) then (#transitivity
                    operations) proof (chain rest b) else
                    raise (#error operations) "transitivity chain mismatch"
          in chain (List.rev compact) left end
      | "cong" => prove (left,right)
      | "trans-star" => symmetric_chain ()
      | _ => raise (#error operations) "unknown equality procedure"
    in proof end

  datatype named_inst_shape = NamedInstVariable of string * Type.hol_type
    | NamedInstConstant of Term.term * Type.hol_type
    | NamedInstApplication of named_inst_shape * named_inst_shape
  type named_inst_admission =
    {pay:IntInf.int -> unit,type_weight:Type.hol_type -> IntInf.int,
     member:Term.term -> bool,template_limit:int,type_work_limit:int,
     error:string -> string -> exn}
  fun prepare_named_inst_using result_events
      (admission:named_inst_admission)
      {substitution,theorem} =
    let val pay= #pay admission
        fun spend n=pay (IntInf.fromInt n)
        val ceiling=IntInf.fromInt (#type_work_limit admission)
        val template_limit= #template_limit admission
        val type_total=ref (0:IntInf.int)
        fun type_work ty =
          let val value=(#type_weight admission) ty
              val total= !type_total+value
              val _=if total<=ceiling then type_total:=total else
                raise (#error admission) "policy_closed_inst"
                  "native Type portfolio exceeded"
          in value end
        fun same_type left right =
          let val a = type_work left val b = type_work right
              val _ = pay (1+a+b)
          in Type.compare (left,right) = EQUAL end
        fun var_data term =
          (spend 2;
           if Term.is_var term then Term.dest_var term else
             raise (#error admission) "policy_closed_inst"
               "schema substitution must be variable to named variable")
        fun same_variable (name,ty) (other,wanted) =
          (spend (String.size name + String.size other + 1);
           name = other andalso same_type ty wanted)
        fun validate_substitution [] = ()
          | validate_substitution ({redex,residue}::rest) =
            let val _ = spend 1
                val source = var_data redex
                val target = var_data residue
                val _ = if same_type (#2 source) (#2 target) then () else
                  raise (#error admission) "policy_closed_inst"
                    "different schema substitution types"
                val _ = if (#member admission) residue then ()
                  else raise (#error admission) "guard"
                    "unowned compact variable"
                fun coherent [] = ()
                  | coherent ({redex,residue}::tail) =
                    (spend 1;
                     if same_variable source (var_data redex) andalso
                         not (same_variable target (var_data residue)) then
                       raise (#error admission) "policy_closed_inst"
                         "conflicting repeated schema hole"
                     else coherent tail)
                val _ = coherent rest
            in validate_substitution rest end
        val _ = validate_substitution substitution
        val _ = spend 2
        val input = Thm.concl theorem
        val hypotheses = Thm.hyp theorem
        val _ = if null hypotheses then () else
          raise (#error admission) "policy_closed_inst" "schema is not closed"
        val _ = spend 2
        val tag = Thm.tag theorem
        val (oracles,_) = Tag.dest_tag tag
        val _ = spend 1
        val _ = if null (Tag.axioms_of tag) then () else
          raise (#error admission) "policy_closed_inst"
            "unexpected schema axioms"
        fun oracle_check [] = ()
          | oracle_check (oracle::rest) =
            let val _ = spend 1
                val _ = spend (String.size oracle + 9)
                val _ = if oracle = "DISK_THM" then () else
                  raise (#error admission) "policy_closed_inst"
                    "unexpected schema tag"
            in oracle_check rest end
        val _ = oracle_check oracles
        (* Same size-first order as the template cap. No output or Type
           work is inferred from a caller coefficient or constructed Term. *)
        fun raw [] count = count
          | raw (current::rest) count =
            (spend 1;
             if count >= template_limit then
               raise (#error admission) "guard"
                 "expanded compact proof template"
             else
               let val _ = spend 1
               in if Term.is_comb current then
                    let val _ = spend 4
                        val (left,right) = Term.dest_comb current
                    in raw (left::right::rest) (count+1) end
                  else
                    (spend 1;
                     if Term.is_abs current then
                       raise (#error admission) "policy_closed_inst"
                         "binder schema requires a bounded local proof block"
                     else raw rest (count+1))
               end)
        val _ = spend 1
        val raw_nodes = raw [input] 0
        fun replacement source [] = NONE
          | replacement source ({redex,residue}::rest) =
            (spend 1;
             if same_variable source (var_data redex) then SOME residue
             else replacement source rest)
        (* Profile every actual input annotation and the corresponding
           future output annotation. Variable replacements preserve Type
           exactly; constants/apps are untouched. Pay future local matches
           before INST, including equal-name cloned variable comparisons. *)
        fun derive current =
          let val _ = spend 2
              val ty = Term.type_of current
              val annotation = type_work ty
              val _ = pay (1+annotation)
              val _ = spend 1
          in if Term.is_var current then
              let val source = var_data current
                  val output = case replacement source substitution of
                      SOME residue => residue | NONE => current
                  val _ = if (#member admission) output
                    then ()
                    else raise (#error admission) "guard"
                      "unowned compact variable"
                  val (name,wanted) = var_data output
                  val _ = pay
                    (7+2*IntInf.fromInt (String.size name)+2*annotation)
                  val _ = spend 1
              in NamedInstVariable (name,wanted) end
             else if Term.is_comb current then
              let val _ = spend 2
                  val (left,right) = Term.dest_comb current
                  val a = derive left val b = derive right
                  val _ = pay (6+2*annotation)
                  val _ = spend 1
              in NamedInstApplication (a,b) end
             else
              let val _ = spend 1
                  val _ = if Term.is_const current then () else
                    raise (#error admission) "policy_closed_inst"
                      "unknown closed schema syntax"
                  val _ = spend 3
                  val {Thy,Name,...} = Term.dest_thy_const current
                  val bytes = IntInf.fromInt (String.size Thy) +
                    IntInf.fromInt (String.size Name)
                  val _ = pay (6+2*annotation+2*bytes)
                  val _ = spend 1
              in NamedInstConstant (current,ty) end
          end
        val shape = derive input
        (* Output Raw/Inclusive equal the measured binder-free input, not
           an expanded graph coefficient. Repeated annotation debit above
           is cumulative and independent of the syntax cap. *)
        val _ = pay (2*IntInf.fromInt raw_nodes)
        (* Future INST call and the result's empty Leaves/counter/
           Dependency/Edge events. *)
        val _ = pay (1+result_events)
    in {shape=shape,oracles=oracles} end
  fun prepare_named_inst admission request=
    prepare_named_inst_using 6 admission request

  (* Successful compact syntax only: no theorem, dependency, Source or
     callback result is retained. Each block owns its own stamped table. *)
  datatype profile_cache = ProfileCache of
    {epoch:int,symbols:int,template:int,ceiling:int,
     rows:(Term.term * profile) list Array.array}
  type profile_store=profile_cache option ref
  fun empty_profile_store_using (pay:IntInf.int -> unit)=
    (pay 1;ref NONE:profile_store)
  fun clear_profile_store (store:profile_store)=store:=NONE
  fun inspector_with_store (admitted:admission)
      (profiles:profile_store) = inspector_using admitted (fn spend =>
    let
      val _=spend 2
      val template= #template_limit admitted
      val ceiling= #type_work_limit admitted
      fun fresh ()=
        let
          (* Array plus 127 initialized cells, five fields and record,
             two epoch reads, SOME and the block publication. *)
          val _=spend 138
          val saved=ProfileCache
            {epoch=Type.type_epoch (),symbols=Term.term_epoch (),
             template=template,ceiling=ceiling,rows=Array.array(127,[])}
          val _=profiles:=SOME saved
        in saved end
      fun matches (ProfileCache {epoch,symbols,template=cap,
            ceiling=limit,...})=
        (* Two epoch reads and four comparisons; no callback intervenes. *)
        (spend 6;epoch=Type.type_epoch () andalso
         symbols=Term.term_epoch () andalso cap=template andalso
         limit=ceiling)
      val _=spend 2
      val saved=case !profiles of NONE=>fresh ()
        | SOME old=>if matches old then old else fresh ()
      val _=spend 3
      val ProfileCache {rows,...}=saved
      fun find_rows _ []=(spend 1;NONE)
        | find_rows term ((held,value)::rest)=
            (spend 2;if Portable.pointer_eq(term,held) then SOME value
             else find_rows term rest)
      fun find term=
        let val index=SmtReplayImport.pointer_bucket_observed
              (#pay admitted) 2 127 term
            val _=spend 1
        in find_rows term (Array.sub(rows,index)) end
      fun publish term value=
        let val index=SmtReplayImport.pointer_bucket_observed
              (#pay admitted) 2 127 term
            (* Actual bucket read, pair, cons and array write. *)
            val _=spend 4
        in Array.update(rows,index,(term,value)::Array.sub(rows,index)) end
      val _=spend 3
    in {find=find,publish=publish} end)
end
