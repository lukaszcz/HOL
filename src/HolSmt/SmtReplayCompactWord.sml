(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked finite-word programs. Actual source admission stays with the
   replay owner. Programs and Boolean shapes use its existing bounded proof
   caches; operands enter only after the generic theorem has been checked. *)
structure SmtReplayCompactWord :> SmtReplayCompactWord =
struct
open HolKernel;
exception Declined;
fun bounded_type ty =
 let val left=ref 64
     fun visit ty=if !left=0 then false else
       (left:= !left-1;
        if Type.is_vartype ty then String.size (Type.dest_vartype ty)<=64
        else let val {Tyop,Args,...}=Type.dest_thy_typeid ty
          in String.size (KernelSig.name_of Tyop)<=64 andalso
             String.size (KernelSig.seg_of Tyop)<=64 andalso
             List.all visit Args end)
 in visit ty end;
(* Completed syntax checks only; admission still belongs to the owner. *)
fun new_type_guard () =
 let val types=Array.array (16,NONE:Type.hol_type option)
     val next=ref 0
     fun check ty=if Array.exists (fn SOME old=>
           Portable.pointer_eq (old,ty) | NONE=>false) types then true
       else if bounded_type ty then
         (Array.update (types,!next,SOME ty);
          next:=(!next+1) mod Array.length types;true)
       else false
 in check end;
fun bounded_name term =
 if Term.is_var term then String.size (#1 (Term.dest_var term))<=64
 else if Term.is_const term then
   let val {Name,Thy,...}=Term.dest_thy_const term
   in String.size Name<=64 andalso String.size Thy<=64 end
 else true;
fun bounded_source source =
 let val small_type=new_type_guard ()
  fun inspect term=not (Term.is_abs term) andalso bounded_name term andalso
    small_type (Term.type_of term) andalso
    List.all inspect (SmtResource.term_children term)
 in Option.isSome (SmtReplayImport.bounded_raw_size 8192 source) andalso
   inspect source end;

 exception DomainDecline;
 fun numeric_id n = #Tyop (Type.dest_thy_typeid
   (fcpSyntax.mk_int_numeric_type n))
 val one_id=numeric_id 1
 val even_id=numeric_id 2
 val odd_id=numeric_id 3
 fun bounded_width ty =
  if Type.is_vartype ty then raise DomainDecline else
  let val {Tyop,Args,...}=Type.dest_thy_typeid ty
      fun same old=KernelSig.id_compare (Tyop,old)=EQUAL
      fun child ()=case Args of [arg]=>bounded_width arg
        | _=>raise DomainDecline
  in if same one_id andalso null Args then 1
     else if same even_id then
       let val n=child () in if n<=16 then 2*n else raise DomainDecline end
     else if same odd_id then
       let val n=child () in if n<16 then 2*n+1 else raise DomainDecline end
     else raise DomainDecline
  end

 fun finite_domain source =
  let
   val word_names=["n2w","word_add","word_sub","word_mul","word_div",
     "word_mod","word_quot","word_rem","word_1comp","word_2comp",
     "word_and","word_or","word_xor","word_nand","word_nor","word_xnor",
     "word_lsl_bv","word_lsr_bv","word_asr_bv","word_ror_bv","word_rol_bv",
     "word_lsl","word_lsr","word_asr","word_ror","word_rol",
     "word_extract","word_bits","word_signed_bits","word_slice",
     "word_join","word_concat","w2w","sw2sw","word_lsb","word_msb",
     "word_bit","word_lt","word_le","word_gt","word_ge","word_lo",
     "word_ls","word_hi","word_hs","word_L","word_H","word_T"]
   val boolean=[boolSyntax.T,boolSyntax.F,boolSyntax.negation,
     boolSyntax.conjunction,boolSyntax.disjunction,boolSyntax.implication,
     boolSyntax.equality,boolSyntax.conditional]
   fun literal bound term=case Lib.total numLib.dest_numeral term of
       SOME n=>if Arbnum.compare (n,bound)<>GREATER then ()
         else raise DomainDecline
     | NONE=>raise DomainDecline
   fun allowed term=List.exists (Term.same_const term) boolean orelse
     let val {Thy,Name,...}=Term.dest_thy_const term
     in (Thy="words" andalso List.exists (fn n=>n=Name) word_names) orelse
        (Thy="fcp" andalso Name="'") end
   fun walk term =
    if Term.type_of term=numSyntax.num then literal (Arbnum.fromInt 32) term
    else
      let
       val ty=Term.type_of term
       val _=if wordsSyntax.is_word_type ty then
         if bounded_width (wordsSyntax.dest_word_type ty)<=32 then ()
         else raise DomainDecline
        else ()
       val _=case Lib.total wordsSyntax.dest_word_mul term of
           SOME (a,b)=>if wordsSyntax.is_word_literal a orelse
             wordsSyntax.is_word_literal b then () else raise DomainDecline
         | NONE=>()
      in case Lib.total wordsSyntax.dest_n2w term of
           SOME (number,_)=>literal
             (Arbnum.pow (Arbnum.two,Arbnum.fromInt 32)) number
         | NONE=>if Term.is_const term then
             if allowed term then () else raise DomainDecline
           else if Term.is_comb term then
             (walk (Term.rator term);walk (Term.rand term))
           else if Term.is_var term andalso
             (ty=Type.bool orelse wordsSyntax.is_word_type ty) then ()
           else raise DomainDecline
      end
  in walk source;true end handle DomainDecline=>false;

fun eligible source=bounded_source source andalso finite_domain source;

fun prepare_program hole =
  let
    fun width ty = bounded_width ty handle DomainDecline => raise Declined
    fun worth_sharing (uses,term,body) =
      let
        val profitable = case SmtReplayImport.bounded_raw_size 8192 body of
            NONE => true
          | SOME size => (uses - 1) * (size - 1) > 8
      in profitable andalso not (wordsSyntax.is_word_literal term) end
  in
    SmtReplaySchemaBuilder.word_program
      {decline = Declined, word_width = width, worth_sharing = worth_sharing,
       equation = fn (variable,body) => boolSyntax.mk_eq (body,variable)} hole
  end;

exception GeneralMeasure
fun measure_normalized input =
 let
  (* Fall back to the original measurement for large abstractions and
     annotations. Both paths count the interiors of actual atoms. *)
  fun legacy root =
   let val small_type=new_type_guard ()
       fun inspect term=if Term.is_var term orelse Term.is_const term orelse
           Term.is_abs term then
         if small_type (Term.type_of term) andalso bounded_name term then ()
         else raise GeneralMeasure
        else ()
       val {complete,...}=SmtResource.bounded_structure_with_children
         SmtSkeletonProve.term_children inspect
         SmtResource.max_bv_replay_term_nodes root
   in if complete then SmtResource.dag_nodes root
      else #dag_nodes (SmtSkeletonProve.term_measure root) end
   handle GeneralMeasure => #dag_nodes (SmtSkeletonProve.term_measure root)
  fun fast () =
   let
    (* Intern semantic child IDs before comparing applications. Physical
       hints have fixed capacity: repeated fresh closure wrappers must not
       turn an optional memo bucket into a growing linear search. *)
    val leaves = ref (Redblackmap.mkDict Term.compare)
    val applications = SmtResource.new_key_map
      (Lib.pair_compare (Int.compare,Int.compare))
      SmtResource.integer_pair_hash
    val physical = Array.array (4093,[] : (term * int) list)
    val small_type=new_type_guard ()
    (* Admission only needs the DAG cardinality. Number both tables in
       one space without computing the size of the unfolded tree. *)
    val next = ref 0
    fun fresh () = let val id = !next in next := id + 1; id end
    fun application key =
      case #peek applications key of
        SOME id => id
      | NONE => let val id = fresh ()
                in #insert applications (key,id); id end
    (* Use kernel alpha-equivalence only for small, admitted abstractions.
       Check all annotations before comparing, then count the body once
       per alpha class, in the same index as the surrounding applications. *)
    fun admit_binder term =
      let
        fun check ty = if small_type ty then () else raise GeneralMeasure
        fun inspect t =
          let
            val _ = if Term.is_comb t then ()
                    else if bounded_name t then check (Term.type_of t)
                    else raise GeneralMeasure
          in List.app inspect (SmtSkeletonProve.term_children t) end
      in
        case SmtReplayImport.bounded_raw_size_with_type_check
            check 8192 term of
          SOME _ => inspect term
        | NONE => raise GeneralMeasure
      end
    fun visit term =
     let val bucket=SmtReplayImport.pointer_bucket 4 4093 term
     in case List.find (fn (old,_)=>Portable.pointer_eq (old,term))
          (Array.sub (physical,bucket)) of
         SOME (_,value)=>value
       | NONE=>let
           val value = if Term.is_comb term then
               let val (left,right) = Term.dest_comb term
               in application (visit left,visit right) end
             else
               let
                 val binder = Term.is_abs term
                 val _ = if binder then admit_binder term
                         else if small_type (Term.type_of term) andalso
                                 bounded_name term then ()
                         else raise GeneralMeasure
               in case Redblackmap.peek (!leaves,term) of
                    SOME id => id
                  | NONE =>
                      let
                        val _ = if binder then List.app (ignore o visit)
                          (SmtSkeletonProve.term_children term) else ()
                        val id = fresh ()
                      in leaves := Redblackmap.insert (!leaves,term,id);
                         id end
               end
           val previous=Array.sub (physical,bucket)
           val _=Array.update (physical,bucket,(term,value)::
             (case previous of []=>[] | first::_=>[first]))
         in value end
     end
    val _ = visit input
   in (!next,SOME visit) end

 in Profile.profile_with_exn_name "program/measure-structural" fast ()
    handle GeneralMeasure=>(Profile.profile_with_exn_name
      "program/measure-legacy" legacy input,NONE) end

fun prove_schema bit field_law word_law source =
 let
  val resolve=SmtSkeletonProve.new_cache_index
    SmtResource.max_bv_replay_term_nodes
  val id=SmtReplaySchemaBuilder.node_ids_for_call
    (fn t=>case resolve t of SOME key=>key | NONE=>raise Declined)
  val memo=ref (Redblackmap.mkDict Int.compare)
  fun atomic input =
   let
    val variables=Term.free_vars input
    val sigma=ListPair.map (fn (variable,i)=>variable |->
       Term.mk_var ("smt_compact_operand_" ^ Int.toString i,
         Term.type_of variable))
       (variables,List.tabulate (length variables,fn i=>i))
    val key=Term.subst sigma input
    val actual=ref NONE
    fun make ()=case !actual of SOME theorem=>theorem
      | NONE=>let
        val normalized=Library.replay_word_normalize_conv key
        val converted=Conv.QCONV (SmtBitBlastProve.convert_atomic bit)
          (boolSyntax.rhs (Thm.concl normalized))
        val theorem=Thm.TRANS normalized converted
        val _=actual:=SOME theorem
       in theorem end
    val generic=Profile.profile_with_exn_name "program/atomic-conversion"
      (fn ()=>SmtResource.or_else (fn ()=>field_law key make) make) ()
    val reverse=List.map (fn {redex,residue}=>residue |-> redex) sigma
   in SmtSkeletonProve.nodewise_exact_left input (Thm.INST reverse generic) end
  fun convert input=case Redblackmap.peek (!memo,id input) of
      SOME theorem=>theorem
    | NONE=>let
       val theorem=if Term.type_of input=Type.bool andalso
           not (Term.is_var input) andalso
           not (Option.isSome (SmtSkeletonProve.skeleton_children input))
         then atomic input
         else if Term.is_comb input then
           Thm.MK_COMB (convert (Term.rator input),convert (Term.rand input))
         else Thm.REFL input
       val _=memo:=Redblackmap.insert (!memo,id input,theorem)
      in theorem end
  val converted=Profile.profile_with_exn_name "program/boolean-lowering"
    convert source
  val residue=boolSyntax.rhs (Thm.concl converted)
  val (dag_nodes,semantic_index)=
    Profile.profile_with_exn_name "program/sat-measure"
      measure_normalized residue
  val _= dag_nodes<=SmtResource.max_bv_replay_term_nodes
    orelse raise Declined
  val reverse=ref ([]:{redex:term,residue:term} list)
  (* Reuse the complete structural classes computed on the actual
     normalized source. This avoids repeatedly comparing large, equal atom
     interiors; every constructor, annotation and atom was already visited. *)
  val next=ref 0
  fun fresh ()=let val key= !next in next:=key+1;key end
  (* Compute the structural key once per atom, outside map comparisons. *)
  fun atom_table order key =
    let
      val atoms = ref (Redblackmap.mkDict order)
      fun name input =
        let val k = key input in
          case Redblackmap.peek (!atoms,k) of
            SOME value => value
          | NONE =>
              let
                val variable = Term.mk_var ("smt_compact_atom_" ^
                  Int.toString (Redblackmap.numItems (!atoms)),Type.bool)
                val value = (variable,fresh ())
                val _ = reverse := (variable |-> input) :: !reverse
                val _ = atoms := Redblackmap.insert (!atoms,k,value)
              in value end
        end
    in name end
  val atom = case semantic_index of
      SOME index => atom_table Int.compare index
    | NONE => atom_table (SmtSkeletonProve.new_semantic_order ()) Lib.I
  val constructors=ref (Redblackmap.mkDict
    (Lib.pair_compare (KernelSig.id_compare,Lib.list_compare Int.compare)))
  val physical=Array.array (4093,[]:(term*(term*int)) list)
  val physical_nodes=ref 0
  fun boolean input =
   let val bucket=SmtReplayImport.pointer_bucket 4 4093 input
   in case List.find (fn (old,_)=>Portable.pointer_eq (old,input))
       (Array.sub (physical,bucket)) of SOME (_,value)=>value
    | NONE=>let
       val value=case SmtSkeletonProve.skeleton_children input of
           NONE=>atom input
         | SOME children=>let
             val values=List.map boolean children
             val (head,_)=boolSyntax.strip_comb input
             val {Name,...}=Term.dest_thy_constid head
             val key=(Name,List.map #2 values)
            in case Redblackmap.peek (!constructors,key) of
                SOME value=>value
              | NONE=>let
                  val term=List.foldl (fn ((child,_),operator)=>
                    Term.mk_comb (operator,child)) head values
                  val value=(term,fresh ())
                  val _=constructors:=Redblackmap.insert
                    (!constructors,key,value)
                 in value end
            end
       val _=physical_nodes:= !physical_nodes+1
       val _= !physical_nodes<=SmtResource.max_bv_replay_term_nodes
         orelse raise Declined
       val previous=Array.sub (physical,bucket)
       val _=Array.update (physical,bucket,(input,value)::
         (case previous of []=>[] | first::_=>[first]))
      in value end
   end
  val target=Profile.profile_with_exn_name "program/sat-naming"
    (fn term=> #1 (boolean term)) residue
  fun native ()=SmtBitBlastProve.prove_boolean bit target
  fun reusable ()=if Option.isSome
      (SmtReplayImport.bounded_raw_size 8192 target) then
    word_law target native else native ()
  val generic=Profile.profile_with_exn_name "program/boolean-sat" reusable ()
  val theorem=Profile.profile_with_exn_name "program/sat-instantiation"
    (Thm.INST (!reverse)) generic

 in Thm.EQ_MP (Thm.SYM converted) theorem end;

fun prove_in owner prover hole actual
 (substitutions:{redex:term,residue:term} list) schema =
 let val prepared=Profile.profile_with_exn_name "program/prepare"
       (prepare_program hole) schema
     val {key,inputs,aliases,id,...}=prepared
     val _=bounded_source key andalso
       finite_domain key orelse raise Declined
     val realization=ref (Redblackmap.mkDict Int.compare)
     fun lookup t=List.find (fn {redex,...}=>Term.term_eq redex t)
       substitutions
     fun realize t=case Redblackmap.peek (!realization,id t) of
       SOME value=>value
     | NONE=>let val value=case lookup t of
           SOME {residue,...}=>residue
         | NONE=>if Term.is_comb t then
            let val f=Term.rator t val x=Term.rand t
                val g=realize f val y=realize x
            in if Portable.pointer_eq (f,g) andalso Portable.pointer_eq (x,y)
               then t else Term.mk_comb (g,y) end else t
       in realization:=Redblackmap.insert (!realization,id t,value);value end
     val generic=SmtSkeletonProve.cached_sat_proof owner key (#cost prepared)
       (fn () =>(Profile.profile_with_exn_name "program/prove" prover key))
     val generic=SmtSkeletonProve.exact_conclusion key generic
     val _=assert null (Thm.hyp generic)
     val _=Library.check_oracle_tags "SmtReplayCompactWord" "program" generic
     val aliases=List.map (fn (v,t)=>(v,realize t)) aliases
     val sigma=List.map (fn {redex,residue}=>residue |-> realize redex) inputs @
       List.map (fn (v,t)=>v |-> t) aliases
     val law=Profile.profile_with_exn_name "program/instantiate"
       (Thm.INST sigma) generic
     val definitions=SmtCircuitSat.balanced_conjunction
       (List.map (Thm.REFL o #2) aliases)
     val theorem=Profile.profile_with_exn_name "program/finish"
       (SmtSkeletonProve.exact_conclusion actual o
        (fn theorem=>Thm.MP theorem definitions)) law
 in theorem end;

end;
