(* Copyright (c) 2026 The HOL4 contributors. *)

(* Compact checked word programs share the existing SAT certificate cache.
   Full source admission precedes every lookup. A program's size never
   replaces the source metric or the original producer's resource checks. *)
structure SmtReplayWordProgram :> SmtReplayWordProgram =
struct
open HolKernel;
exception Declined;
val ERR=Feedback.mk_HOL_ERR "SmtReplayWordProgram";
(* Bound cardinalities before numeric-Type decoding can exponentiate a
    small function Type. Saturation selects only this optional cache;
    compound dimensions with cardinality <=32 keep their existing route. *)
fun bounded_width dim =
   let
    fun cap n=Int.min (33,n)
    fun power base exponent =
      if base=1 then 1 else if exponent>5 then 33 else
      let fun loop 0 value=value
            | loop n value=if value=33 then 33
              else loop (n-1) (cap (value*base))
      in loop exponent 1 end
    fun visit ty=if Type.is_vartype ty then raise Declined else
      case Type.dest_type ty of
          ("one",[])=>1
        | ("bit0",[arg])=>cap (2*visit arg)
        | ("bit1",[arg])=>cap (2*visit arg+1)
        | ("sum",[left,right])=>cap (visit left+visit right)
        | ("prod",[left,right])=>cap (visit left*visit right)
        | ("fun",[domain,range])=>power (visit range) (visit domain)
        | ("cart",[element,index])=>power (visit element) (visit index)
        | _=>raise Declined
   in visit dim end

fun prepare_program hole = SmtReplaySchemaBuilder.word_program
  {decline = Declined, word_width = bounded_width,
   worth_sharing = fn _ => true,
   equation = boolSyntax.mk_eq} hole;

fun prepare_source context target =
 let
  val _= #refresh_caches (context:SmtSkeletonProve.sat_context) ()
  val _=Term.type_of target=Type.bool orelse
    raise SmtSkeletonProve.ERR "propositional_prove"
      "target is not Boolean"
  val graph = SmtSkeletonProve.build_cnf_graph_mode true target
  val SmtSkeletonProve.GraphNode {kind,equality,...}= #root graph
  fun native () =
    let val actual=case kind of SmtSkeletonProve.GraphTrue=>boolTheory.TRUTH
          | _ => #theorem (SmtSkeletonProve.checked_graph_sat_prove_in
              context (#entries graph) (#root graph))
        val _=List.null (Thm.hyp actual) orelse
          raise SmtSkeletonProve.ERR "propositional_prove"
            "SAT theorem has hypotheses"
        val result=SmtSkeletonProve.exact_conclusion target
          (Thm.EQ_MP (Thm.SYM equality) actual)
        val _=Library.check_oracle_tags "SmtSkeletonProve"
          "propositional-replay" result
    in result end
 in native end;
fun prove_in (owner:SmtSkeletonProve.sat_context) hole source admit =
let
 val make=admit ()
 val actual=ref NONE
 fun original ()=case !actual of SOME theorem=>theorem
   | NONE=>let val theorem=make ()
           in actual:=SOME theorem;theorem end
 fun work () =
  let
   val _= #refresh_caches owner ()
   val prepared=prepare_program hole source
   val {key,context,aliases,inputs,memo,cost,dag,id}=prepared
   val _=dag>256 orelse raise Declined
   val capture=SmtSkeletonProve.cache_signature ()
   val generic=SmtSkeletonProve.cached_sat_proof owner key cost
     (fn () =>let
       val _=cost<=8192 orelse raise Declined
       val theorem=original ()
       val _=List.null (Thm.hyp theorem) orelse
         raise ERR "prove_in" "original proof has hypotheses"
       val _=Library.check_oracle_tags
         "SmtReplayWordProgram" "original" theorem
       val theorem=SmtSkeletonProve.exact_conclusion source theorem
       val _=SmtSkeletonProve.cache_signature_matches capture
         orelse raise Declined
       val definitions=Vector.fromList
         (Drule.CONJUNCTS (Thm.ASSUME context))
       val alias_map=List.foldl (fn ((i,(_,term)),table)=>
         Redblackmap.insert (table,id term,i))
         (Redblackmap.mkDict Int.compare)
         (ListPair.zip (List.tabulate (length aliases,fn i=>i),aliases))
       val cache=Array.array (257,[]:(term*thm) list)
       val used=ref 0
       fun convert term =
        let val bucket=SmtReplayImport.pointer_bucket 2 257 term
            val previous=Array.sub (cache,bucket)
        in case List.find (fn (old,_)=>Portable.pointer_eq (old,term))
               previous of SOME (_,proof)=>proof
         | NONE=>let
           val _= !used<8192 orelse raise Declined
           val _=used:= !used+1
           val proof=if Term.is_comb term then
               Thm.TRANS (Thm.REFL term)
                 (Thm.MK_COMB (convert (Term.rator term),
                   convert (Term.rand term)))
             else Thm.REFL term
           val proof=case Redblackmap.peek (alias_map,id term) of
               NONE=>proof
             | SOME index=>Thm.TRANS proof
                 (Thm.SYM (Vector.sub (definitions,index)))
           val proof=Thm.TRANS proof
             (Thm.REFL (Redblackmap.find (memo,id term)))
           val _=Array.update
             (cache,bucket,(term,proof)::Array.sub (cache,bucket))
         in proof end
        end
       val conversion=convert source
       val compact=Thm.DISCH context (Thm.EQ_MP conversion theorem)
       val compact=SmtSkeletonProve.exact_conclusion key
         (Thm.INST inputs compact)
       val _=List.null (Thm.hyp compact) orelse
         raise ERR "prove_in" "compact proof has hypotheses"
       val _=Library.check_oracle_tags "SmtReplayWordProgram" "compact" compact
       val _=SmtSkeletonProve.cache_signature_matches capture
         orelse raise Declined
      in compact end)
  in case !actual of SOME theorem=>theorem
    | NONE=>let
        val substitution=List.map (fn {redex,residue}=>residue |-> redex)
          inputs @ List.map (fn (variable,term)=>variable |-> term) aliases
        val instantiated=Thm.INST substitution generic
        val definitions=SmtCircuitSat.balanced_conjunction
          (List.map (Thm.REFL o #2) aliases)
        val result=Thm.MP instantiated definitions
      in SmtSkeletonProve.exact_conclusion source result end
  end
in work () handle Declined=>original () end;
end;
