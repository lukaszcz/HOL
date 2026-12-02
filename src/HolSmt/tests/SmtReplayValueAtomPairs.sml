(* Paid typed ordinary-App comparison, never an equality certificate. *)
structure SmtReplayValueAtomPairs :> SmtReplayValueAtomPairs =
struct
  structure W=SmtReplayInvocationWork
  structure VP=SmtLib_GraphValueProof
  structure PV=SmtLib_GraphParserValue
  type key=(int * int) * (int * int)
  datatype state=State of
    {context:PV.context,compared:key Redblackset.set ref,
     weights:(Type.hol_type * IntInf.int) list ref,
     pairs:(PV.proof_term * PV.proof_term) list ref,
     xors:PV.proof_term list ref}
  fun create expected packet=
    let
      val contents=VP.contents packet
      (* Six stored fields/record/constructor, four refs, empty set,
         comparator/pay/tick closures, and actual context projection. *)
      val _=W.spend_policy expected 17
      val context= #context contents
      fun spend amount=W.spend_policy expected amount
      fun tick()=spend 1
      fun compare((a,b),(c,d))=
        let val _=spend 1
            fun pair((x,y),(z,w))=
              (tick();case Int.compare(x,z)of EQUAL=>
                 (tick();Int.compare(y,w))|answer=>answer)
        in case pair(a,c)of EQUAL=>pair(b,d)|answer=>answer end
    in State{context=context,compared=ref(Redblackset.empty compare),
        weights=ref[],pairs=ref[],xors=ref[]}end
    handle primary=>(W.close expected;raise primary)
  fun type_weight expected(saved as State{weights,...})ty=
    let
      (* Success-only physical Type memo; incidences are summed exactly
         even when two child edges point at the same cached Type. *)
      val _=W.spend_policy expected 2
      fun find []=(W.spend_policy expected 1;NONE)
        | find((held,weight)::rest)=
            (W.spend_policy expected 2;
             if Portable.pointer_eq(ty,held)then
               (W.spend_policy expected 1;SOME weight)else find rest)
      fun sum [] total=(W.spend_policy expected 1;total)
        | sum(child::rest)total=
            (W.spend_policy expected 2;
             sum rest(total+type_weight expected saved child))
    in case find(!weights)of SOME value=>value | NONE=>
      let
        val _=W.spend_policy expected 1
        val value=if Type.is_vartype ty then
            let val _=W.spend_policy expected 2
                val text=Type.dest_vartype ty
                val amount=IntInf.fromInt(String.size text)
                val _=W.spend_policy expected(1+amount)
            in 1+amount end
          else
            let val _=W.spend_policy expected 3
                val(name,children)=Type.dest_type ty
                val _=W.spend_policy expected
                  (1+IntInf.fromInt(String.size name))
            in sum children 1 end
        val _=W.spend_policy expected 4
        val _=weights:=(ty,value):: !weights
      in value end
    end
  fun constant_weight expected saved atom=
    let val _=W.spend_policy expected 4
        val {Thy,Name,Ty}=Term.dest_thy_const atom
        val amount=1+IntInf.fromInt(String.size Thy)+
          IntInf.fromInt(String.size Name)+type_weight expected saved Ty
        val _=W.spend_policy expected amount
    in amount end
  fun same_key expected((a,b),(c,d))=
    (W.spend_policy expected 1;
     a=c andalso(W.spend_policy expected 1;b=d))
  fun demand expected(saved as State{context,compared,pairs,...})
      (left,right)=
    let
      (* One recursive walk closure; no new state on the caller's NONE
         identity route, which never invokes this module. *)
      val _=W.spend_policy expected 1
      fun visit(a,b)=
        let
          val _=W.spend_policy expected 3
          val key_a=PV.proof_key context a
          val key_b=PV.proof_key context b
          val key=(key_a,key_b)
          val _=W.spend_policy expected 1
        in if Redblackset.member(!compared,key)then true else
          let
            val _=W.spend_policy expected 2
            val answer=if same_key expected key then true else
              let
                val _=W.spend_policy expected 2
                val ty_a=PV.proof_type_of context a
                val ty_b=PV.proof_type_of context b
                val x=type_weight expected saved ty_a
                val y=type_weight expected saved ty_b
                val _=W.spend_policy expected(1+x+y)
              in Type.compare(ty_a,ty_b)=EQUAL andalso
                (W.spend_policy expected 3;
                 case(PV.proof_view context a,PV.proof_view context b)of
                   (PV.ProofApplication(f,x),PV.ProofApplication(g,y))=>
                     visit(f,g)andalso visit(x,y)
                 | (PV.ProofConstant x,PV.ProofConstant y)=>
                     let val a=constant_weight expected saved x
                         val b=constant_weight expected saved y
                         val _=W.spend_policy expected(1+a+b)
                     in Term.compare(x,y)=EQUAL end
                 (* A variable/binder/opaque leaf keeps its genuine key.
                    Same printed names or Types grant no correspondence. *)
                 | _=>false)
              end
            val _=if answer then
                (W.spend_policy expected 2;
                 compared:=Redblackset.add(!compared,key))else()
          in answer end
        end
      val answer=visit(left,right)
      val _=if answer then
          (W.spend_policy expected 4;pairs:=(left,right):: !pairs)else()
    in answer end
    handle primary=>(W.close expected;raise primary)
  fun pairs_for expected(State{pairs,...})=
    let val _=W.spend_policy expected 1
        fun reverse [] result=result
          | reverse(pair::rest)result=
              (W.spend_policy expected 2;reverse rest(pair::result))
    in reverse(!pairs)[]end
    handle primary=>(W.close expected;raise primary)
  (* A fixed-law demand is DATA only. Its actual constructor and
     native definition are authenticated later by the genuine N block. *)
  fun demand_xor expected(State{xors,...})node=
    (W.spend_policy expected 5;xors:=node:: !xors)
    handle primary=>(W.close expected;raise primary)
  fun xors_for expected(State{xors,...})=
    let val _=W.spend_policy expected 1
        fun reverse [] result=result
          | reverse(node::rest)result=
              (W.spend_policy expected 2;reverse rest(node::result))
    in reverse(!xors)[]end
    handle primary=>(W.close expected;raise primary)

end
