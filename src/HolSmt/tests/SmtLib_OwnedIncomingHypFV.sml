structure SmtLib_OwnedIncomingHypFV :> SmtLib_OwnedIncomingHypFV =
struct
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure C=SmtLib_OwnedNamedContextSeeds
  structure O=SmtLib_OwnedContextImpCanon
  structure G=SmtReplayGraph
  val _=SmtReplayProof.prepare_source_condition_hyp_fv_origins
  val _=SmtLib_OwnedContextImpCanon.receipt_context_for
  datatype row=Row of
    {evidence:P.source_condition_evidence,
     origins:P.source_hyp_fv_origins,
     variables:Term.term list,unknown:G.node list}
  datatype receipt=Receipt of {incoming:O.receipt,rows:row list}
  fun protect expected operation=operation()handle primary=>
    (W.close expected;raise primary)
  fun entries_for expected(Receipt {incoming,rows})=
    protect expected(fn()=>
      let val d=O.entries_for expected incoming
          fun view(Row {evidence,origins,variables,unknown})=
            let val hd=P.source_condition_hyp_fv_origins_for
                  expected origins
            in {evidence=evidence,frame= #frame hd,
              statement= #statement hd,variables=variables,
              unknown=unknown}end
      in {ordinal= #ordinal d,assumption_slot= #assumption_slot d,
        source_occurrence= #source_occurrence d,
        entries=List.map view rows}end)
  fun prepare expected incoming=
    protect expected(fn()=>
      let val d=O.entries_for expected incoming
          val context=O.receipt_context_for incoming
          fun row evidence=
            let (* Exactly this privately retained incoming evidence. No
                   UND or caller-supplied condition list is introduced. *)
                val origins=P.prepare_source_condition_hyp_fv_origins
                  expected evidence
                val hd=P.source_condition_hyp_fv_origins_for
                  expected origins
                (* Each resolver owns its own Work action. Do not nest
                   C preparation inside the later inventory union action. *)
                val slices=List.map
                  (C.prepare_context_origin_metadata expected context)
                  (#unknown hd)
                val (variables,unknown)=W.with_step expected(fn()=>
                  let fun tick n=W.spend expected n
                      fun insert(value,known)=
                        (tick 1;
                         if List.exists(fn old=>
                             (tick 1;Term.term_eq old value))known
                         then known else value::known)
                      fun resolve(held,(known,unknown))=
                        let val od=C.context_origin_metadata_for
                              expected held
                        in case #variables od of
                          SOME values=>(List.foldl insert known values,
                            unknown)
                        | NONE=>(known,#origin od::unknown)end
                      val (known,unknown)=List.foldl resolve
                        (#variables hd,[])slices
                  in (known,List.rev unknown)end)
            in Row {evidence=evidence,origins=origins,
              variables=variables,unknown=unknown}end
      in Receipt {incoming=incoming,rows=List.map row(#entries d)} end)
end
