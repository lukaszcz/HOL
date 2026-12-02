structure SmtReplayInstanceObservation :> SmtReplayInstanceObservation =
struct
  type statistics =
    {inst_calls:IntInf.int,inst_type_calls:IntInf.int,
     schema_raw_nodes:IntInf.int,schema_inc_nodes:IntInf.int,
     schema_annotation_nodes:IntInf.int}
  type meter =
    {inst_calls:IntInf.int ref,inst_type_calls:IntInf.int ref,
     schema_raw_nodes:IntInf.int ref,schema_inc_nodes:IntInf.int ref,
     schema_annotation_nodes:IntInf.int ref}
  val meter : unit -> meter option ref = ThreadCell.new (fn () => NONE)
  fun with_statistics action =
    let val _ = case !(meter ()) of NONE => () | SOME _ =>
          raise Feedback.mk_HOL_ERR "SmtReplayInstanceObservation"
            "with_statistics" "observation reentry"
        val fields : meter =
          {inst_calls=ref 0,inst_type_calls=ref 0,schema_raw_nodes=ref 0,
           schema_inc_nodes=ref 0,schema_annotation_nodes=ref 0}
        val _ = meter () := SOME fields
        val outcome = Exn.capture action ()
        val _ = meter () := NONE
        val counts : statistics =
          {inst_calls= !(#inst_calls fields),
           inst_type_calls= !(#inst_type_calls fields),
           schema_raw_nodes= !(#schema_raw_nodes fields),
           schema_inc_nodes= !(#schema_inc_nodes fields),
           schema_annotation_nodes= !(#schema_annotation_nodes fields)}
    in (Exn.release outcome,counts) end
  (* Repeated public syntax and annotation incidences, including every Hyp.
     No unfolded output residue, scalar estimate or topology coefficient. *)
  fun input (fields:meter) theorem =
    let val buckets = 4093
        val hint = SmtReplayImport.pointer_bucket 2 buckets
        val memo = Array.array (buckets,
          [] : (Term.term * (IntInf.int * IntInf.int * IntInf.int)) list)
        val types = ref ([] : (Type.hol_type * IntInf.int) list)
        fun type_nodes ty =
          case List.find (fn (saved,_) => Portable.pointer_eq (saved,ty))
              (!types) of SOME (_,nodes) => nodes
            | NONE =>
              let val nodes = if Type.is_vartype ty then 1 else
                    List.foldl (fn (arg,total) => type_nodes arg+total) 1
                      (#2 (Type.dest_type ty))
              in types := (ty,nodes):: !types;nodes end
        fun syntax term =
          let val key = hint term
          in case List.find (fn (saved,_) => Portable.pointer_eq (saved,term))
              (Array.sub (memo,key)) of SOME (_,profile) => profile
            | NONE =>
              let val own = type_nodes (Term.type_of term)
                  val value = if Term.is_comb term then
                    let val (a,b) = Term.dest_comb term
                        val (ar,ai,aa) = syntax a val (br,bi,ba) = syntax b
                    in (1+ar+br,1+ai+bi,own+aa+ba) end
                   else if Term.is_abs term then
                    let val (binder,body) = Term.dest_abs term
                        val (r,i,a) = syntax body
                    in (1+r,2+i,own+type_nodes (Term.type_of binder)+a) end
                   else (1,1,own)
                  val _ = Array.update (memo,key,
                    (term,value)::Array.sub (memo,key))
              in value end
          end
        fun add term =
          let val (raw,inc,annotations) = syntax term
          in #schema_raw_nodes fields := !(#schema_raw_nodes fields)+raw;
             #schema_inc_nodes fields := !(#schema_inc_nodes fields)+inc;
             #schema_annotation_nodes fields :=
               !(#schema_annotation_nodes fields)+annotations end
    in add (Thm.concl theorem);List.app add (Thm.hyp theorem) end
  fun input_profile theorem =
    let val fields : meter =
          {inst_calls=ref 0,inst_type_calls=ref 0,schema_raw_nodes=ref 0,
           schema_inc_nodes=ref 0,schema_annotation_nodes=ref 0}
        val _ = input fields theorem
    in {raw= !(#schema_raw_nodes fields),
        inc= !(#schema_inc_nodes fields),
        annotations= !(#schema_annotation_nodes fields)} end
  fun inst substitutions theorem = case !(meter ()) of
      NONE => Thm.INST substitutions theorem
    | SOME fields =>
        (#inst_calls fields := !(#inst_calls fields)+1;
         input fields theorem;Thm.INST substitutions theorem)
  fun inst_type substitutions theorem = case !(meter ()) of
      NONE => Thm.INST_TYPE substitutions theorem
    | SOME fields =>
        (#inst_type_calls fields := !(#inst_type_calls fields)+1;
         input fields theorem;Thm.INST_TYPE substitutions theorem)
  fun inst_ty_term (terms,types) theorem = inst terms (inst_type types theorem)
end
