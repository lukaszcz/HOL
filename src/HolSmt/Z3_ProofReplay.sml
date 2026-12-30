(* Copyright (c) 2009-2011 Tjark Weber. All rights reserved. *)

(* Proof reconstruction for Z3: replaying Z3's proofs in HOL *)

structure Z3_ProofReplay =
struct

local

  open boolLib
  fun profile name f x =
    Profile.profile_with_exn_name name f x

  (* For short rules, reading two timers for the rule and again for its
     endpoint can cost more than the kernel inferences themselves. *)
  val {get = profile_steps, ...} = HOLFlags.create_btrace
    ({group = "HolSmtLib", name = "z3_profile_steps"}, false)

  fun profile_step name f x =
    if profile_steps () then profile name f x else f x

  fun replay_rule name f =
    SmtReplayArithmetic.replay_step name (profile_step name f)

  open Z3_Proof

  val op ++ = bossLib.++
  val op >> = Tactical.>>
  val op |-> = Lib.|->

  val ERR = Feedback.mk_HOL_ERR "Z3_ProofReplay"

  val replay_free_variables = SmtReplayImport.free_variables_dag

  val replay_has_free_variables = SmtReplayImport.has_free_variables_dag

  val asserted_membership_diagnostic =
    "HOLSMT_TRANSLATION_ASSERTED_MEMBERSHIP"
  val unsupported_rewrite_diagnostic =
    "HOLSMT_Z3_REWRITE_UNSUPPORTED"
  val unsupported_hyp_removal_diagnostic =
    "HOLSMT_Z3_HYP_REMOVAL_UNSUPPORTED"

  exception ORDINARY_DEFINITION_UNIFICATION_DECLINE

  val ALL_DISTINCT_NIL = HolSmtTheory.ALL_DISTINCT_NIL
  val ALL_DISTINCT_CONS = HolSmtTheory.ALL_DISTINCT_CONS
  val NOT_MEM_NIL = HolSmtTheory.NOT_MEM_NIL
  val NOT_MEM_CONS = HolSmtTheory.NOT_MEM_CONS
  val AND_T = HolSmtTheory.AND_T
  val T_AND = HolSmtTheory.T_AND
  val F_OR = HolSmtTheory.F_OR
  val CONJ_CONG = HolSmtTheory.CONJ_CONG
  val NOT_NOT_ELIM = HolSmtTheory.NOT_NOT_ELIM
  val imp_antisym_law = Library.specialised_law boolTheory.IMP_ANTISYM_AX
  val NOT_NOT_INTRO = HolSmtTheory.NOT_NOT_INTRO
  val NOT_REVERSE = HolSmtTheory.NOT_REVERSE
  val NEG_IFF_1_1 = HolSmtTheory.NEG_IFF_1_1
  val NEG_IFF_1_2 = HolSmtTheory.NEG_IFF_1_2
  val NEG_IFF_2_1 = HolSmtTheory.NEG_IFF_2_1
  val NEG_IFF_2_2 = HolSmtTheory.NEG_IFF_2_2
  val IMP_DISJ_1 = HolSmtTheory.IMP_DISJ_1
  val IMP_DISJ_2 = HolSmtTheory.IMP_DISJ_2
  val IMP_FALSE = HolSmtTheory.IMP_FALSE
  val AND_IMP_INTRO_SYM = HolSmtTheory.AND_IMP_INTRO_SYM
  val VALID_IFF_TRUE = HolSmtTheory.VALID_IFF_TRUE

  (* [Library.gen_instantiation] has one documented ordinary-decline shape.
     Catch only that shape; kernel failures must not become invitations to
     try a more expensive definition procedure. *)
  fun with_expected_instantiation_fallback instantiate fallback input =
    instantiate input
    handle Feedback.HOL_ERR holerr =>
      if Feedback.top_structure_of holerr = "Library" andalso
         Feedback.top_function_of holerr = "gen_instantiation" then
        fallback input
      else
        raise Feedback.HOL_ERR holerr

  fun gen_instantiation_with_expected_fallback fallback input =
    with_expected_instantiation_fallback Library.gen_instantiation
      fallback input

  (***************************************************************************)
  (* functions that manipulate/access "global" state                         *)
  (***************************************************************************)

  type fp_context = {
    normalizer : (Conv.conv -> Conv.conv) option ref,
    sat : SmtSkeletonProve.sat_context,
    projections :
      (Term.term * Term.term * Term.term list * Thm.thm) list ref,
    atoms : (Term.term * Term.term list * Thm.thm) list ref,
    booleans : (Term.term * int list * Term.term list * Thm.thm) list ref,
    hole : int -> Type.hol_type -> Term.term,
    bitblast : SmtBitBlastProve.context,
    schema_builder : SmtReplaySchemaBuilder.context,
    fits_word_dag : Term.term -> bool,
    word_law : Term.term -> (unit -> Thm.thm) -> Thm.thm,
    field_law : Term.term -> (unit -> Thm.thm) -> Thm.thm,
    atomic_law : Term.term -> (unit -> Thm.thm) -> Thm.thm,
    bit_law : Term.term -> (unit -> Thm.thm) -> Thm.thm,
    node_id : Term.term -> int option,
    representation : Term.term -> Thm.thm option,
    known_generation : Term.term -> int,
    remember : Thm.thm -> unit,
    generation : int ref,
    refresh : unit -> unit
  }

  fun new_fp_context () : fp_context =
    let
      val schema_builder=SmtReplaySchemaBuilder.new_recent_context ()
      val normalizer=ref NONE
      val sat=SmtSkeletonProve.new_sat_context ()
      val projections=ref []
      val atoms=ref []
      val booleans=ref []
      fun new_word_index () = SmtReplaySchemaBuilder.node_ids_for_recent_replay
        (SmtSkeletonProve.new_cache_index
          SmtResource.max_bv_replay_term_nodes)
      val word_index=ref (new_word_index ())
      datatype law_key = SmallLaw of term | IndexedLaw of int
      fun law_compare (SmallLaw left,SmallLaw right)=Term.compare (left,right)
        | law_compare (SmallLaw _,IndexedLaw _)=LESS
        | law_compare (IndexedLaw _,SmallLaw _)=GREATER
        | law_compare (IndexedLaw left,IndexedLaw right)=Int.compare (left,right)
      fun law_key source =
        let
          exception Unavailable
          fun admit term=if Term.is_var term orelse Term.is_const term then
              (case (!word_index) term of SOME _=>() | NONE=>raise Unavailable)
            else if Term.is_comb term then
              (admit (Term.rator term);admit (Term.rand term))
            else raise Unavailable
        in if SmtReplayCompactWord.bounded_source source then
            ((admit source;SOME (SmallLaw source))
             handle Unavailable=>Option.map IndexedLaw ((!word_index) source))
           else Option.map IndexedLaw ((!word_index) source)
        end
      val word_laws=ref (Redblackmap.mkDict law_compare)
      val field_laws=ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare,law_compare)))
      val representations=ref (Redblackmap.mkDict Int.compare)
      val generation=ref 0
      val witness=ref (SmtSkeletonProve.cache_signature ())
      val admission=SmtSkeletonProve.new_type_admission_context ()
      val holes=ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare,Int.compare)))
      fun refresh () =
        if SmtSkeletonProve.cache_signature_matches (!witness) then ()
        else (normalizer:=NONE;
          projections:=[]; atoms:=[]; booleans:=[];
          word_index:=new_word_index ();
          word_laws:=Redblackmap.mkDict law_compare;
          field_laws:=Redblackmap.mkDict
            (Lib.pair_compare (Int.compare,law_compare));
          representations:=Redblackmap.mkDict Int.compare;
          generation:=0;
          holes:=Redblackmap.mkDict
            (Lib.pair_compare (Int.compare,Int.compare));
          #refresh_caches sat ();
          witness:=SmtSkeletonProve.cache_signature ())
      fun hole position ty =
        let
          val _ = refresh ()
          val _ = #intern admission ty
          val key=(position,#type_id admission ty)
          fun fresh () =
            let val variable=Term.genvar ty
            in holes:=Redblackmap.insert (!holes,key,variable); variable end
        in case Redblackmap.peek (!holes,key) of NONE => fresh ()
          | SOME variable =>
            if Portable.pointer_eq (Term.type_of variable,ty) then variable
            else case #metadata admission ty of
              NONE => fresh ()
            | SOME (SmtSkeletonProve.AdmissionTypeNode {comparison_nodes,...})
              => if comparison_nodes>SmtReplayLeafProof.native_tree_switch
                 then fresh () else variable
        end
      fun word_law schema make =
        let
          val _=refresh ()
          val witness=SmtSkeletonProve.cache_signature ()
          val key=law_key schema
          val cached=case key of NONE=>NONE
            | SOME id=>Redblackmap.peek (!word_laws,id)
        in case cached of SOME law=>
            SmtSkeletonProve.exact_conclusion schema law
          | NONE=>let
              val law=make ()
              val _=List.null (Thm.hyp law) orelse
                raise ERR "bv_template" "template has hypotheses"
              val _=Library.check_oracle_tags "Z3_ProofReplay"
                "bv-template" law
              val _=refresh ()
              val _=if SmtSkeletonProve.cache_signature_matches witness andalso
                  Redblackmap.numItems (!word_laws)<2048 then
                (case key of NONE=>() | SOME id=>
                  word_laws:=Redblackmap.insert (!word_laws,id,law)) else ()
            in law end
        end
      (* Conversion schemas are distinct from closed Boolean word laws.
         Both endpoints are bounded BEFORE any realized operands are inserted.
         The typed source key retains literals and alias roles. *)
      datatype conversion = Field | Bit | Atom
      fun conversion_law kind source make =
        let
          val _ = refresh ()
          val witness = SmtSkeletonProve.cache_signature ()
          fun bounded term =
            let
              fun binder_free node = not (Term.is_abs node) andalso
                List.all binder_free (SmtResource.term_children node)
            in Option.isSome (SmtReplayImport.bounded_raw_size 8192 term)
              andalso binder_free term end
          val _ = bounded source orelse
            raise ERR "fp_field_law" "unbounded conversion schema"
          val tag = case kind of Field => 0 | Bit => 1 | Atom => 2
          val key = Option.map (fn id=>(tag,id)) (law_key source)
          val cached = case key of NONE => NONE
            | SOME id => Redblackmap.peek (!field_laws,id)
          fun validate law =
            let
              (* Bit blasting can introduce finite Cartesian product
                 abstractions. Require the same tree bound and the typed
                 index's full binder admission before retaining such a law.
                 Field laws still require binder-free instantiation. *)
              val result = Thm.concl law
              val _ = List.null (Thm.hyp law) andalso
                (bounded result orelse
                 (kind <> Field andalso
                  Option.isSome (#raw_size admission 8192 result) andalso
                  Option.isSome ((!word_index) result))) orelse
                raise ERR "fp_field_law" "not a bounded closed conversion"
              val _ = Library.check_oracle_tags "Z3_ProofReplay"
                "fp-field-law" law
            in SmtSkeletonProve.nodewise_exact_left source law end
        in case cached of SOME law =>
            SmtSkeletonProve.nodewise_exact_left source law
          | NONE => let
              val law = validate (make ())
              val _ = refresh ()
              val _ = if SmtSkeletonProve.cache_signature_matches witness
                  andalso Redblackmap.numItems (!field_laws)<2048 then
                (case key of NONE=>() | SOME id=>
                  field_laws:=Redblackmap.insert (!field_laws,id,law)) else ()
            in law end
        end
      val field_law=conversion_law Field
      val bit_law=conversion_law Bit
      val atomic_law=conversion_law Atom
      fun representation value =
        (refresh ();
         case (!word_index) value of NONE=>NONE
         | SOME id => Option.map (fn (_,theorem) =>
             SmtSkeletonProve.exact_conclusion
               (boolSyntax.mk_eq
                 (value,boolSyntax.rhs (Thm.concl theorem))) theorem)
             (Redblackmap.peek (!representations,id)))
      fun known_generation value =
        (refresh (); case (!word_index) value of NONE=>0
         | SOME id=>case Redblackmap.peek (!representations,id) of
             NONE=>0 | SOME (stamp,_)=>stamp)
      fun remember theorem =
        let
          val _ = refresh ()
          fun bits term =
            let val (head,_)=boolSyntax.strip_comb term
                val {Thy,Name,...}=Term.dest_thy_const head
            in Thy="smtfloat" andalso Name="smtfp_bits" end
            handle Feedback.HOL_ERR _ => false
          fun fact theorem =
            let val (left,right)=boolSyntax.dest_eq (Thm.concl theorem)
            in if Term.type_of left=Type.bool then
                if Term.aconv right boolSyntax.T then
                  fact (Drule.EQT_ELIM theorem)
                else if Term.aconv left boolSyntax.T then
                  fact (Drule.EQT_ELIM (Thm.SYM theorem))
                else NONE
              else if bits right then SOME theorem
              else if bits left then SOME (Thm.SYM theorem) else NONE
            end
            handle Feedback.HOL_ERR _ => NONE
        in case fact theorem of NONE=>()
          | SOME theorem => let
              val (left,right)=boolSyntax.dest_eq (Thm.concl theorem)
              fun small_type ty=
                let val remaining=ref 64
                    fun visit ty=if !remaining=0 then false else
                      (remaining:= !remaining-1;
                       Type.is_vartype ty orelse List.all visit
                         (#Args (Type.dest_thy_type ty)))
                in visit ty end
              val (constructor,components)=boolSyntax.strip_comb right
              fun width term=
                let val ty=Term.type_of term
                    fun find n=if n>32 then NONE else
                      if Type.compare (ty,wordsSyntax.mk_int_word_type n)=EQUAL
                      then SOME n else find (n+1)
                in if small_type ty then find 1 else NONE end
              val widths=List.map width components
              val eligible=List.length components=3 andalso
                small_type (Term.type_of constructor) andalso
                small_type (Term.type_of left) andalso
                List.all Option.isSome widths andalso
                List.foldl (fn (w,n)=>valOf w+n) 0 widths<=32
              val key=if eligible then (!word_index) left else NONE
              val fresh=Redblackmap.numItems (!representations)<2048 andalso
                (case key of NONE=>false | SOME id=>
                  not (Option.isSome (Redblackmap.peek (!representations,id))))
              val safe=ref (fresh andalso not (Term.is_var left) andalso
                not (bits left) andalso List.null (Thm.hyp theorem))
              val order=SmtSkeletonProve.new_semantic_order ()
              fun inspect term = if Term.is_abs term orelse
                  (Term.type_of term=Term.type_of left andalso
                   order (term,left)=EQUAL) then safe:=false else ()
              val {complete,...} = if !safe then
                SmtResource.bounded_structure_with_children
                  (fn term => if Term.is_comb term then
                    [Term.rator term,Term.rand term] else []) inspect
                  SmtResource.max_bv_replay_term_nodes right
                else {dag_nodes=0,edges=0,max_binder_depth=0,
                  max_identifier_bytes=0,complete=false}
              val _ = if complete andalso !safe then
                (Library.check_oracle_tags "Z3_ProofReplay"
                   "fp-representation" theorem;
                 generation:= !generation+1;
                 representations:=Redblackmap.insert
                   (!representations,valOf key,(!generation,theorem))) else ()
            in () end
        end
      fun cached_bit worker source =
        if not (SmtReplayCompactWord.bounded_source source) then worker source
        else let
          val actual=ref NONE
          fun make ()=case !actual of SOME theorem=>theorem
            | NONE=>let val theorem=worker source
                    in actual:=SOME theorem;theorem end
        in SmtResource.or_else
          (fn () => bit_law source make)
          make
        end
      val bitblast=SmtBitBlastProve.new_context_with_bit_conversion cached_bit
    in {normalizer=normalizer,sat=sat,projections=projections,
      atoms=atoms,booleans=booleans,hole=hole,word_law=word_law,
      field_law=field_law,atomic_law=atomic_law,bit_law=bit_law,
      bitblast=bitblast,schema_builder=schema_builder,
      fits_word_dag=SmtResource.new_dag_fits
        SmtResource.max_skeleton_replay_dag_nodes,
      node_id=(fn term => (refresh (); (!word_index) term)),
      representation=representation,known_generation=known_generation,
      remember=remember,generation=generation,refresh=refresh} end

  (* Counts in the original three-bit exponent circuit fit two bits after
     retained alignment. Instantiate the checked wire laws on small fields
     before inserting actual arithmetic operands and data. *)
  fun rewrite_fp_general_alignment_in (context : fp_context) term =
    let
      fun decline () = raise Conv.UNCHANGED
      fun small_type ty =
        let val remaining=ref 64
            fun visit ty = if !remaining=0 then false else
              (remaining:= !remaining-1;
               Type.is_vartype ty orelse
                 List.all visit (#Args (Type.dest_thy_type ty)))
        in visit ty end
      fun typed n term = small_type (Term.type_of term) andalso
        Type.compare (Term.type_of term,wordsSyntax.mk_int_word_type n)=EQUAL
      fun named name term =
        let val (head,args)=boolSyntax.strip_comb term
            val {Thy,Name,...}=Term.dest_thy_const head
        in if Thy="smtfloatReplayAddSubWord" andalso Name=name then
            (head,args) else (decline (); (head,args)) end
      fun same a b = Portable.pointer_eq (a,b) orelse
        (case (#node_id context a,#node_id context b) of
           (SOME x,SOME y)=>x=y | _=>false)
      val (head,args)=boolSyntax.strip_comb term
      val _=small_type (Term.type_of head) orelse decline ()
      val {Thy,Name,...}=Term.dest_thy_const head
      val _=Thy="smtfloatReplayAddSubWord" orelse decline ()
      val (scale,aligned,data)=case (Name,args) of
          ("smtfp_word_retained_scale",[_,_]) => (term,NONE,NONE)
        | ("smtfp_word_bounded_align",[scale,exponent,value]) =>
            if wordsSyntax.is_word_type (Term.type_of value) then
              (scale,SOME exponent,SOME value)
            else (decline (); (term,NONE,NONE))
        | _=>(decline (); (term,NONE,NONE))
      val _=typed 4 scale orelse decline ()
      val (scale_head,scale_args)=named "smtfp_word_retained_scale" scale
      val (left,right)=case scale_args of [a,b]=>(a,b)
        | _=>(decline (); (term,term))
      val (exp_head,left_args)=named "smtfp_word_addsub_exp" left
      val (_,right_args)=named "smtfp_word_addsub_exp" right
      val (left_raw,right_raw)=case (left_args,right_args) of
          ([a],[b]) => if typed 3 a andalso typed 3 b then (a,b)
            else (decline (); (term,term))
        | _=>(decline (); (term,term))
      val _=typed 4 left andalso typed 4 right orelse decline ()
      val role=case aligned of NONE=>0 | SOME actual=>
        if same actual left then 0 else if same actual right then 1
        else (decline (); 0)
      val e= #hole context 2010 (Term.type_of left_raw)
      val f= #hole context 2011 (Term.type_of right_raw)
      val x=Term.mk_comb (exp_head,e)
      val y=Term.mk_comb (exp_head,f)
      fun scale_of a b = Term.list_mk_comb (scale_head,[a,b])
      val generic_scale=scale_of x y
      fun cached source make =
        case #node_id context source of NONE=>decline ()
        | SOME _=> #field_law context source make
      val scale_narrow =
        smtfloatReplayAddSubWordTheory.smtfp_word_retained_scale_narrow
      val align_narrow =
        smtfloatReplayAddSubWordTheory.smtfp_word_bounded_align_narrow
      val scale_comm =
        smtfloatReplayAddSubWordTheory.smtfp_word_retained_scale_exp_comm
      fun produce () =
        let
          val (law,substitutions)=case data of
              NONE =>
                let val law= cached generic_scale
                      (fn () => Conv.REWR_CONV
                      scale_narrow generic_scale)
                in (law,[e |-> left_raw,f |-> right_raw]) end
            | SOME value =>
                let
                  val v= #hole context 2012 (Term.type_of value)
                  fun align a b = Term.list_mk_comb
                    (head,[scale_of a b,a,v])
                  val left_source=align x y
                  fun left_law () = cached left_source
                    (fn () => Conv.REWR_CONV
                      align_narrow left_source)
                  val schema=if role=0 then left_source else
                    Term.list_mk_comb (head,[generic_scale,y,v])
                  fun right_law () =
                    let
                      val base=left_law ()
                      val symmetry=Conv.REWR_CONV
                      scale_comm generic_scale
                      val conversion=Thm.MK_COMB
                        (Thm.MK_COMB (Thm.MK_COMB
                          (Thm.REFL head,symmetry),Thm.REFL y),Thm.REFL v)
                      val swapped=Thm.INST [e |-> f,f |-> e] base
                    in SmtSkeletonProve.nodewise_exact_left schema
                      (Thm.TRANS conversion swapped) end
                  val law=if role=0 then left_law () else
                    cached schema right_law
                in (law,[e |-> left_raw,f |-> right_raw,v |-> value]) end
          val theorem=Thm.INST substitutions law
        in SmtSkeletonProve.nodewise_exact_left term theorem end
    in produce () end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
         | SmtSkeletonProve.REANCHOR_LIMIT => raise Conv.UNCHANGED

  (* Equal exponents need no retained alignment circuit. Prove the small
     typed law before inserting its exponent and significand; IDs only select
     a candidate, and nodewise kernel transport checks the actual source. *)
  fun rewrite_fp_alignment_in (context : fp_context) term =
    let
      val (head,arguments)=boolSyntax.strip_comb term
      val {Thy,Name,...}=Term.dest_thy_const head
      val _=Thy="smtfloatReplayAddSubWord" andalso
        (Name="smtfp_word_retained_scale" orelse
         Name="smtfp_word_bounded_align") orelse
        raise Conv.UNCHANGED
      val (first,second)=case arguments of
          [a,b] => (a,b)
        | [a,b,_] => (a,b)
        | _ => raise Conv.UNCHANGED
      (* This optional law must decline before native classification of a
         large annotation; the original producer retains its first gate. *)
      fun small_type ty =
        let val remaining=ref 64
            fun visit ty = if !remaining=0 then false else
              (remaining:= !remaining-1;
               Type.is_vartype ty orelse
                 List.all visit (#Args (Type.dest_thy_type ty)))
        in visit ty end
      val _=small_type (Term.type_of head) orelse raise Conv.UNCHANGED
      fun same a b = Portable.pointer_eq (a,b) orelse
        (case (#node_id context a,#node_id context b) of
           (SOME x,SOME y) => x=y | _ => false)
      val exponent= #hole context 2000 (Term.type_of second)
      val first_schema = if same first second then exponent
        else if Name="smtfp_word_bounded_align" then
          let
            val (scale,args)=boolSyntax.strip_comb first
            val {Thy,Name,...}=Term.dest_thy_const scale
            val _=Thy="smtfloatReplayAddSubWord" andalso
              Name="smtfp_word_retained_scale" orelse
              raise Conv.UNCHANGED
          in case args of [a,b] =>
              if same a second andalso same b second then
                Term.list_mk_comb (scale,[exponent,exponent])
              else raise Conv.UNCHANGED
            | _ => raise Conv.UNCHANGED
          end
        else raise Conv.UNCHANGED
      val parameters=case arguments of
          [_,_] => [(exponent,second)]
        | [_,_,value] =>
            [(exponent,second),
             (#hole context 2001 (Term.type_of value),value)]
        | _ => raise Conv.UNCHANGED
      val schema=Term.list_mk_comb (head,
        [first_schema,exponent] @
        (case parameters of [_,(v,_)] => [v] | _ => []))
      fun make () = simpLib.SIMP_CONV (bossLib.srw_ss())
        [smtfloatReplayAddSubWordTheory.smtfp_word_retained_scale_def,
         smtfloatReplayAddSubWordTheory.smtfp_word_bounded_align_def,
         smtfloatReplayWordTheory.smtfp_word_lsl_bv_def,
         boolTheory.LET_THM,wordsTheory.WORD_SUB_REFL,
         wordsTheory.WORD_LS]
        schema
      val law = #field_law context schema make
      val theorem=Thm.INST
        (List.map (fn (v,value)=>v |-> value) parameters) law
    in SmtSkeletonProve.nodewise_exact_left term theorem end
    handle Feedback.HOL_ERR _ =>
             rewrite_fp_general_alignment_in context term
         | SmtSkeletonProve.REANCHOR_LIMIT =>
             rewrite_fp_general_alignment_in context term
         | Conv.UNCHANGED => rewrite_fp_general_alignment_in context term

  (* Prove the rounding wire law on bounded typed fields, then insert data.
     Projection spines expose this producer before the generic helper unfolds
     quotient, residue and divisor into independent dynamic-shift circuits. *)
  fun rewrite_fp_grs_in (context : fp_context) term =
    let
      fun decline () = raise Conv.UNCHANGED
      fun small_type ty =
        let val remaining=ref 64
            fun visit ty = if !remaining=0 then false else
              (remaining:= !remaining-1;
               Type.is_vartype ty orelse
                 List.all visit (#Args (Type.dest_thy_type ty)))
        in visit ty end
      fun typed width term = Type.compare
        (Term.type_of term,wordsSyntax.mk_int_word_type width)=EQUAL
      fun source_law head name arguments source =
        let
          val _=List.all (small_type o Term.type_of)
            (source::arguments) orelse decline ()
          val (definition,offset)=case (name,arguments) of
              ("smtfp_word_encode_fields",[_,_,_,scale,data]) =>
                if typed 4 scale andalso typed 9 data then
                  (smtfloatReplayEncodeWordTheory.smtfp_word_encode_fields_grs,
                   2020)
                else (decline (); raise Conv.UNCHANGED)
            | ("smtfp_word_round_qrd_up",[_,_,data,count]) =>
                if typed 9 data andalso typed 4 count then
                  (smtfloatReplayEncodeWordTheory.smtfp_word_round_qrd_up_def,
                   2030)
                else (decline (); raise Conv.UNCHANGED)
            | _ => (decline (); raise Conv.UNCHANGED)
          val variables=ListPair.mapEq (fn (position,argument)=>
            #hole context (offset+position) (Term.type_of argument))
            (List.tabulate (List.length arguments,fn i=>i),arguments)
          val schema=Term.list_mk_comb (head,variables)
          val _=Option.isSome (#node_id context schema) orelse decline ()
          fun make () = Conv.CONV_RULE
            (Conv.RAND_CONV (simpLib.SIMP_CONV bossLib.pure_ss
              [boolTheory.LET_THM])) (Conv.REWR_CONV definition schema)
          val law = #field_law context schema make
          val theorem=Thm.INST (ListPair.mapEq
            (fn (variable,argument)=>variable |-> argument)
            (variables,arguments)) law
        in SmtSkeletonProve.nodewise_exact_left source theorem end
      fun visit 0 source = (decline (); Thm.REFL source)
        | visit fuel source =
          let
            val (head,arguments)=boolSyntax.strip_comb source
            val {Thy,Name,...}=Term.dest_thy_const head
          in
            if Thy="pair" andalso (Name="FST" orelse Name="SND") then
              let
                val _=small_type (Term.type_of head) orelse decline ()
                val operand=case arguments of [operand]=>operand
                  | _=>(decline (); source)
                val proof=visit (fuel-1) operand
              in SmtSkeletonProve.nodewise_exact_left source
                (Thm.AP_TERM head proof) end
            else if Thy="smtfloatReplayEncodeWord" then
              source_law head Name arguments source
            else (decline (); Thm.REFL source)
          end
    in visit 8 term end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
         | SmtSkeletonProve.REANCHOR_LIMIT => raise Conv.UNCHANGED

  (* A native self-add law avoids two complete alignment/rounding circuits.
     Alias IDs select bounded holes; the kernel checks the inserted source. *)
  fun rewrite_fp_self_add_in (context : fp_context) term =
    let
      fun decline () = raise Conv.UNCHANGED
      fun small_type ty =
        let val remaining=ref 64
            fun visit ty = if !remaining=0 then false else
              (remaining:= !remaining-1;
               Type.is_vartype ty orelse
                 List.all visit (#Args (Type.dest_thy_type ty)))
        in visit ty end
      fun same a b = Portable.pointer_eq (a,b) orelse
        (case (#node_id context a,#node_id context b) of
           (SOME x,SOME y)=>x=y | _=>false)
      fun visit 0 source = (decline (); Thm.REFL source)
        | visit fuel source =
          let
            val (head,args)=boolSyntax.strip_comb source
            val {Thy,Name,...}=Term.dest_thy_const head
            val _=small_type (Term.type_of head) orelse decline ()
          in
            if Thy="pair" andalso (Name="FST" orelse Name="SND") then
              (case args of [operand]=>
                 SmtSkeletonProve.nodewise_exact_left source
                   (Thm.AP_TERM head (visit (fuel-1) operand))
               | _=>(decline (); Thm.REFL source))
            else if Thy="smtfloatReplayAddSubWord" andalso
                Name="smtfp_word_addsub_fields" then
              (case args of [subtract,mode,s,e,f,t,g,h,c,d]=>
                let
                  val _=Term.aconv subtract boolSyntax.F andalso
                    same s t andalso same e g andalso same f h andalso
                    Option.isSome (SmtReplayImport.bounded_raw_size 32 mode)
                    orelse decline ()
                  val variables=ListPair.mapEq (fn (position,argument)=>
                    #hole context position (Term.type_of argument))
                    ([2040,2041,2042],[s,e,f])
                  val schema=Term.list_mk_comb (head,
                    [subtract,mode] @ variables @ variables @ [c,d])
                  val _=Option.isSome (#node_id context schema)
                    orelse decline ()
                  val definition =
                    smtfloatReplayAddSubWordTheory.smtfp_word_add_self_rne_fields
                  fun make () = simpLib.SIMP_CONV bossLib.pure_ss
                    [smtfloatTheory.smtfp_unpack_pack_rounding,
                     definition] schema
                  val law=
                    (fn () => #field_law context schema make) ()
                  val _=not (Term.aconv (boolSyntax.lhs (Thm.concl law))
                    (boolSyntax.rhs (Thm.concl law))) orelse decline ()
                  val theorem=Thm.INST (ListPair.mapEq
                    (fn (variable,actual)=>variable |-> actual)
                    (variables,[s,e,f])) law
                in SmtSkeletonProve.nodewise_exact_left source theorem end
              | _=>(decline (); Thm.REFL source))
            else (decline (); Thm.REFL source)
          end
    in visit 8 term end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
         | SmtSkeletonProve.REANCHOR_LIMIT => raise Conv.UNCHANGED

  fun rewrite_fp_compact_fields_in context term =
    rewrite_fp_self_add_in context term
    handle Conv.UNCHANGED =>
      (rewrite_fp_grs_in context term
       handle Conv.UNCHANGED => rewrite_fp_alignment_in context term)

  (* Share a checked proposal or definitive miss across the proof. A bounded
     miss only describes the allowance at which we looked. *)
  type chosen_bits = {definitions : Term.term list,
                      theorems : (Term.term, Thm.thm) Redblackmap.dict}
  datatype proposed_bits =
    Unsearched of Z3_FreshDefinitions.proof_data
  | Searched of chosen_bits option
  | Bounded_miss of IntInf.int * Z3_FreshDefinitions.proof_data

  datatype bit_check =
      Proven of Thm.thm
    | Refuted_bit
    | Failed
    | Stopped of Time.time

  datatype cached_bit_check =
      Checked_bit of Thm.thm
    | Checked_bit_refutation
    | Declined_bit_at of (IntInf.int * bool) list

  type bit_checks = ((Term.term * Term.term list * Term.term list),
                     cached_bit_check) Redblackmap.dict ref

  fun new_bit_checks () : bit_checks =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val terms = List.collate order
      fun compare ((a, da, pa), (b, db, pb)) =
        case order (a, b) of
          EQUAL => (case terms (da, db) of
                      EQUAL => terms (pa, pb)
                    | order => order)
        | order => order
    in ref (Redblackmap.mkDict compare) end

  datatype assertion_projection =
      Surface | Store | CountArrays | CountArraysWithStore

  type assertion_equations = (Thm.thm list * Thm.thm list) Termtab.table

  fun index_assertion assertion index =
    let
      fun add theorem index =
        let
          val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
          fun update key entry = Termtab.map_default (key, ([], [])) entry
        in
          if Term.aconv left right then index else
          let
            val index = update left (fn (forward, backward) =>
              (theorem :: forward, backward)) index
          in update right (fn (forward, backward) =>
            (forward, Thm.SYM theorem :: backward)) index end
        end
      fun equality theorem =
        let val conclusion = Thm.concl theorem in
          if boolSyntax.is_eq conclusion then SOME theorem
          else if Term.is_var conclusion then SOME (Drule.EQT_INTRO theorem)
          else if boolSyntax.is_neg conclusion andalso
                  Term.is_var (boolSyntax.dest_neg conclusion)
          then SOME (Drule.EQF_INTRO theorem)
          else NONE
        end
    in
      List.foldl (fn (theorem, index) => add theorem index) index
        (List.concat (List.map (fn theorem =>
          theorem :: List.filter (boolSyntax.is_eq o Thm.concl)
            (SmtSeqEquations.cancel_fact theorem))
          (List.mapPartial equality
            (SmtSeqEquations.conjunctive_facts (Thm.ASSUME assertion)))))
    end

  type state = {
    (* The exact assertions emitted for the original goal.  An [asserted]
       proof node must follow by checked inference from this inventory. *)
    allowed_asserted_hyps : Term.term HOLset.set,
    assertion_projections :
      (assertion_projection * (Conv.conv * Thm.thm Termtab.table)) list ref,
    datatype_services : {admit : Term.term -> unit,
      prove : SmtDatatypeProve.metis_retry -> Term.term -> Thm.thm},
    (* keeps track of assumptions; (only) these may remain in the
       final theorem *)
    asserted_hyps : Term.term HOLset.set,
    asserted_equations : assertion_equations Susp.susp,
    allowed_equations : assertion_equations Susp.susp,
    (* keeps track of definitions introduced by Z3; these get added during the
       proof and are deleted at the end, just before returning the final
       theorem.  Each is an equality with a proof variable on at least one
       side.  Its stored orientation is retained; when both sides are proof
       variables, the stored left side is the established definition name. *)
    definition_hyps : Term.term HOLset.set,
    (* The equations of [definition_hyps], by their left sides. *)
    definitions_by_lhs : (Term.term, Term.term HOLset.set) Redblackmap.dict,
    (* Ordered actual state_define occurrences, including duplicates. *)
    definition_occurrences_rev : Term.term list option,
    (* Proof variables still eligible for a definition.  [state_define]
       removes an oriented definition's established left-hand name once,
       instead of rescanning every prior definition at each rewrite. *)
    flexible_vars : Term.term HOLset.set,
    (* stores certain theorems (proved by 'rewrite' or 'th_lemma') for
       later retrieval, to avoid re-reproving them *)
    thm_cache : Thm.thm Net.net,
    large_thm_cache : (Term.term * Thm.thm) list,
    (* contains all of the variables that Z3 has defined *)
    var_set : Term.term HOLset.set,
    fresh_data : Z3_FreshDefinitions.proof_data,
    (* Checked packed witnesses, indexed by the proof-local word. *)
    packed_words :
      (Term.term, SmtFpProve.packed_witness) Redblackmap.dict,
    (* Fresh names that [Z3_FreshDefinitions] has defined. *)
    fresh_bits : Term.term HOLset.set,
    (* The stated definitions of introduced names and Boolean literals. *)
    named_definitions : Term.term list Termtab.table,
    boolean_aliases : Term.term Termtab.table Susp.susp,
    (* The definitions of the fresh Booleans that the proof states no link
       for. *)
    proposed_bits : proposed_bits ref,
    proposed_bit_checks : bit_checks,
    (* The list-of-bits schemas that replaying this proof has needed. *)
    listed_bit_schemas : SmtListedBits.schemas,
    word_dividers : SmtWordDivider.cache,
    (* Exact per-translation operator provenance.  Only definitions selected
       by SmtLib's EncodedSymbol records may be unfolded during replay. *)
    translation_definitions : SmtLib.emitted_definition list,
    (* One mutable atom cache for the complete proof replay.  Every general
       reduction node in this state shares its owning-theory expansions. *)
    skeleton_context : SmtSkeletonProve.context,
    word_context : SmtWordGraph.context,
    frontier_context : SmtSkeletonProve.sat_context,
    def_skeleton_context : SmtSkeletonProve.context option ref,
    fp_context : fp_context,
    (* General regex-index consequences are derived from the asserted DAG.
       Share their checked specializations across all nodes in one proof. *)
    string_index_cache : SmtStringProve.contextual_index_cache,
    z3_version : string,
    supplied_version : string
  }

  fun datatype_admit (state : state) = #admit (#datatype_services state)

  fun state_assert (s : state) (t : Term.term) : state =
    {
      datatype_services = #datatype_services s,
      allowed_asserted_hyps = #allowed_asserted_hyps s,
      assertion_projections = #assertion_projections s,
      asserted_hyps = HOLset.add (#asserted_hyps s, t),
      asserted_equations =
        if HOLset.member (#asserted_hyps s, t) then #asserted_equations s
        else Susp.delay (fn () =>
          index_assertion t (Susp.force (#asserted_equations s))),
      allowed_equations = #allowed_equations s,
      fp_context = #fp_context s,
      definition_hyps = #definition_hyps s,
      definitions_by_lhs = #definitions_by_lhs s,
      definition_occurrences_rev = #definition_occurrences_rev s,
      flexible_vars = #flexible_vars s,
      thm_cache = #thm_cache s,
      large_thm_cache = #large_thm_cache s,
      var_set = #var_set s,
      fresh_data = #fresh_data s,
      packed_words = #packed_words s,
      fresh_bits = #fresh_bits s,
      named_definitions = #named_definitions s,
      boolean_aliases = #boolean_aliases s,
      proposed_bits = #proposed_bits s,
      proposed_bit_checks = #proposed_bit_checks s,
      listed_bit_schemas = #listed_bit_schemas s,
      word_dividers = #word_dividers s,
      translation_definitions = #translation_definitions s,
      skeleton_context = #skeleton_context s,
      word_context = #word_context s,
      frontier_context = #frontier_context s,
      def_skeleton_context = #def_skeleton_context s,
      string_index_cache = #string_index_cache s,
      z3_version = #z3_version s,
      supplied_version = #supplied_version s
    }

  fun oriented_definition_parts var_set definition =
    let
      val (left, right) = boolSyntax.dest_eq definition
      fun eligible term =
        Term.is_var term andalso HOLset.member (var_set, term)
    in
      if eligible left then SOME (left, right)
      else if eligible right then SOME (right, left)
      else NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  fun oriented_definition_name var_set definition =
    Option.map Lib.fst (oriented_definition_parts var_set definition)

  fun index_definition vars (definition, index) =
    case oriented_definition_parts vars definition of
      NONE => index
    | SOME (lhs, _) =>
        Redblackmap.insert (index, lhs, HOLset.add
          (Option.getOpt (Redblackmap.peek (index, lhs), Term.empty_tmset),
           definition))

  (* The proof-local definitions of the variables in [variables]. *)
  fun definitions_of (state : state) variables =
    List.concat (List.map (fn variable =>
      case Redblackmap.peek (#definitions_by_lhs state, variable) of
        NONE => []
      | SOME definitions => HOLset.listItems definitions)
      (HOLset.listItems variables))

  (* Follow only names in the target and in their defining values. *)
  fun definition_closure (state : state) variables =
    let
      fun visit (name, (seen, definitions)) =
        if HOLset.member (seen, name) then (seen, definitions)
        else
          let val seen = HOLset.add (seen, name) in
            case Redblackmap.peek (#definitions_by_lhs state, name) of
              NONE => (seen, definitions)
            | SOME equations => HOLset.foldl include_equation
                (seen, definitions) equations
          end
      and include_equation (equation, (seen, definitions)) =
        case oriented_definition_parts (#var_set state) equation of
          NONE => (seen, definitions)
        | SOME (_, value) => HOLset.foldl visit
            (seen, HOLset.add (definitions, equation))
            (replay_free_variables value)
    in
      HOLset.listItems (#2 (HOLset.foldl visit
        (Term.empty_tmset, Term.empty_tmset) variables))
    end

  fun state_define_in (s : state) terms fresh_bits var_set : state =
    let
      val newly_rigid = List.mapPartial
        (oriented_definition_name var_set) terms
      fun make_rigid (name, flexible) =
        HOLset.delete (flexible, name)
        handle HOLset.NotFound => flexible
      fun index_packed (definition, (index, bits)) =
        case SmtFpProve.dest_packed_definition definition of
          SOME (source, word) =>
            (Redblackmap.insert (index, word,
               {source=source, word=word, definition=definition,
                fields=Susp.delay (fn () =>
                  SmtFpProve.packed_fields definition)}),
             HOLset.add (bits, word))
        | NONE => (index, bits)
      val (packed_words, fresh_bits) =
        List.foldl index_packed (#packed_words s, fresh_bits) terms
      val proposed_bits =
        if Redblackmap.numItems packed_words =
             Redblackmap.numItems (#packed_words s) then #proposed_bits s
        else ref (Unsearched (#fresh_data s))
    in {
      allowed_asserted_hyps = #allowed_asserted_hyps s,
      assertion_projections = #assertion_projections s,
      asserted_hyps = #asserted_hyps s,
      asserted_equations = #asserted_equations s,
      allowed_equations = #allowed_equations s,
      definition_hyps = HOLset.addList (#definition_hyps s, terms),
      definitions_by_lhs =
        List.foldl (index_definition var_set)
          (#definitions_by_lhs s) terms,
      fp_context = #fp_context s,
      definition_occurrences_rev =
        case #definition_occurrences_rev s of NONE => NONE
        | SOME previous => SOME (List.rev terms @ previous),
      flexible_vars = List.foldl make_rigid (#flexible_vars s) newly_rigid,
      datatype_services = #datatype_services s,
      thm_cache = #thm_cache s,
      large_thm_cache = #large_thm_cache s,
      var_set = var_set,
      fresh_data = #fresh_data s,
      packed_words = packed_words,
      fresh_bits = fresh_bits,
      named_definitions = #named_definitions s,
      boolean_aliases = #boolean_aliases s,
      proposed_bits = proposed_bits,
      proposed_bit_checks = #proposed_bit_checks s,
      listed_bit_schemas = #listed_bit_schemas s,
      word_dividers = #word_dividers s,
      translation_definitions = #translation_definitions s,
      skeleton_context = #skeleton_context s,
      word_context = #word_context s,
      frontier_context = #frontier_context s,
      def_skeleton_context = #def_skeleton_context s,
      string_index_cache = #string_index_cache s,
      z3_version = #z3_version s,
      supplied_version = #supplied_version s
    } end

  fun state_define_with_fresh_bits (s : state) terms fresh_bits =
    state_define_in s terms fresh_bits (#var_set s)

  fun state_define (s : state) terms =
    state_define_with_fresh_bits s terms (#fresh_bits s)

  (* New circuit names enter replay only when a checked step uses them. *)
  fun state_divider_hypotheses (s : state) theorem =
    case List.filter (fn eq => not (HOLset.member (#definition_hyps s, eq)))
        (SmtWordDivider.hypotheses (#word_dividers s) theorem) of
      [] => s
    | equations => state_define_in s equations (#fresh_bits s)
        (HOLset.addList (#var_set s, List.map boolSyntax.lhs equations))

  (* Unfolded size steers theorem lookup between Net and exact matching. *)
  val theorem_net_node_limit = 16384

  (* Net indexing walks the unfolded term.  A large shared conclusion is
     cheap as a DAG but can be prohibitively expensive to index.  Keep such
     theorems in an exact-match cache instead. *)
  fun state_cache_thm (s : state) (thm : Thm.thm) : state =
    let
      val s = state_divider_hypotheses s thm
      val conclusion = Thm.concl thm
      val large =
        SmtResource.term_nodes_up_to theorem_net_node_limit conclusion >
        theorem_net_node_limit
    in {
      allowed_asserted_hyps = #allowed_asserted_hyps s,
      assertion_projections = #assertion_projections s,
      asserted_hyps = #asserted_hyps s,
      asserted_equations = #asserted_equations s,
      allowed_equations = #allowed_equations s,
      definition_hyps = #definition_hyps s,
      definitions_by_lhs = #definitions_by_lhs s,
      definition_occurrences_rev = #definition_occurrences_rev s,
      flexible_vars = #flexible_vars s,
      datatype_services = #datatype_services s,
      fp_context = #fp_context s,
      thm_cache = if large then #thm_cache s
                  else Net.insert (conclusion, thm) (#thm_cache s),
      large_thm_cache =
        if large then (conclusion, thm) :: #large_thm_cache s
        else #large_thm_cache s,
      var_set = #var_set s,
      fresh_data = #fresh_data s,
      packed_words = #packed_words s,
      fresh_bits = #fresh_bits s,
      named_definitions = #named_definitions s,
      boolean_aliases = #boolean_aliases s,
      proposed_bits = #proposed_bits s,
      proposed_bit_checks = #proposed_bit_checks s,
      listed_bit_schemas = #listed_bit_schemas s,
      word_dividers = #word_dividers s,
      translation_definitions = #translation_definitions s,
      skeleton_context = #skeleton_context s,
      word_context = #word_context s,
      frontier_context = #frontier_context s,
      def_skeleton_context = #def_skeleton_context s,
      string_index_cache = #string_index_cache s,
      z3_version = #z3_version s,
      supplied_version = #supplied_version s
    } end

  fun available_hypotheses (s : state) theorem =
    let
      fun unavailable hypothesis =
        not (HOLset.member (#asserted_hyps s, hypothesis) orelse
             HOLset.member (#definition_hyps s, hypothesis))
    in not (Option.isSome (HOLset.find unavailable (Thm.hypset theorem))) end

  fun state_exact_proposed_thm (s : state) target =
    case !(#proposed_bits s) of
      Searched (SOME {theorems, ...}) =>
        (case Redblackmap.peek (theorems, target) of
           SOME theorem =>
             if available_hypotheses s theorem then
               SOME (SmtSkeletonProve.exact_conclusion target theorem)
             else NONE
         | NONE => NONE)
    | _ => NONE

  fun state_inst_cached_thm (s : state) (t : Term.term) : Thm.thm =
    let
      val available = available_hypotheses s
      fun instantiate thm =
        let val thm = Library.exact_inst thm t in
          if available thm then thm
          else raise ERR "state_inst_cached_thm" "unavailable hypothesis"
        end
      fun lookup_net () =
        Lib.tryfind instantiate (Net.match t (#thm_cache s))
    in
      if not (List.null (#large_thm_cache s)) andalso
         SmtResource.term_nodes_up_to theorem_net_node_limit t >
           theorem_net_node_limit then
        let
          val order = SmtSkeletonProve.new_semantic_order ()
          fun exact_large (saved, thm) =
            order (saved,t) = EQUAL andalso available thm
        in
          case List.find exact_large (#large_thm_cache s) of
            SOME (_, thm) => SmtSkeletonProve.exact_conclusion t thm
          | NONE => lookup_net ()
        end
      else lookup_net ()
    end

  (* FP decomposition theorems carry proof-local packed-word definitions.
     Instantiating one cached decomposition at a different FP/BV pair creates
     a second definition for the same skolem and breaks checked definition
     elimination.  FP replay therefore reuses only the exact recorded
     conclusion; its cheap proforma rung can simply re-prove other instances. *)
  fun state_exact_cached_thm (s : state) (t : Term.term) : Thm.thm =
    let
      fun lookup_net () =
        Lib.tryfind
          (fn thm =>
            if Thm.concl thm ~~ t then thm
            else raise ERR "state_exact_cached_thm"
              "different conclusion")
          (Net.match t (#thm_cache s))
    in
      if not (List.null (#large_thm_cache s)) andalso
         SmtResource.term_nodes_up_to theorem_net_node_limit t >
           theorem_net_node_limit then
        (case List.find
           (fn (saved, _) =>
             CPC_ProofReplay.sharing_aware_aconv saved t)
           (#large_thm_cache s) of
           SOME (_, thm) => thm
         | NONE => lookup_net ())
      else lookup_net ()
    end

  (***************************************************************************)
  (* auxiliary functions                                                     *)
  (***************************************************************************)

  (* |- l1 \/ l2 \/ ... \/ ln \/ t   |- ~l1   |- ~l2   |- ...   |- ~ln
     -----------------------------------------------------------------
                                  |- t

     The input clause (including "t") is really treated as a set of
     literals: the resolvents need not be in the correct order, "t"
     need not be the rightmost disjunct (and if "t" is a disjunction,
     its disjuncts may even be spread throughout the input clause).
     Note also that "t" may be F, in which case it need not be present
     in the input clause.

     We treat all "~li" as atomic, even if they are negated
     disjunctions. *)
  fun unit_resolution (thms, t) =
  let
    val _ = if List.null thms then
        raise ERR "unit_resolution" ""
      else ()
    (* Short clauses need only a few comparisons. Promote to an ordered
       map for larger clauses, keeping the latest proof of each literal. *)
    datatype proofs = Short of (Term.term * Thm.thm) list
                    | Long of (Term.term, Thm.thm) Redblackmap.dict
    fun insert ((literal, proof), dict) =
      Redblackmap.insert (dict, literal, proof)
    fun add (Long dict) entry = Long (insert (entry,dict))
      | add (Short entries) entry =
          if List.length entries < 8 then Short (entry :: entries)
          else Long (List.foldr insert (Redblackmap.mkDict Term.compare)
                       (entry :: entries))
    fun lookup (Long dict) term = Redblackmap.peek (dict,term)
      | lookup (Short entries) term =
          Option.map #2 (List.find
            (fn (literal,_) => Term.term_eq literal term) entries)
    fun disjuncts dict (disj, thm) =
      case satCommonTools.dest_disjunction disj of
        NONE => add dict (disj, thm)
      | SOME (l, r) =>
        let
          (* |- l \/ r ==> ... *)
          val thm = Thm.DISCH disj thm
          val l_imp_concl = Thm.MP thm (Thm.DISJ1 (Thm.ASSUME l) r)
          val r_imp_concl = Thm.MP thm (Thm.DISJ2 l (Thm.ASSUME r))
        in
          disjuncts (disjuncts dict (l, l_imp_concl)) (r, r_imp_concl)
        end
    fun prove_from_disj dict disj =
      if Term.aconv disj boolSyntax.F then
        Thm.CCONTR t (Thm.ASSUME boolSyntax.F)
      else case lookup dict disj of
        SOME th => th
      | NONE =>
        let
          val (l, r) = boolSyntax.dest_disj disj
          val l_th = prove_from_disj dict l
          val r_th = prove_from_disj dict r
        in
          Thm.DISJ_CASES (Thm.ASSUME disj) l_th r_th
        end
    val dict = disjuncts (Short []) (t, Thm.ASSUME t)
    (* derive 't' from each negated resolvent *)
    val dict = List.foldl (fn (th, dict) =>
      let
        val lit = Thm.concl th
        (* MP accepts negation directly. Contradict the complementary
           literal without instantiating an intermediate implication. *)
        val (neg_lit, contradiction) =
          case satCommonTools.dest_negation lit of
            SOME atom => (atom, Thm.MP th (Thm.ASSUME atom))
          | NONE =>
            let val neg = boolSyntax.mk_neg lit
            in (neg, Thm.MP (Thm.ASSUME neg) th) end
      in
        add dict (neg_lit, Thm.CCONTR t contradiction)
      end) dict (List.tl thms)
    val clause = Thm.concl (List.hd thms)
    val clause_imp_t = prove_from_disj dict clause
  in
    Thm.MP (Thm.DISCH clause clause_imp_t) (List.hd thms)
  end

  val type_contains = Library.type_contains  (* shared, see Library.sml *)

  fun has_arith_atom tm =
    Library.term_contains_type
      (fn ty =>
        Type.compare (ty, intSyntax.int_ty) = EQUAL orelse
        Type.compare (ty, realSyntax.real_ty) = EQUAL) tm

  fun is_function_type ty =
    Lib.can Type.dom_rng ty

  fun has_array_atom tm =
    Lib.can (HolKernel.find_term (fn subtm =>
      combinSyntax.is_update_comb subtm orelse
      (Term.is_comb subtm andalso
       let val rator = Lib.fst (Term.dest_comb subtm)
       in
         (Term.is_var rator andalso is_function_type (Term.type_of rator))
         orelse combinSyntax.is_update_comb rator
       end) orelse
      (Term.is_var subtm andalso is_function_type (Term.type_of subtm)))) tm

  (* returns "|- l = r", provided 'l' and 'r' are conjunctions that can be
     obtained from each other using associativity, commutativity and
     idempotence of conjunction, and identity of "T" wrt. conjunction.

     If 'r' is "F", 'l' must either contain "F" as a conjunct, or 'l'
     must contain both a literal and its negation. *)
  fun rewrite_conj_legacy (l, r) =
    let
      val Tl = boolSyntax.mk_conj (boolSyntax.T, l)
      val Tr = boolSyntax.mk_conj (boolSyntax.T, r)
      val Tl_eq_Tr = Drule.CONJUNCTS_AC (Tl, Tr)
      val p = Term.mk_var ("p", Type.bool)
      val q = Term.mk_var ("q", Type.bool)
    in
      Thm.MP (Thm.INST [p |-> l, q |-> r] T_AND) Tl_eq_Tr
    end
    handle Feedback.HOL_ERR _ =>
      if Feq r then
        let
          val l_imp_F = Thm.DISCH l (Library.gen_contradiction (Thm.ASSUME l))
        in
          Drule.EQF_INTRO (Thm.NOT_INTRO l_imp_F)
        end
      else
        raise ERR "rewrite_conj" ""

  (* returns "|- l = r", provided 'l' and 'r' are disjunctions that can be
     obtained from each other using associativity, commutativity and
     idempotence of disjunction, and identity of "F" wrt. disjunction.

     If 'r' is "T", 'l' must contain "T" as a disjunct, or 'l' must contain
     both a literal and its negation. *)
  fun rewrite_disj_legacy (l, r) =
    let
      val Fl = boolSyntax.mk_disj (boolSyntax.F, l)
      val Fr = boolSyntax.mk_disj (boolSyntax.F, r)
      val Fl_eq_Fr = Drule.DISJUNCTS_AC (Fl, Fr)
      val p = Term.mk_var ("p", Type.bool)
      val q = Term.mk_var ("q", Type.bool)
    in
      Thm.MP (Thm.INST [p |-> l, q |-> r] F_OR) Fl_eq_Fr
    end
    handle Feedback.HOL_ERR _ =>
      if Teq r then
        Drule.EQT_INTRO (Library.gen_excluded_middle l)
      else
        raise ERR "rewrite_disj" ""

  (* AC needs only the connective spine and equality/polarity of its atoms.
     Native AC compares whole atoms, which can unfold shared FP/BV circuits.
     Prove the same law on bounded Boolean names, then use the existing
     checked root-schema boundary to insert the original operands once. *)
  local
    structure G = SmtReplayGraph
    structure C = SmtReplayCanonGraph
    exception AC_PREFIX
  in
  fun compact_boolean_ac legacy dest make (left,right) =
    let
      val maximum = SmtResource.max_skeleton_replay_dag_nodes
      val polarities = Teq right orelse Feq right
      val graph = G.new ()
      val scope = G.root_scope graph
      val order = SmtSkeletonProve.new_semantic_order ()
      val atoms = ref (Redblackmap.mkDict order)
      val parameters = ref []
      val memo = Array.array (4093,[] : (Term.term * Term.term) list)
      val entries = ref 0
      fun atom term = case Redblackmap.peek (!atoms,term) of
          SOME variable => variable
        | NONE =>
            let
              val variable = Term.genvar Type.bool
              val source = G.retain_source graph scope term
              val _ = atoms := Redblackmap.insert (!atoms,term,variable)
              val _ = parameters := (variable,#node source) :: !parameters
            in variable end
      fun prefix term =
        let val bucket = SmtResource.pointer_bucket 4093 term in
          case List.find (fn (old,_) => Portable.pointer_eq (old,term))
              (Array.sub (memo,bucket)) of SOME (_,named) => named
          | NONE =>
              let
                val _ = if !entries < maximum then entries := !entries+1
                  else raise AC_PREFIX
                val named = case Lib.total dest term of
                    SOME (a,b) => make (prefix a,prefix b)
                  | NONE =>
                      if polarities andalso boolSyntax.is_neg term then
                        boolSyntax.mk_neg (prefix (boolSyntax.dest_neg term))
                      else if Teq term then boolSyntax.T
                      else if Feq term then boolSyntax.F else atom term
                val _ = Array.update (memo,bucket,
                  (term,named) :: Array.sub (memo,bucket))
              in named end
        end
      val named = (prefix left,prefix right)
      val target = boolSyntax.mk_eq named
      val _ = if Option.isSome
          (SmtReplayImport.bounded_raw_size maximum target) then ()
        else raise AC_PREFIX
      val theorem = legacy named handle Feedback.HOL_ERR error =>
        if polarities then raise AC_PREFIX else raise Feedback.HOL_ERR error
      val pairs = List.rev (!parameters)
      val schema = C.checked_graph_schema graph scope
        {theorem=Drule.EQT_INTRO theorem,holes=List.map #1 pairs,
         operands=List.map #2 pairs,template_limit=maximum}
      val plan = C.graph_schema_leaf graph scope schema
    in case C.realize_typed_root_schema graph maximum plan of
        NONE => NONE
      | SOME theorem => SOME (SmtSkeletonProve.exact_conclusion
          (boolSyntax.mk_eq (left,right)) (Drule.EQT_ELIM theorem))
    end handle AC_PREFIX => NONE
      | Feedback.HOL_ERR error =>
          if SmtResource.is_limit error then NONE
          else raise Feedback.HOL_ERR error

  fun rewrite_ac legacy dest make (left,right) =
    if Option.isSome (SmtReplayImport.bounded_raw_size 256
        (boolSyntax.mk_eq (left,right))) then legacy (left,right)
    else case compact_boolean_ac legacy dest make (left,right) of
        SOME theorem => theorem
      | NONE => legacy (left,right)

  val rewrite_conj = rewrite_ac rewrite_conj_legacy
    boolSyntax.dest_conj boolSyntax.mk_conj
  val rewrite_disj = rewrite_ac rewrite_disj_legacy
    boolSyntax.dest_disj boolSyntax.mk_disj
  end

  (* |- r1 /\ ... /\ rn = ~(s1 \/ ... \/ sn)

     Note that q <=> p may be negated to p <=> ~q.  Also, p <=> ~q may
     be negated to p <=> q. *)
  fun rewrite_nnf (l, r) =
  let
    val disj = boolSyntax.dest_neg r
    val conj_ths = Drule.CONJUNCTS (Thm.ASSUME l)
    (* transform equivalences in 'l' into equivalences as they appear
       in 'disj' *)
    val conj_dict = List.foldl (fn (th, dict) => Redblackmap.insert
      (dict, Thm.concl th, th)) (Redblackmap.mkDict Term.compare) conj_ths
    val var_p = Term.mk_var ("p", Type.bool)
    val var_q = Term.mk_var ("q", Type.bool)
    (* we map over equivalences in 'disj', possibly obtaining the
       negation of each one by forward reasoning from a suitable
       theorem in 'conj_dict' *)
    val iff_ths = List.mapPartial (Lib.total (fn t =>
      let
        val (p, q) = boolSyntax.dest_eq t  (* may fail *)
        val neg_q = boolSyntax.mk_neg q  (* may fail (because of type) *)
      in
        let
          val th = Redblackmap.find (conj_dict, boolSyntax.mk_eq (p, neg_q))
        in
          (* l |- ~(p <=> q) *)
          Thm.MP (Thm.INST [var_p |-> p, var_q |-> q] NEG_IFF_2_1) th
        end
        handle Redblackmap.NotFound =>
          let
            val q = boolSyntax.dest_neg q  (* may fail *)
            val th = Redblackmap.find (conj_dict, boolSyntax.mk_eq (q, p))
          in
            (* l |- ~(p <=> ~q) *)
            Thm.MP (Thm.INST [var_p |-> p, var_q |-> q] NEG_IFF_1_1) th
          end
      end)) (boolSyntax.strip_disj disj)
    (* [l, disj] |- F *)
    val F_th = unit_resolution (Thm.ASSUME disj :: conj_ths @ iff_ths,
      boolSyntax.F)
    fun disjuncts dict (thmfun, concl) =
    let
      val (l, r) = boolSyntax.dest_disj concl  (* may fail *)
    in
      disjuncts (disjuncts dict (fn th => thmfun (Thm.DISJ1 th r), l))
        (fn th => thmfun (Thm.DISJ2 l th), r)
    end
    handle Feedback.HOL_ERR _ =>  (* 'concl' is not a disjunction *)
      let
        (* |- concl ==> disjunction *)
        val th = Thm.DISCH concl (thmfun (Thm.ASSUME concl))
        (* ~disjunction |- ~concl *)
        val th = Drule.UNDISCH (Drule.CONTRAPOS th)
        val th = Thm.MP (Thm.SPEC (boolSyntax.dest_neg concl) NOT_NOT_ELIM) th
          handle Feedback.HOL_ERR _ => th
        val t = Thm.concl th
        val dict = Redblackmap.insert (dict, t, th)
      in
        (* if 't' is a negated equivalence, we check whether it can be
           transformed into an equivalence that is present in 'l' *)
        let
          val (p, q) = boolSyntax.dest_eq (boolSyntax.dest_neg t) (* may fail *)
          val neg_q = boolSyntax.mk_neg q  (* may fail (because of type) *)
        in
          let
            val _ = Redblackmap.find (conj_dict, boolSyntax.mk_eq (p, neg_q))
            (* ~disjunction |- p <=> ~q *)
            val subst = [var_p |-> p, var_q |-> q]
            val th1 = Thm.MP (Thm.INST subst NEG_IFF_2_2) th
            val dict = Redblackmap.insert (dict, Thm.concl th1, th1)
          in
            let
              val q = boolSyntax.dest_neg q  (* may fail *)
              val _ = Redblackmap.find (conj_dict, boolSyntax.mk_eq (q, p))
              (* ~disjunction |- q <=> p *)
              val subst = [var_p |-> p, var_q |-> q]
              val th1 = Thm.MP (Thm.INST subst NEG_IFF_1_2) th
            in
              Redblackmap.insert (dict, Thm.concl th1, th1)
            end
            handle Redblackmap.NotFound => dict
                 | Feedback.HOL_ERR _ => dict
          end
          handle Redblackmap.NotFound =>
            (* p <=> ~q is not a conjunction in 'l', so we skip
               deriving it; but we possibly still need to derive
               q <=> p *)
            let
              val q = boolSyntax.dest_neg q  (* may fail *)
              val _ = Redblackmap.find (conj_dict, boolSyntax.mk_eq (q, p))
              (* ~disjunction |- q <=> p *)
              val subst = [var_p |-> p, var_q |-> q]
              val th1 = Thm.MP (Thm.INST subst NEG_IFF_1_2) th
            in
              Redblackmap.insert (dict, Thm.concl th1, th1)
            end
            handle Redblackmap.NotFound => dict
                 | Feedback.HOL_ERR _ => dict
        end
        handle Feedback.HOL_ERR _ =>  (* 't' is not an equivalence *)
          dict
      end  (* disjuncts *)
    val dict = disjuncts (Redblackmap.mkDict Term.compare) (Lib.I, disj)
    (* derive ``T`` (just in case ``T`` is a conjunct) *)
    val dict = Redblackmap.insert (dict, boolSyntax.T, boolTheory.TRUTH)
    (* proves a conjunction 'conj', provided each conjunct is proved
      in 'dict' *)
    fun prove_conj dict conj =
      Redblackmap.find (dict, conj)
      handle Redblackmap.NotFound =>
        let
          val (l, r) = boolSyntax.dest_conj conj
        in
          Thm.CONJ (prove_conj dict l) (prove_conj dict r)
        end
    val r_imp_l = Thm.DISCH r (prove_conj dict l)
    val l_imp_r = Thm.DISCH l (Thm.NOT_INTRO (Thm.DISCH disj F_th))
  in
    (* Drule.IMP_ANTISYM_RULE specializes its axiom twice, and the second
       SPEC rebuilds l as a tree.  law_specl inserts both sides by
       pointer. *)
    Thm.MP (Thm.MP (Library.law_specl imp_antisym_law [l, r]) l_imp_r)
      r_imp_l
  end

  (* returns |- ~MEM x [a; b; c] = x <> a /\ x <> b /\ x <> c; fails
     if not applied to a term of the form ``~MEM x [a; b; c]`` *)
  fun NOT_MEM_CONV tm =
  let
    val (x, list) = listSyntax.dest_mem (boolSyntax.dest_neg tm)
  in
    let
      val (h, t) = listSyntax.dest_cons list
      (* |- ~MEM x (h::t) = (x <> h) /\ ~MEM x t *)
      val th1 = Drule.ISPECL [x, h, t] NOT_MEM_CONS
      val (neq, notmem) = boolSyntax.dest_conj (boolSyntax.rhs
        (Thm.concl th1))
      (* |- ~MEM x t = rhs *)
      val th2 = NOT_MEM_CONV notmem
      (* |- (x <> h) /\ ~MEM x t = (x <> h) /\ rhs *)
      val th3 = Thm.AP_TERM (Term.mk_comb (boolSyntax.conjunction, neq)) th2
      (* |- ~MEM x (h::t) = (x <> h) /\ rhs *)
      val th4 = Thm.TRANS th1 th3
    in
      if Teq (boolSyntax.rhs (Thm.concl th2)) then
        Thm.TRANS th4 (Thm.SPEC neq AND_T)
      else
        th4
    end
    handle Feedback.HOL_ERR _ =>  (* 'list' is not a cons *)
      if listSyntax.is_nil list then
        (* |- ~MEM x [] = T *)
        Drule.ISPEC x NOT_MEM_NIL
      else
        raise ERR "NOT_MEM_CONV" ""
  end

  (* returns "|- ALL_DISTINCT [x; y; z] = (x <> y /\ x <> z) /\ y <>
     z" (note the parentheses); fails if not applied to a term of the
     form ``ALL_DISTINCT [x; y; z]`` *)
  fun ALL_DISTINCT_CONV tm =
  let
    val list = listSyntax.dest_all_distinct tm
  in
    let
      val (h, t) = listSyntax.dest_cons list
      (* |- ALL_DISTINCT (h::t) = ~MEM h t /\ ALL_DISTINCT t *)
      val th1 = Drule.ISPECL [h, t] ALL_DISTINCT_CONS
      val (notmem, alldistinct) = boolSyntax.dest_conj
        (boolSyntax.rhs (Thm.concl th1))
      (* |- ~MEM h t = something *)
      val th2 = NOT_MEM_CONV notmem
      val something = boolSyntax.rhs (Thm.concl th2)
      (* |- ALL_DISTINCT t = rhs *)
      val th3 = ALL_DISTINCT_CONV alldistinct
      val rhs = boolSyntax.rhs (Thm.concl th3)
      val var_names = ["p", "q", "r", "s"]
      val redexes = List.map (fn v => Term.mk_var (v, Type.bool)) var_names
      val residues = [notmem, something, alldistinct, rhs]
      val substs = List.map Lib.|-> (ListPair.zip (redexes, residues))
      val th4 = Thm.INST substs CONJ_CONG
      (* |- ~MEM h t /\ ALL_DISTINCT t = something /\ rhs *)
      val th5 = Thm.MP (Thm.MP th4 th2) th3
      (* |- ALL_DISTINCT (h::t) = something /\ rhs *)
      val th6 = Thm.TRANS th1 th5
    in
      if Teq rhs then Thm.TRANS th6 (Thm.SPEC something AND_T)
      else th6
    end
    handle Feedback.HOL_ERR _ =>  (* 'list' is not a cons *)
      (* |- ALL_DISTINCT [] = T *)
      Thm.INST_TYPE [Type.alpha |-> listSyntax.dest_nil list]
        ALL_DISTINCT_NIL
  end

  (* returns |- (x = y) = (y = x), provided ``y = x`` is LESS than ``x
     = y`` wrt. Term.compare; fails if applied to a term that is not
     an equation; may raise Conv.UNCHANGED *)
  fun REORIENT_SYM_CONV tm =
  let
    val tm' = boolSyntax.mk_eq (Lib.swap (boolSyntax.dest_eq tm))
  in
    if Term.compare (tm', tm) = LESS then
      Conv.SYM_CONV tm
    else
      raise Conv.UNCHANGED
  end

  (* returns |- ALL_DISTINCT ... /\ T = ... *)
  fun rewrite_all_distinct (l, r) =
  let
    fun ALL_DISTINCT_AND_T_CONV t =
      ALL_DISTINCT_CONV t
        handle Feedback.HOL_ERR _ =>
          let
            val all_distinct = Lib.fst (boolSyntax.dest_conj t)
            val all_distinct_th = ALL_DISTINCT_CONV all_distinct
          in
            Thm.TRANS (Thm.SPEC all_distinct AND_T) all_distinct_th
          end
    val REORIENT_CONV = Conv.ONCE_DEPTH_CONV REORIENT_SYM_CONV
    (* since ALL_DISTINCT may be present in both 'l' and 'r', we
       normalize both 'l' and 'r' *)
    val l_eq_l' = Conv.THENC (ALL_DISTINCT_AND_T_CONV, REORIENT_CONV) l
    val r_eq_r' = Conv.THENC (fn t => ALL_DISTINCT_AND_T_CONV t
      handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED, REORIENT_CONV) r
      handle Conv.UNCHANGED => Thm.REFL r
    (* get rid of parentheses *)
    val l'_eq_r' = Drule.CONJUNCTS_AC (boolSyntax.rhs (Thm.concl l_eq_l'),
      boolSyntax.rhs (Thm.concl r_eq_r'))
  in
    Thm.TRANS (Thm.TRANS l_eq_l' l'_eq_r') (Thm.SYM r_eq_r')
  end

  (* Returns a proof of `t` given a list of theorems as inputs. It relies on
     `metisLib.METIS_TAC` to find a proof. The returned theorem will have as
     hypotheses all the hypotheses of all the input theorems. *)
  fun metis_prove (thms, t) =
  let
    (* Gather all the hypotheses of all theorems together into a set of
       assumptions *)
    fun join_fn (thm, asm_set) = HOLset.union (asm_set, Thm.hypset thm)
    val asms = List.foldl join_fn Term.empty_tmset thms
  in
    Tactical.TAC_PROOF ((HOLset.listItems asms, t), metisLib.METIS_TAC thms)
  end

  val nnf_rewrites = [
    boolTheory.DE_MORGAN_THM,
    boolTheory.NOT_IMP,
    boolTheory.IMP_DISJ_THM,
    boolTheory.NOT_FORALL_THM,
    boolTheory.NOT_EXISTS_THM,
    boolTheory.NOT_CLAUSES,
    boolTheory.AND_CLAUSES,
    boolTheory.OR_CLAUSES,
    boolTheory.IMP_CLAUSES,
    boolTheory.EQ_CLAUSES
  ]

  fun nnf_structural_prove (thms, t) =
  let
    fun join_fn (thm, asm_set) = HOLset.union (asm_set, Thm.hypset thm)
    val asms = List.foldl join_fn Term.empty_tmset thms
    fun is_refl_eq thm =
      let val (l, r) = boolSyntax.dest_eq (Thm.concl thm)
      in l ~~ r end
      handle Feedback.HOL_ERR _ => false
    val rewrite_thms = List.filter (not o is_refl_eq) thms
    fun oriented_premise thm =
      if Thm.concl thm ~~ t then
        thm
      else
        let
          val (tl, tr) = boolSyntax.dest_eq t
          val (cl, cr) = boolSyntax.dest_eq (Thm.concl thm)
        in
          if tl ~~ cr andalso tr ~~ cl then Thm.SYM thm
          else raise ERR "nnf_structural_prove" "premise does not match"
        end
    fun reflexive_target () =
      let val (l, r) = boolSyntax.dest_eq t
      in Thm.ALPHA l r end
    (* Only premises that a rewrite of the target could use: one whose
       term, negated term or equation side occurs in it. *)
    fun relevant target thm =
      let
        val c = Thm.concl thm
        fun occurs tm = Lib.can (HolKernel.find_term (Term.aconv tm)) target
      in
        occurs c orelse
        (boolSyntax.is_neg c andalso occurs (boolSyntax.dest_neg c)) orelse
        (boolSyntax.is_eq c andalso
         (occurs (boolSyntax.lhs c) orelse occurs (boolSyntax.rhs c)))
      end
  in
    Lib.tryfind oriented_premise thms
    handle Feedback.HOL_ERR _ =>
    reflexive_target ()
    handle Feedback.HOL_ERR _ =>
    (* Rewriting with the premise equations can loop; past its size limit
       or budget this rung fails with a HOL_ERR and [nnf_prove] moves on to
       METIS. *)
    SmtResource.with_resource_step_time "Skeleton" "z3-nnf-taut"
      (fn target =>
        let
          val maximum = SmtResource.max_bitblast_term_nodes
          val _ = SmtResource.check_nodes "nnf_structural_prove"
            SmtResource.dag_nodes_up_to maximum target
        in
          Tactical.TAC_PROOF ((HOLset.listItems asms, target),
            Tactical.MAP_EVERY Tactic.MP_TAC
              (List.filter (relevant target) rewrite_thms) THEN
            PURE_REWRITE_TAC nnf_rewrites THEN tautLib.TAUT_TAC)
          handle Feedback.HOL_ERR _ =>
          Tactical.TAC_PROOF ((HOLset.listItems asms, target),
            PURE_REWRITE_TAC (rewrite_thms @ nnf_rewrites) THEN
            bossLib.SIMP_TAC bossLib.bool_ss
              (rewrite_thms @ nnf_rewrites) THEN
            tautLib.TAUT_TAC)
        end) t
  end

  fun nnf_prove (thms, t) =
    SmtResource.or_else
      (fn () => profile "nnf[structural]" nnf_structural_prove (thms, t))
      (fn () => profile "nnf[metis-fallback]" metis_prove (thms, t))

  (***************************************************************************)
  (* implementation of Z3's inference rules                                  *)
  (***************************************************************************)

  (* The Z3 documentation is rather outdated (as of version 2.11) and
     imprecise with respect to the semantics of Z3's inference rules.
     Ultimately, the most reliable way to determine the semantics is
     by observation: I applied Z3 to a large collection of SMT-LIB
     benchmarks, and from the resulting proofs I inferred what each
     inference rule does.  Therefore the implementation below may not
     cover rare corner cases that were not exercised by any benchmark
     in the collection. *)

  fun z3_and_elim (state, thm, t) =
    (state, Library.conj_elim (thm, t))

  (* SMT's n-ary [distinct] and width-annotated word literals can parse
     back with different HOL wrappers. These Boolean unit laws normalize
     the shape of the assertions stored in the projection table. *)
  val assertion_unit_rewrites =
    List.take (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.AND_CLAUSES), 2) @
    List.take (List.drop
      (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.OR_CLAUSES), 2), 2) @
    [Thm.CONJUNCT1 (Drule.SPEC_ALL boolTheory.IMP_CLAUSES)]

  fun assertion_word_literal_conv target =
    if wordsSyntax.is_w2w target andalso
       wordsSyntax.is_n2w (Lib.snd (Term.dest_comb target)) then
      wordsLib.WORD_EVAL_CONV target
    else raise ERR "assertion_word_literal_conv" "not a literal word cast"

  (* Z3 echoes an indexed character as a one-character string literal. *)
  val assertion_char_head = Term.prim_mk_const
    {Thy = "smtstring", Name = "smtstr_char"}
  val assertion_char_rewrite = Conv.REWR_CONV smtstringTheory.smtstr_char_def
  fun assertion_char_literal_conv target =
    if Term.is_comb target andalso
       Term.same_const (Term.rator target) assertion_char_head andalso
       numSyntax.is_numeral (Term.rand target) then
      assertion_char_rewrite target
    else raise ERR "assertion_char_literal_conv" "not a character literal"

  (* The Z3 set encoding writes membership as select and INSERT and DELETE
     as stores, which parse back as application and update.  Always toward
     that form: the reverse direction would match any Boolean
     application. *)
  val assertion_set_rewrites =
    [pred_setTheory.SPECIFICATION, HolSmtTheory.z3_set_insert_update,
     HolSmtTheory.z3_set_delete_update]

  (* A goal can write seq.at and seq.extract over a list as the HolSmt
     constants or as their unfolded definitions, which translate alike;
     Z3's echo parses back as the constants.  Unfold both. *)
  val assertion_sequence_rewrites =
    [HolSmtTheory.smt_seq_at_def, HolSmtTheory.smt_seq_extract_def]

  (* The emitter may wrap an Int-valued num at an opaque num use. *)
  val assertion_number_rewrites =
    [integerTheory.NUM_OF_INT, HolSmtTheory.z3_num_abs]

  fun expands_stores mode = mode = Store orelse mode = CountArraysWithStore

  (* Extensionality removes the arguments of a pointwise combinator law.
     Keeping this closed form also covers an unapplied combinator. *)
  fun combinator_abstraction law =
    let
      val theorem = Drule.SPEC_ALL law
      val (_, arguments) = boolSyntax.strip_comb
        (boolSyntax.lhs (Thm.concl theorem))
      fun abstract (variable, proof) =
        let
          val lifted = Thm.ABS variable proof
          val eta = Drule.ETA_CONV (boolSyntax.lhs (Thm.concl lifted))
        in Thm.TRANS (Thm.SYM eta) lifted end
    in List.foldr abstract theorem arguments end

  val assertion_combinators =
    [(combinSyntax.K_tm, 2, Conv.REWR_CONV combinTheory.K_THM,
      Conv.REWR_CONV combinTheory.K_DEF),
     (combinSyntax.o_tm, 3, Conv.REWR_CONV combinTheory.o_THM,
      Conv.REWR_CONV (combinator_abstraction combinTheory.o_THM))]
  val assertion_store = (combinSyntax.update_tm, 4,
    Conv.REWR_CONV combinTheory.APPLY_UPDATE_THM,
    Conv.REWR_CONV (combinator_abstraction combinTheory.APPLY_UPDATE_THM))
  val assertion_bag_insert = Conv.REWR_CONV HolSmtTheory.z3_bag_count_insert

  fun new_assertion_encoding_conv mode =
    let
      val count_arrays = mode = CountArrays orelse mode = CountArraysWithStore
      val count_rewrites = if count_arrays
        then SmtBagProve.count_array_rewrites () else []
      val operators = if expands_stores mode
        then assertion_store :: assertion_combinators
        else assertion_combinators
      val numeric_rewrites =
        [integerTheory.Num_EQ_ABS, Conv.GSYM integerTheory.INT_ABS]
      (* Apply a compact law when its prefix is saturated. Below its arity,
         expand the combinator, then let checked beta consume operands. *)
      fun lift theorem arguments =
        List.foldl (fn (argument, theorem) => Thm.AP_THM theorem argument)
          theorem arguments
      fun prefix head arguments rank convert =
        lift (convert (Term.list_mk_comb (head, List.take (arguments, rank))))
          (List.drop (arguments, rank))
      fun combinator tm =
        let val (head, arguments) = boolSyntax.strip_comb tm in
          case List.find (fn (operator, _, _, _) =>
              Term.same_const head operator) operators of
            SOME (_, rank, applied, bare) =>
              if List.length arguments >= rank then
                SOME (prefix head arguments rank applied)
              else SOME (lift (bare head) arguments)
          | NONE => NONE
        end
      val conditional = Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
        [boolTheory.COND_CLAUSES]
      (* Consume the applied lambda prefix with the kernel's lazy beta
         rule to keep shared arguments intact. Admit any remaining
         abstraction when the shared walk visits its body. *)
      fun beta_prefix theorem [] = theorem
        | beta_prefix theorem (argument :: rest) =
            if Term.is_abs (boolSyntax.rhs (Thm.concl theorem)) then
              beta_prefix (Thm.Beta (Thm.AP_THM theorem argument)) rest
            else lift theorem (argument :: rest)
      fun application tm =
        case boolSyntax.strip_comb tm of
          (head, first :: rest) =>
            if Term.is_abs head then
              let val redex = Term.mk_comb (head, first) in
                if List.null rest then Thm.BETA_CONV redex
                else beta_prefix (Thm.Beta (Thm.REFL redex)) rest
              end
            else if Term.same_const head boolSyntax.conditional andalso
                    (Teq first orelse Feq first) andalso List.length rest >= 2
            then prefix head (first :: rest) 3 conditional
            else if count_arrays andalso
                    Term.same_const head bagSyntax.BAG_UNION_tm andalso
                    not (List.null rest) then
              prefix head (first :: rest) 2
                (Conv.REWR_CONV bagTheory.BAG_UNION)
            else raise ERR "assertion_application" "no application to unfold"
        | _ => raise ERR "assertion_application" "no application to unfold"
      fun split_cons tm =
        if listSyntax.is_cons tm andalso
           not (listSyntax.is_nil (#2 (listSyntax.dest_cons tm))) then
          SmtLib.seq_cons_append_conv tm
        else raise ERR "assertion_cons" "not a sequence cons"
      val rewrite_root = Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
        (wordsTheory.w2w_id :: listTheory.APPEND_NIL :: AND_IMP_INTRO_SYM ::
         assertion_unit_rewrites @ assertion_set_rewrites @
         assertion_sequence_rewrites @ assertion_number_rewrites @
         numeric_rewrites @ count_rewrites @
         [boolTheory.REFL_CLAUSE, boolTheory.COND_CLAUSES])
      fun bag_insert tm =
        if count_arrays andalso intSyntax.is_injected tm then
          assertion_bag_insert tm
        else raise ERR "assertion_bag_insert" "not a bag count injection"
      val at_root = Conv.FIRST_CONV
        [bag_insert, application, split_cons, ALL_DISTINCT_CONV,
         assertion_word_literal_conv, assertion_char_literal_conv,
         rewrite_root]
      val descend = ref (Lib.K NONE : Term.term -> Thm.thm option)
      fun revisit descend step =
        let val next = boolSyntax.rhs (Thm.concl step) in
          case descend next of NONE => step
                             | SOME theorem => Thm.TRANS step theorem
        end
      fun root_rewrite tm =
        SOME (at_root tm)
        handle Feedback.HOL_ERR _ => NONE
             | Conv.UNCHANGED => NONE
      (* A resource failure during the recursive revisit must escape to
         the retry boundary before the shared walk can memoize this node. *)
      fun reduce tm =
        case root_rewrite tm of
          NONE => NONE
        | SOME step =>
            if Term.aconv tm (boolSyntax.rhs (Thm.concl step)) then NONE
            else SOME (revisit (!descend) step)
      fun whole visit tm =
        let
          val before_children =
            if listSyntax.is_all_distinct tm then
              Lib.total ALL_DISTINCT_CONV tm
            else if count_arrays andalso intSyntax.is_injected tm then
              Lib.total assertion_bag_insert tm
            else if Term.is_var tm orelse Term.is_abs tm then NONE
            else combinator tm
        in
          case before_children of
            SOME step => SOME (SOME (revisit visit step))
          | NONE =>
              if Term.is_abs tm then
                let
                  val (var, body) = SmtResource.term_binder_under false tm
                  val children = Option.map (Thm.ABS var) (visit body)
                  val next = case children of NONE => tm
                    | SOME theorem => boolSyntax.rhs (Thm.concl theorem)
                in
                  SOME (case Lib.total Drule.ETA_CONV next of
                    NONE => children
                  | SOME step => SOME (case children of NONE => step
                                       | SOME thm => Thm.TRANS thm step))
                end
              else if Term.is_const tm then SOME (reduce tm) else NONE
        end
      val rewrite = SmtReplayCanon.shared_rewriter (Lib.K Lib.I)
        {whole = whole, node = reduce}
      val () = descend := rewrite
    in
      fn tm =>
        let
          val lexical = Library.lexical_let_conv tm
          val theorem = case rewrite (boolSyntax.rhs (Thm.concl lexical)) of
              NONE => lexical
            | SOME equation => Thm.TRANS lexical equation
        in
          if count_arrays then Thm.TRANS theorem
            (SmtReplayCanon.z3_primary_rewrite_canon_conv
              (boolSyntax.rhs (Thm.concl theorem)))
          else theorem
        end
    end

  fun z3_asserted (state : state, t) =
  let
    val allowed = #allowed_asserted_hyps state
    fun reject () =
      raise ERR "z3_asserted"
        (asserted_membership_diagnostic ^
         ": proof asserted a term outside {~goal} U assumptions; term=" ^
         Library.term_to_string t)
    fun prove_echo () =
      let
        val assertions = Susp.delay (fn () => HOLset.listItems allowed)
        fun has_update term =
          SmtResource.contains (Term.same_const combinSyntax.update_tm) term
        fun projections mode =
          let
            val cache = #assertion_projections state
            val (convert, sources) =
              case List.find (fn (enabled, _) => enabled = mode) (!cache) of
                SOME (_, projection) => projection
              | NONE =>
                  let
                    val convert = new_assertion_encoding_conv mode
                    val seen = SmtReplayCanon.new_pointer_table ()
                    fun index (theorem, sources) =
                      let val conclusion = Thm.concl theorem in
                        if not (SmtPointerTable.mark seen conclusion)
                        then sources
                        else if boolSyntax.is_conj conclusion then
                          let val (left, right) = Drule.CONJ_PAIR theorem
                          in index (right, index (left, sources)) end
                        else Termtab.default (conclusion, theorem) sources
                      end
                    fun add (source, sources) =
                      if expands_stores mode andalso not (has_update source)
                      then sources
                      else index (Thm.EQ_MP (convert source)
                        (Thm.ASSUME source), sources)
                    val sources = List.foldl add Termtab.empty
                      (Susp.force assertions)
                  in cache := (mode, (convert, sources)) :: !cache;
                     (convert, sources)
                  end
          in (convert, sources) end
        fun regroup mode =
          let
            val ordinary = case mode of
                Store => Surface
              | CountArraysWithStore => CountArrays
              | _ => mode
            val (normalize, unrestricted) = projections ordinary
            val conversion = normalize t
            val (expand, guarded) = projections mode
            val computed = SmtReplayCanon.new_pointer_table ()
            val expanded = SmtReplayCanon.new_pointer_table ()
            fun decline () = raise ERR "z3_asserted" "no assertion projection"
            fun conjuncts derive target =
              case Lib.total boolSyntax.dest_conj target of
                SOME (left, right) => Thm.CONJ (derive left) (derive right)
              | NONE => decline ()
            fun derive_store target = SmtPointerTable.memo expanded target
              (fn () => case Termtab.lookup guarded target of
                  SOME theorem => theorem
                | NONE => conjuncts derive_store target)
            (* Once a target fragment changes by a store law, all its
               projections must come from inputs that contain UPDATE.
               The ordinary table can still supply unchanged conjuncts. *)
            fun derive target = SmtPointerTable.memo computed target (fn () =>
              case Termtab.lookup unrestricted target of
                SOME theorem => theorem
              | NONE =>
                  if Teq target then boolTheory.TRUTH
                  else conjuncts derive target
                    handle Feedback.HOL_ERR _ =>
                      if expands_stores mode then
                        let val theorem = expand target in
                          Thm.EQ_MP (Thm.SYM theorem)
                            (derive_store (boolSyntax.rhs (Thm.concl theorem)))
                        end
                      else decline ())
          in
            Thm.EQ_MP (Thm.SYM conversion)
              (derive (boolSyntax.rhs (Thm.concl conversion)))
          end
        fun prove_consequence () =
          profile "asserted(step)" (SmtStepProve.prove
            (List.map Thm.ASSUME (Susp.force assertions))) t
          handle Feedback.HOL_ERR _ => reject ()
        fun count_arrays () =
          if List.exists SmtBagProve.has_native_bag_encoding
              (Susp.force assertions) then
            (regroup CountArrays handle Feedback.HOL_ERR _ =>
               if has_update t then
                 (regroup CountArraysWithStore
                  handle Feedback.HOL_ERR _ => prove_consequence ())
               else prove_consequence ())
          else prove_consequence ()
      in
        regroup Surface handle Feedback.HOL_ERR _ =>
          if has_update t then
            (regroup Store handle Feedback.HOL_ERR _ => count_arrays ())
          else count_arrays ()
      end
    (* Only the original inputs can remain as hypotheses. An echo can
       regroup conjunctions or follow by a checked proof from those inputs. *)
    val theorem =
      if HOLset.member (allowed, t) then Thm.ASSUME t
      else prove_echo ()
    val state = List.foldl
      (fn (hypothesis, state) => state_assert state hypothesis)
      state (Thm.hyp theorem)
  in
    (state, theorem)
  end

  fun z3_commutativity (state, t) =
  let
    val (x, y) = boolSyntax.dest_eq (boolSyntax.lhs t)
    val schema = Drule.SPEC_ALL boolTheory.EQ_SYM_EQ
    val instance = Drule.INST_TY_TERM
      (Term.match_term (boolSyntax.lhs (Thm.concl schema))
        (boolSyntax.mk_eq (x,y))) schema
  in
    (state, SmtSkeletonProve.exact_conclusion t instance)
  end
  handle Feedback.HOL_ERR _ => (state, SmtStepProve.prove [] t)

  (* Instances of Tseitin-style propositional tautologies:
     (or (not (and p q)) p)
     (or (not (and p q)) q)
     (or (and p q) (not p) (not q))
     (or (not (or p q)) p q)
     (or (or p q) (not p))
     (or (or p q) (not q))
     (or (not (iff p q)) (not p) q)
     (or (not (iff p q)) p (not q))
     (or (iff p q) (not p) (not q))
     (or (iff p q) p q)
     (or (not (ite a b c)) (not a) b)
     (or (not (ite a b c)) a c)
     (or (ite a b c) (not a) (not b))
     (or (ite a b c) a (not c))
     (or (not (not a)) (not a))
     (or (not a) a)

     Also
     (or p (= x (ite p y x)))

     Also
     ~ALL_DISTINCT [x; y; z] \/ (x <> y /\ x <> z /\ y <> z)
     ~(ALL_DISTINCT [x; y; z] /\ T) \/ (x <> y /\ x <> z /\ y <> z)

     There is a complication: 't' may contain arbitarily many
     irrelevant (nested) conjuncts/disjuncts, i.e.,
     conjunction/disjunction in the above tautologies can be of
     arbitrary arity.

     For the most part, 'z3_def_axiom' could be implemented by a
     single call to TAUT_PROVE.  The (partly less general)
     implementation below, however, is considerably faster.
  *)
  fun def_axiom_skeleton_context (state : state) =
    case !(#def_skeleton_context state) of SOME context => context
    | NONE =>
        (* Four admitted skeleton DAGs of optional source metadata. Exhaustion
           keeps the original semantic frontier and local proof indexes. *)
        let val context = SmtSkeletonProve.new_context_with_index_limit
              (4 * SmtResource.max_skeleton_replay_dag_nodes) []
        in #def_skeleton_context state := SOME context;context end
  val def_axiom_skeleton_owners = Redblackmap.mkDict Term.compare

  type def_axiom_signature =
    {epochs : int * int, types : int KernelSig.symboltable,
     terms : Type_dtype.holty KernelSig.symboltable}

  fun def_axiom_signature () : def_axiom_signature =
    let val context = Context.live () in
      {epochs = (Type.type_epoch (), Term.term_epoch ()),
       types = Context.typesig context, terms = Context.termsig context}
    end

  fun same_def_axiom_signature
      (left : def_axiom_signature, right : def_axiom_signature) =
    #epochs left = #epochs right andalso
    Portable.pointer_eq (#types left, #types right) andalso
    Portable.pointer_eq (#terms left, #terms right)

  type def_axiom_cache_state =
    {limit : int,
     signature_witness : def_axiom_signature ref,
     entries : (term, Thm.thm) Redblackmap.dict ref,
     lookups : int ref,
     hits : int ref,
     misses : int ref,
     inserts : int ref,
     capacity_refusals : int ref,
     failures : int ref,
     skeleton_attempts : int ref,
     cardinality : int ref,
     peak_cardinality : int ref}

  val max_def_axiom_cache_entries = 2048
  val current_def_axiom_cache =
    ThreadCell.new (fn () => (NONE : def_axiom_cache_state option))
  val def_axiom_cache_boundary_depth = ThreadCell.new (fn () => 0)
  fun new_def_axiom_cache limit : def_axiom_cache_state =
    {limit = Int.max (0, limit),
     signature_witness = ref (def_axiom_signature ()),
     entries = ref (Redblackmap.mkDict Term.compare),
     lookups = ref 0,
     hits = ref 0,
     misses = ref 0,
     inserts = ref 0,
     capacity_refusals = ref 0,
     failures = ref 0,
     skeleton_attempts = ref 0,
     cardinality = ref 0,
     peak_cardinality = ref 0}

  (* Nested replay boundaries deliberately share successful work. A dynamic
     boundary is not, however, a declaration lifetime: Term.compare alone
     cannot authorize reuse after either kernel signature changes. Table
     pointers also catch snapshot restores with unchanged retirement epochs.
     Drop old keys before comparing them, keeping cumulative statistics. *)
  fun fence_def_axiom_cache (cache : def_axiom_cache_state) =
    let val current = def_axiom_signature () in
      if same_def_axiom_signature (!(#signature_witness cache), current)
      then () else
        (#entries cache := Redblackmap.mkDict Term.compare;
         #cardinality cache := 0;
         #signature_witness cache := current)
    end

  fun live_def_axiom_cache () =
    if Library.no_fastpath () then NONE
    else case !(current_def_axiom_cache ()) of
      NONE => NONE
    | SOME cache => (fence_def_axiom_cache cache; SOME cache)

  fun with_def_axiom_cache_boundary_for limit replay input =
    if !(def_axiom_cache_boundary_depth ()) > 0 then
      (ignore (live_def_axiom_cache ()); replay input)
    else
      let
        val enabled = not (Library.no_fastpath ())
        val fresh =
          if enabled then SOME (new_def_axiom_cache limit) else NONE
        val _ = current_def_axiom_cache () := fresh
        val _ = def_axiom_cache_boundary_depth () := 1
        fun clear () =
          (current_def_axiom_cache () := NONE;
           def_axiom_cache_boundary_depth () := 0)
        val outcome = Exn.capture replay input
      in
        case outcome of
          Exn.Res result => (clear (); result)
        | Exn.Exn replay_exn =>
            SmtResource.resolve_diagnostic_exception replay_exn clear
              (fn original => raise original)
      end

  fun with_def_axiom_cache_boundary replay input =
    with_def_axiom_cache_boundary_for max_def_axiom_cache_entries
      replay input

  (* Term.compare keys equate exactly the alpha-equivalent targets; the
     kernel transport returns the current target occurrence itself. *)
  fun probe_def_axiom_cache target =
    case live_def_axiom_cache () of
      NONE => NONE
    | SOME cache =>
        let
          val _ = #lookups cache := !(#lookups cache) + 1
        in
          case Redblackmap.peek (!(#entries cache), target) of
            SOME theorem =>
              (#hits cache := !(#hits cache) + 1;
               SOME (Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target)
                 theorem))
          | NONE => (#misses cache := !(#misses cache) + 1; NONE)
        end

  fun insert_def_axiom_cache target theorem =
    case live_def_axiom_cache () of
      NONE => ()
    | SOME cache =>
        let
          val cardinality = !(#cardinality cache)
          val entries = #entries cache
          val replacing = Option.isSome
            (Redblackmap.peek (!entries, target))
        in
          (* A miss still runs the complete worker for a stale input, but
             its result must not become a stale hit on the next request. *)
          if not (SmtReplayAttempt.new_live_check () target) then ()
          else if cardinality >= #limit cache andalso not replacing then
            #capacity_refusals cache := !(#capacity_refusals cache) + 1
          else
            let
              val next = cardinality + (if replacing then 0 else 1)
            in
              entries := Redblackmap.insert
                (!entries, target, theorem);
              #inserts cache := !(#inserts cache) + 1;
              #cardinality cache := next;
              #peak_cardinality cache :=
                Int.max (!(#peak_cardinality cache), next)
            end
        end

  fun note_def_axiom_skeleton_attempt () =
    case live_def_axiom_cache () of
      NONE => ()
    | SOME cache => #skeleton_attempts cache :=
        !(#skeleton_attempts cache) + 1

  val replay_completed_steps = ThreadCell.new (fn () => 0)

  fun trace_proof_step id rule status =
    if (!(replay_completed_steps ()) < 20 orelse
        !(replay_completed_steps ()) >= 350 andalso
        !(replay_completed_steps ()) < 700) andalso
       OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
      (Feedback.HOL_MESG
        ("Z3 replay step: id=" ^ Int.toString id ^
         " rule=" ^ rule ^ " status=" ^ status ^
         " completed=" ^ Int.toString (!(replay_completed_steps ())));
       TextIO.flushOut TextIO.stdOut)
    else ()

  fun admitted_def_axiom_measure measure target =
    (SmtResource.check_nodes "admitted_def_axiom_measure"
       SmtResource.dag_nodes_up_to SmtResource.max_skeleton_replay_dag_nodes
       target;
     measure target)

  (* Initial limits for the checked schematic Boolean clause routes. *)
  val max_def_axiom_boolean_spine_nodes = 512
  val max_def_axiom_boolean_comparisons = 4096
  val max_def_axiom_atom_compare_nodes = 256
  val max_def_axiom_atom_compare_work = 131072

  fun def_axiom_clause_frontier keep_negated_disjunctions (state : state)
      limit =
    let
      val prove = if Library.no_fastpath () then
        if keep_negated_disjunctions then
          SmtSkeletonProve.clause_frontier_prove
        else SmtSkeletonProve.clause_frontier_prove_initial
      else
        (if keep_negated_disjunctions then
           SmtSkeletonProve.clause_frontier_prove_indexed
         else SmtSkeletonProve.clause_frontier_prove_indexed_initial)
          (#frontier_context state) (def_axiom_skeleton_context state)
    in prove (SmtResource.scaled limit) end

  datatype def_axiom_disjunction_step =
      DefAxiomDisjunctionLeft of term
    | DefAxiomDisjunctionRight of term

  datatype def_axiom_conjunction_shape =
      DefAxiomConjunctionLeaf
    | DefAxiomConjunctionNode of
        def_axiom_conjunction_shape * def_axiom_conjunction_shape

  datatype def_axiom_disjunction_shape =
      DefAxiomDisjunctionLeaf of int
    | DefAxiomDisjunctionNode of
        def_axiom_disjunction_shape * def_axiom_disjunction_shape

  datatype def_axiom_conjunction_step =
      DefAxiomConjunctionLeft of term
    | DefAxiomConjunctionRight of term

  exception DEF_AXIOM_DECLINE of string * string
  exception DEF_AXIOM_STRUCTURAL_UNEXPECTED of exn

  fun bounded_def_axiom_work counter maximum kind =
    (counter := !counter + 1;
     if SmtResource.exceeds maximum (!counter) then
       raise DEF_AXIOM_DECLINE ("def_axiom_boolean_spine",
         kind ^ " exceeds its structural bound")
     else ())

  fun def_axiom_conjunction counter target =
    let
      fun visit current leaves =
        (bounded_def_axiom_work counter
           max_def_axiom_boolean_spine_nodes "conjunction spine";
         if boolSyntax.is_conj current then
           let
             val (left, right) = boolSyntax.dest_conj current
             val (left_shape, leaves) = visit left leaves
             val (right_shape, leaves) = visit right leaves
           in (DefAxiomConjunctionNode (left_shape, right_shape), leaves) end
         else (DefAxiomConjunctionLeaf, current :: leaves))
      val (shape, leaves) = visit target []
    in (shape, List.rev leaves) end

  fun def_axiom_decline function message =
    raise DEF_AXIOM_DECLINE (function, message)

  fun try_def_axiom_candidates prove [] =
        def_axiom_decline "def_axiom_conjunction_clause"
          "no conjunction candidate has all complementary disjuncts"
    | try_def_axiom_candidates prove (candidate :: rest) =
        prove candidate
        handle decline as DEF_AXIOM_DECLINE (function, _) =>
          if function = "def_axiom_conjunction_clause" then
            try_def_axiom_candidates prove rest
          else raise decline

  fun def_axiom_conjunction_member same_term target =
    let
      val _ = boolSyntax.is_disj target orelse
        def_axiom_decline "def_axiom_conjunction_member"
          "target is not a disjunction"
      val (left, right) = boolSyntax.dest_disj target
      val _ = boolSyntax.is_neg left orelse
        def_axiom_decline "def_axiom_conjunction_member"
          "left disjunct is not negated"
      val conjunction = boolSyntax.dest_neg left
      val spine_nodes = ref 0
      fun visit current theorem =
        (bounded_def_axiom_work spine_nodes
           max_def_axiom_boolean_spine_nodes "Boolean spine";
         if same_term (current, right) then SOME theorem
         else
           if boolSyntax.is_conj current then
             let val (left, right) = boolSyntax.dest_conj current
             in
               (case visit left (Thm.CONJUNCT1 theorem) of
                  SOME result => SOME result
                | NONE => visit right (Thm.CONJUNCT2 theorem))
             end
           else NONE)
      val member =
        case visit conjunction (Thm.ASSUME conjunction) of
          SOME theorem => theorem
        | NONE => def_axiom_decline "def_axiom_conjunction_member"
            "right disjunct is not a bounded conjunction member"
    in
      Drule.IMP_ELIM (Thm.DISCH conjunction member)
    end

  fun def_axiom_conjunction_clause same_term target =
    let
      val disjunction_nodes = ref 0
      val conjunction_nodes = ref 0

      fun disjuncts path current result =
        (bounded_def_axiom_work disjunction_nodes
           max_def_axiom_boolean_spine_nodes "disjunction spine";
         if boolSyntax.is_disj current then
           let val (left, right) = boolSyntax.dest_disj current
           in
             disjuncts (DefAxiomDisjunctionLeft right :: path) left
               (disjuncts
                 (DefAxiomDisjunctionRight left :: path) right result)
           end
         else (current, path) :: result)

      fun lift_disjunction (step, theorem) =
        case step of
          DefAxiomDisjunctionLeft right => Thm.DISJ1 theorem right
        | DefAxiomDisjunctionRight left => Thm.DISJ2 left theorem

      fun introduce_disjunction path theorem =
        List.foldl lift_disjunction theorem path

      fun make_conjunction shape theorems =
        case (shape, theorems) of
          (DefAxiomConjunctionLeaf, theorem :: rest) => (theorem, rest)
        | (DefAxiomConjunctionNode (left, right), _) =>
            let
              val (left_theorem, rest) = make_conjunction left theorems
              val (right_theorem, rest) = make_conjunction right rest
            in
              (Thm.CONJ left_theorem right_theorem, rest)
            end
        | _ => raise ERR "def_axiom_conjunction_clause"
            "conjunction theorem list has the wrong length"

      fun complement literal candidate =
        if boolSyntax.is_neg literal then
          same_term (boolSyntax.dest_neg literal, candidate)
        else if boolSyntax.is_neg candidate then
          same_term (literal, boolSyntax.dest_neg candidate)
        else false

      val target_disjuncts = disjuncts [] target []

      fun prove_candidate (candidate, candidate_path) =
        let
          val (shape, leaves) =
            def_axiom_conjunction conjunction_nodes candidate
          fun complement_for literal =
            case List.find
                (fn (disjunct, _) => complement literal disjunct)
                target_disjuncts of
              SOME result => result
            | NONE => def_axiom_decline "def_axiom_conjunction_clause"
                "a conjunction leaf has no complementary disjunct"
          val leaves_and_complements =
            List.map (fn leaf => (leaf, complement_for leaf)) leaves

          fun finish assumptions =
            let
              val (theorem, rest) =
                make_conjunction shape (List.rev assumptions)
              val _ = List.null rest orelse
                raise ERR "def_axiom_conjunction_clause"
                  "unused conjunction leaf theorem"
            in
              introduce_disjunction candidate_path theorem
            end

          fun cases [] assumptions = finish assumptions
            | cases ((literal, (opposite, opposite_path)) :: rest)
                assumptions =
                (if boolSyntax.is_neg literal then
                   let val atom = boolSyntax.dest_neg literal
                   in
                     Thm.DISJ_CASES (Thm.SPEC atom boolTheory.EXCLUDED_MIDDLE)
                       (introduce_disjunction opposite_path
                         (Thm.ASSUME opposite))
                       (cases rest (Thm.ASSUME literal :: assumptions))
                   end
                 else
                     Thm.DISJ_CASES
                       (Thm.SPEC literal boolTheory.EXCLUDED_MIDDLE)
                       (cases rest (Thm.ASSUME literal :: assumptions))
                       (introduce_disjunction opposite_path
                         (Thm.ASSUME opposite)))
        in
          cases leaves_and_complements []
        end

    in
      try_def_axiom_candidates prove_candidate
        (List.filter (boolSyntax.is_conj o Lib.fst) target_disjuncts)
    end

  fun def_axiom_member_schema target =
    let
      val atom_limit = SmtResource.scaled max_def_axiom_atom_compare_nodes
      val overflow = SmtResource.exceeds_effective atom_limit
      val _ = boolSyntax.is_disj target orelse
        def_axiom_decline "def_axiom_conjunction_member"
          "target is not a disjunction"
      val (left, right) = boolSyntax.dest_disj target
      val _ = boolSyntax.is_neg left orelse
        def_axiom_decline "def_axiom_conjunction_member"
          "left disjunct is not negated"
      val actual_conjunction = boolSyntax.dest_neg left
      val spine_nodes = ref 0
      val comparison_work = ref 0
      val member_variable = Term.genvar Type.bool
      val substitution = ref ([] : {redex : term, residue : term} list)

      fun add_work amount =
        (comparison_work := !comparison_work + amount;
         if SmtResource.exceeds max_def_axiom_atom_compare_work
             (!comparison_work) then
           def_axiom_decline "def_axiom_conjunction_member"
             "Boolean atom comparison work exceeds its structural bound"
         else ())

      fun same_member actual =
        if Portable.pointer_eq (actual, right) then true
        else
          let
            val actual_nodes = SmtResource.term_nodes_up_to
              atom_limit actual
            val right_nodes = SmtResource.term_nodes_up_to
              atom_limit right
            val _ = add_work (actual_nodes + right_nodes)
          in
            not (overflow actual_nodes) andalso
            not (overflow right_nodes) andalso
            Term.aconv actual right
          end

      fun opaque actual =
        let val variable = Term.genvar Type.bool
        in
          substitution := {redex = variable, residue = actual} ::
            !substitution;
          variable
        end

      fun search ([], []) = def_axiom_decline
            "def_axiom_conjunction_member"
            "right disjunct is not a bounded conjunction member"
        | search ([], back) = search (List.rev back, [])
        | search ((actual, path) :: front, back) =
            (bounded_def_axiom_work spine_nodes
               max_def_axiom_boolean_spine_nodes "conjunction spine";
             if same_member actual then (actual, path)
             else if boolSyntax.is_conj actual then
               let
                 val (left, right) = boolSyntax.dest_conj actual
               in
                 search (front,
                   (right, DefAxiomConjunctionRight left :: path) ::
                   (left, DefAxiomConjunctionLeft right :: path) :: back)
               end
             else search (front, back))

      fun rebuild (step, member) =
        case step of
          DefAxiomConjunctionLeft right =>
            boolSyntax.mk_conj (member, opaque right)
        | DefAxiomConjunctionRight left =>
            boolSyntax.mk_conj (opaque left, member)

      val (actual_member, path) = search ([(actual_conjunction, [])], [])
      val _ = substitution :=
        {redex = member_variable, residue = actual_member} :: !substitution
      val conjunction = List.foldl rebuild member_variable path
    in
      {schematic = boolSyntax.mk_disj
         (boolSyntax.mk_neg conjunction, member_variable),
       substitution = !substitution}
    end

  type def_axiom_schema_binding =
    {actual : term, schematic : term, tree_nodes : int}

  (* Build only the Boolean structure used by the clause derivation.  Each
     unrelated disjunct and conjunction leaf is an opaque schematic atom, so
     a large shared theory term is inspected only when it is a candidate for
     one of the complementary literals. *)
  fun def_axiom_clause_schema target =
    let
      val atom_limit = SmtResource.scaled max_def_axiom_atom_compare_nodes
      val overflow = SmtResource.exceeds_effective atom_limit
      val disjunction_nodes = ref 0
      val conjunction_nodes = ref 0
      val comparisons = ref 0
      val comparison_work = ref 0
      val next_id = ref 0

      fun add_work amount =
        (comparison_work := !comparison_work + amount;
         if SmtResource.exceeds max_def_axiom_atom_compare_work
             (!comparison_work) then
           def_axiom_decline "def_axiom_conjunction_clause"
             "Boolean atom comparison work exceeds its structural bound"
         else ())

      fun term_nodes actual = SmtResource.term_nodes_up_to
        atom_limit actual

      fun same_actual (left, left_nodes) (right, right_nodes) =
        (bounded_def_axiom_work comparisons
           max_def_axiom_boolean_comparisons "Boolean atom comparisons";
         if Portable.pointer_eq (left, right) then true
         else
           (add_work (left_nodes + right_nodes);
            not (overflow left_nodes) andalso
            not (overflow right_nodes) andalso
            Term.aconv left right))

      fun disjunction current entries =
        (bounded_def_axiom_work disjunction_nodes
           max_def_axiom_boolean_spine_nodes "disjunction spine";
         if boolSyntax.is_disj current then
           let
             val (left, right) = boolSyntax.dest_disj current
             val (left_shape, entries) = disjunction left entries
             val (right_shape, entries) = disjunction right entries
           in
             (DefAxiomDisjunctionNode (left_shape, right_shape), entries)
           end
         else
           let
             val id = !next_id
             val _ = next_id := id + 1
           in
             (DefAxiomDisjunctionLeaf id, (id, current) :: entries)
           end)

      fun make_conjunction shape terms =
        case (shape, terms) of
          (DefAxiomConjunctionLeaf, term :: rest) => (term, rest)
        | (DefAxiomConjunctionNode (left, right), _) =>
            let
              val (left_term, rest) = make_conjunction left terms
              val (right_term, rest) = make_conjunction right rest
            in
              (boolSyntax.mk_conj (left_term, right_term), rest)
            end
        | _ => def_axiom_decline "def_axiom_conjunction_clause"
            "conjunction schema list has the wrong length"

      fun literal actual =
        if boolSyntax.is_neg actual then
          (true, boolSyntax.dest_neg actual)
        else (false, actual)

      val (disjunction_shape, reversed_entries) = disjunction target []
      val entries = List.rev reversed_entries

      fun prove_candidate (candidate_id, candidate) =
        let
          val (candidate_shape, leaves) =
            def_axiom_conjunction conjunction_nodes candidate
          val replacements = Array.array (!next_id, NONE : term option)
          val bindings = ref ([] : def_axiom_schema_binding list)
          val substitution = ref
            ([] : {redex : term, residue : term} list)

          fun matching_binding actual actual_nodes
              ({actual = saved, tree_nodes, ...} :
               def_axiom_schema_binding) =
            same_actual (actual, actual_nodes) (saved, tree_nodes)

          fun variable_for actual =
            let val actual_nodes = term_nodes actual
            in
              case List.find (matching_binding actual actual_nodes)
                  (!bindings) of
                SOME {schematic, ...} => schematic
              | NONE =>
                  let
                    val schematic = Term.genvar Type.bool
                    val binding =
                      {actual = actual, schematic = schematic,
                       tree_nodes = actual_nodes}
                  in
                    bindings := binding :: !bindings;
                    substitution :=
                      {redex = schematic, residue = actual} :: !substitution;
                    schematic
                  end
            end

          fun find_opposite negated base base_nodes =
            case List.find
                (fn (_, disjunct) =>
                  let val (other_negated, other_base) = literal disjunct
                  in
                    negated <> other_negated andalso
                    same_actual (base, base_nodes)
                      (other_base, term_nodes other_base)
                  end) entries of
              SOME result => result
            | NONE => def_axiom_decline "def_axiom_conjunction_clause"
                "a conjunction leaf has no complementary disjunct"

          fun set_replacement id schematic =
            case Array.sub (replacements, id) of
              NONE => Array.update (replacements, id, SOME schematic)
            | SOME previous =>
                if Term.aconv previous schematic then ()
                else def_axiom_decline "def_axiom_conjunction_clause"
                  "one disjunct has inconsistent complementary literals"

          fun make_leaf actual =
            let
              val (negated, base) = literal actual
              val base_nodes = term_nodes base
              val variable = variable_for base
              val schematic =
                if negated then boolSyntax.mk_neg variable else variable
              val complement =
                if negated then variable else boolSyntax.mk_neg variable
              val (opposite_id, _) =
                find_opposite negated base base_nodes
              val _ = set_replacement opposite_id complement
            in
              schematic
            end

          val schematic_leaves = List.map make_leaf leaves
          val (schematic_candidate, rest) =
            make_conjunction candidate_shape schematic_leaves
          val _ = List.null rest orelse
            raise ERR "def_axiom_conjunction_clause"
              "unused conjunction schema leaf"
          val _ = set_replacement candidate_id schematic_candidate

          fun opaque actual =
            let val variable = Term.genvar Type.bool
            in
              substitution := {redex = variable, residue = actual} ::
                !substitution;
              variable
            end

          fun make_disjunction shape =
            case shape of
              DefAxiomDisjunctionLeaf id =>
                (case Array.sub (replacements, id) of
                   SOME schematic => schematic
                 | NONE => opaque (Lib.assoc id entries))
            | DefAxiomDisjunctionNode (left, right) =>
                boolSyntax.mk_disj
                  (make_disjunction left, make_disjunction right)
          val schematic = make_disjunction disjunction_shape
        in
          {schematic = schematic, substitution = !substitution}
        end

      val candidates = List.filter (boolSyntax.is_conj o Lib.snd) entries
    in
      try_def_axiom_candidates prove_candidate candidates
    end

  fun instantiate_def_axiom_schematic target substitution theorem =
    let
      val atom_limit = SmtResource.scaled max_def_axiom_atom_compare_nodes
      val overflow = SmtResource.exceeds_effective atom_limit
      val _ = List.null (Thm.hyp theorem) orelse
        raise ERR "instantiate_def_axiom_schematic"
          "schematic theorem has hypotheses"
      val _ = Library.check_oracle_tags "Z3_ProofReplay"
        "def-axiom-structural" theorem
      val instantiated = Thm.INST substitution theorem
      val spine_nodes = ref 0
      val alpha_work = ref 0
      fun add_alpha_work amount =
        (alpha_work := !alpha_work + amount;
         if SmtResource.exceeds max_def_axiom_atom_compare_work (!alpha_work)
         then raise SmtSkeletonProve.REANCHOR_LIMIT else ())
      fun small_alpha left right =
        let
          val left_nodes = SmtResource.term_nodes_up_to
            atom_limit left
          val right_nodes = SmtResource.term_nodes_up_to
            atom_limit right
          val _ = add_alpha_work (left_nodes + right_nodes)
        in
          if not (overflow left_nodes) andalso
             not (overflow right_nodes) then
            Thm.ALPHA left right
          else raise SmtSkeletonProve.REANCHOR_LIMIT
        end
      fun congruence left right child_theorems =
        let
          val theorem = SmtSkeletonProve.connective_congruence
            left child_theorems
        in
          Thm.TRANS (Thm.TRANS (Thm.REFL left) theorem) (Thm.REFL right)
        end
      fun visit left right =
        (bounded_def_axiom_work spine_nodes
           max_def_axiom_boolean_spine_nodes "Boolean transport spine";
         if Portable.pointer_eq (left, right) then Thm.REFL left
         else if boolSyntax.is_neg left andalso boolSyntax.is_neg right then
           congruence left right
             [visit (boolSyntax.dest_neg left) (boolSyntax.dest_neg right)]
         else if boolSyntax.is_conj left andalso
                 boolSyntax.is_conj right then
           let
             val (left1, left2) = boolSyntax.dest_conj left
             val (right1, right2) = boolSyntax.dest_conj right
           in
             congruence left right
               [visit left1 right1, visit left2 right2]
           end
         else if boolSyntax.is_disj left andalso
                 boolSyntax.is_disj right then
           let
             val (left1, left2) = boolSyntax.dest_disj left
             val (right1, right2) = boolSyntax.dest_disj right
           in
             congruence left right
               [visit left1 right1, visit left2 right2]
           end
         else small_alpha left right)
      val occurrence_equality = visit target (Thm.concl instantiated)
      val result = Thm.EQ_MP (Thm.SYM occurrence_equality) instantiated
      val _ = Portable.pointer_eq (Thm.concl result, target) orelse
        raise ERR "instantiate_def_axiom_schematic"
          "structural theorem lost the exact target occurrence"
    in
      result
    end

  fun def_axiom_skeleton_prove (state : state) target =
    SmtResource.with_resource_step_time
      "Skeleton" "z3-def-axiom"
      (fn target =>
        let
          fun trace_stage stage =
            if !(replay_completed_steps ()) < 20 andalso
               OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
              (Feedback.HOL_MESG ("Z3 def-axiom: " ^ stage);
               TextIO.flushOut TextIO.stdOut)
            else ()
          val _ = trace_stage "measure"
          val _ = admitted_def_axiom_measure (fn _ => ()) target
          fun skeleton_prove () =
            let
              val cached = probe_def_axiom_cache target
              fun prove () =
                let
                  val _ = note_def_axiom_skeleton_attempt ()
                  val signature_witness = def_axiom_signature ()
                in
                  case profile "def-axiom(1)(skeleton-worker)"
                      (fn () => SmtSkeletonProve.attempt_with_owners
                        (def_axiom_skeleton_context state)
                        def_axiom_skeleton_owners
                        (SmtSkeletonProve.term_measure target) target) () of
                    SmtSkeletonProve.Proved result =>
                      let
                        val theorem = #theorem result
                        (* A successful callback spanning retirement is not
                           reusable work in either declaration lifetime. *)
                        val _ = if same_def_axiom_signature
                            (signature_witness, def_axiom_signature ()) then
                          insert_def_axiom_cache target theorem
                        else ignore (live_def_axiom_cache ())
                      in
                        theorem
                      end
                  | SmtSkeletonProve.Declined =>
                      raise ERR "z3_def_axiom" "checked skeleton declined"
                end
            in
              case cached of
                SOME theorem => theorem
              | NONE => prove ()
            end
          fun is_structural_decline function =
            List.exists (fn name => function = name)
              ["def_axiom_boolean_spine",
               "def_axiom_conjunction_member",
               "def_axiom_conjunction_clause"]
          fun structural_fallback action fallback =
            action ()
            handle SmtSkeletonProve.REANCHOR_LIMIT => fallback ()
                 | DEF_AXIOM_DECLINE (function, message) =>
                     if is_structural_decline function then fallback ()
                     else raise DEF_AXIOM_DECLINE (function, message)
                 | Feedback.HOL_ERR holerr =>
                     if SmtResource.is_limit holerr then
                       raise Feedback.HOL_ERR holerr
                     else raise DEF_AXIOM_STRUCTURAL_UNEXPECTED
                       (Feedback.HOL_ERR holerr)
          fun structural_prove () =
            let
              fun skeleton () = profile "def-axiom(1d)(skeleton)"
                (fn () => (trace_stage "skeleton";
                  skeleton_prove ())) ()
              fun proforma () =
                SmtResource.or_else
                  (fn () =>
                    (trace_stage "proforma";
                     Library.require_fastpath "Z3 def-axiom proforma" target
                      (profile "def-axiom(1c)(proforma)"
                        (Z3_ProformaThms.prove
                          Z3_ProformaThms.def_axiom_thms)) target))
                  (fn () =>
                    (profile "def-axiom(1c2)(clause-frontier)"
                      (def_axiom_clause_frontier false state
                        max_def_axiom_boolean_spine_nodes) target
                     handle Feedback.HOL_ERR _ => skeleton ()))
              fun direct () =
                let
                  fun prove_schema profile_name schema theorem_prove =
                    profile profile_name
                      (fn target =>
                        let
                          val {schematic, substitution} = schema target
                          val comparisons = ref 0
                          fun same_schematic (left, right) =
                            (bounded_def_axiom_work comparisons
                               max_def_axiom_boolean_comparisons
                               "schematic Boolean comparisons";
                             Term.aconv left right)
                        in
                          instantiate_def_axiom_schematic target substitution
                            (theorem_prove same_schematic schematic)
                        end) target
                  fun conjunction_clause () = structural_fallback
                    (fn () => (trace_stage "conjunction-clause";
                      prove_schema
                      "def-axiom(1b)(conjunction-clause)"
                      def_axiom_clause_schema
                      def_axiom_conjunction_clause))
                    proforma
                in
                  structural_fallback
                    (fn () => (trace_stage "conjunction-member";
                      prove_schema
                      "def-axiom(1a)(conjunction-member)"
                      def_axiom_member_schema
                      def_axiom_conjunction_member))
                    conjunction_clause
                end
            in
              direct ()
            end
        in
          structural_prove ()
        end) target

  (* A clause can be false propositionally exactly when its literals
     impose consistent truth values on their atoms. In that case TAUT_PROVE
     would run SAT and construct a counterexample, only to discard it.
     Leave other Boolean shapes and unindexed terms to the usual prover. *)
  fun falsifiable_clause target =
    let
      val limit = SmtResource.max_skeleton_replay_dag_nodes
      val index = SmtSkeletonProve.new_cache_index limit
      val values = ref (Redblackmap.mkDict Int.compare)
      val remaining = ref limit
      fun assign value atom =
        case index atom of
          NONE => false
        | SOME key =>
            (case Redblackmap.peek (!values,key) of
               SOME previous => previous = value
             | NONE => (values := Redblackmap.insert (!values,key,value);
                        true))
      fun require value term =
        if !remaining = 0 then false
        else
          (remaining := !remaining - 1;
           case SmtSkeletonProve.skeleton_children term of
             NONE => not (boolSyntax.is_forall term) andalso assign value term
           | SOME [] => Term.aconv term boolSyntax.T = value
           | SOME [arg] => require (not value) arg
           | SOME [left,right] =>
               if not value andalso boolSyntax.is_imp term then
                 require true left andalso require false right
               else (if value then boolSyntax.is_conj term
                     else boolSyntax.is_disj term) andalso
                    require value left andalso require value right
           | _ => false)
    in require false target end

  (* TAUT_PROVE as one of several methods: past its size limit or budget it
     fails with a HOL_ERR. *)
  fun bounded_taut_prove case_id target =
    SmtResource.with_resource_step_time "Skeleton" case_id
      (fn target =>
        let
          val maximum = SmtResource.max_bitblast_term_nodes
          val _ = SmtResource.check_nodes "bounded_taut_prove"
            SmtResource.dag_nodes_up_to maximum target
        in
          if falsifiable_clause target then
            raise ERR "bounded_taut_prove" "not a propositional tautology"
          else tautLib.TAUT_PROVE target
        end) target

  (* Initial limits for word replay by conditional case splitting. *)
  val conditional_word_dag_budget = 128
  val conditional_word_width_budget = 8

  fun bounded_conditional_word_prove target =
    let
      val _ = SmtWordProve.has_word_atom target orelse
        raise ERR "bounded_conditional_word_prove"
          "goal is outside the finite-word fragment"
      val _ = not (has_arith_atom target) orelse
        raise ERR "bounded_conditional_word_prove"
          "mixed arithmetic/word goal is outside this fragment"
      val _ = #found (Library.term_contains_measure boolSyntax.is_cond target)
        orelse raise ERR "bounded_conditional_word_prove"
          "finite-word goal contains no conditional"
      val width = Arbnum.fromInt
        (SmtResource.scaled conditional_word_width_budget)
      fun oversized_word subterm =
        wordsSyntax.is_word_type (Term.type_of subterm) andalso
        Arbnum.> (wordsSyntax.size_of subterm,width)
      val _ = if #found (Library.term_contains_measure oversized_word target)
        then SmtResource.raise_limit "bounded_conditional_word_prove"
          "conditional word width exceeds its admission budget"
        else ()
      val _ = SmtResource.check_nodes "bounded_conditional_word_prove"
        SmtResource.dag_nodes_up_to conditional_word_dag_budget target
    in
      SmtResource.with_resource_step_time "BitVector"
        "z3-rewrite-conditional-fp-word"
        (fn target =>
          (SmtResource.check_nodes "bounded_conditional_word_prove"
             SmtResource.term_nodes_up_to
             SmtResource.max_bv_replay_term_nodes target;
           Tactical.default_prover (target,
             Tactical.REPEAT Tactic.COND_CASES_TAC THEN
             Tactical.REPEAT (POP_ASSUM MP_TAC) THEN
             Tactic.CONV_TAC Library.replay_BBLAST_CONV))) target
    end

  fun def_axiom_guarded_conditional target =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val admission = SmtSkeletonProve.new_type_admission_context ()
      fun same left right = Portable.pointer_eq (left,right) orelse
        order (left,right)=EQUAL
      fun trace_guard stage =
        if !(replay_completed_steps ()) >= 550 andalso
           OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
          (Feedback.HOL_MESG ("Z3 guarded axiom: " ^ stage);
           TextIO.flushOut TextIO.stdOut)
        else ()
      val _ = trace_guard "begin"
      fun prove disjunct proposition =
        let
          val negated = boolSyntax.is_neg disjunct
          val condition =
            if negated then boolSyntax.dest_neg disjunct
            else disjunct
          val (left, right) = boolSyntax.dest_eq proposition
          fun candidate (conditional_on_left, conditional, other) =
            let
              val (guard, then_branch, else_branch) =
                boolSyntax.dest_cond conditional
              val _ = trace_guard "shape"
              val guard_matches = same guard condition
              val branch =
                if negated then then_branch else else_branch
              val branch_matches = guard_matches andalso
                same branch other
              val _ = trace_guard
                ("candidate guard=" ^ Bool.toString guard_matches ^
                 " branch=" ^ Bool.toString branch_matches)
            in
              if guard_matches andalso branch_matches then
                SOME (conditional_on_left, other,
                  then_branch, else_branch)
              else NONE
            end
          val candidates =
            (if boolSyntax.is_cond left then
               [(true, left, right)] else []) @
            (if boolSyntax.is_cond right then
               [(false, right, left)] else [])
          fun first_matching [] =
                raise ERR "def_axiom_guarded_conditional"
                  "disjunct does not guard an equal branch"
            | first_matching (next :: rest) =
                (case candidate next of
                   SOME selected => selected
                 | NONE => first_matching rest)
          val (conditional_on_left, other, then_branch, else_branch) =
            first_matching candidates
          val _ = trace_guard "matched"
          val ty = Term.type_of other
          val _ = #intern admission
            (Type.--> (Type.bool,Type.--> (ty,Type.--> (ty,ty))))
          val p = Term.genvar Type.bool
          val x = Term.genvar ty
          val y = Term.genvar ty
          val schematic_conditional =
            boolSyntax.mk_cond (p,
              if negated then x else y,
              if negated then y else x)
          val schematic_equality =
            if conditional_on_left then
              boolSyntax.mk_eq (schematic_conditional, x)
            else boolSyntax.mk_eq (x, schematic_conditional)
          val schema_goal = boolSyntax.mk_disj
            (if negated then boolSyntax.mk_neg p else p,
             schematic_equality)
          val schema = Tactical.TAC_PROOF (([], schema_goal),
            Tactical.THEN (Tactic.BOOL_CASES_TAC p,
              bossLib.ASM_SIMP_TAC boolSimps.bool_ss []))
          val _ = trace_guard "schema-proved"
          val instantiated = Thm.INST
            [{redex = p, residue = condition},
             {redex = x, residue = other},
             {redex = y, residue =
                if negated then else_branch else then_branch}]
            schema
          val _ = trace_guard "instantiated"
        in instantiated end
      val (left, right) = boolSyntax.dest_disj target
      val theorem = SmtResource.or_else
        (fn () => prove left right)
        (fn () =>
          let
            val symmetric = prove right left
            val schema = Drule.SPEC_ALL boolTheory.DISJ_COMM
            val instance = Drule.INST_TY_TERM
              (Term.match_term (boolSyntax.lhs (Thm.concl schema))
                (boolSyntax.mk_disj (right,left))) schema
          in Thm.EQ_MP instance symmetric end)
      val _ = order (Thm.concl theorem,target)=EQUAL orelse
        raise ERR "def_axiom_guarded_conditional"
          "schema endpoint mismatch"
    in SmtSkeletonProve.exact_conclusion target theorem end

  fun rewrite_boolean_constant_schema target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val (inner, outer, inner_on_left) =
        if boolSyntax.is_eq left then (left, right, true)
        else if boolSyntax.is_eq right then (right, left, false)
        else raise ERR "rewrite_boolean_constant_schema"
          "no inner Boolean equality"
      val (first, second) = boolSyntax.dest_eq inner
    in
      (* Reflexive equality is a kernel fact at every HOL type, including
         opaque theory sorts.  It is not a theory-specific FP obligation or
         an independent propositional atom. *)
      if Term.aconv outer boolSyntax.T andalso Term.aconv first second then
        let val theorem = Drule.EQT_INTRO (Thm.ALPHA first second) in
          if inner_on_left then theorem else Thm.SYM theorem
        end
      else let
      val (constant, proposition, constant_on_left) =
        if Term.aconv first boolSyntax.T orelse
           Term.aconv first boolSyntax.F then
          (first, second, true)
        else if Term.aconv second boolSyntax.T orelse
                Term.aconv second boolSyntax.F then
          (second, first, false)
        else raise ERR "rewrite_boolean_constant_schema"
          "inner equality has no Boolean constant"
      val _ = Term.type_of proposition = Type.bool orelse
        raise ERR "rewrite_boolean_constant_schema"
          "inner equality is not Boolean"
      val _ = Term.aconv outer
        (if Term.aconv constant boolSyntax.F then
           boolSyntax.mk_neg proposition else proposition) orelse
        raise ERR "rewrite_boolean_constant_schema"
          "outer proposition does not match"
      val variable = Term.genvar Type.bool
      val inner_schema =
        if constant_on_left then boolSyntax.mk_eq (constant, variable)
        else boolSyntax.mk_eq (variable, constant)
      val outer_schema =
        if Term.aconv constant boolSyntax.F then
          boolSyntax.mk_neg variable else variable
      val goal =
        if inner_on_left then
          boolSyntax.mk_eq (inner_schema, outer_schema)
        else boolSyntax.mk_eq (outer_schema, inner_schema)
      val schema = tautLib.TAUT_PROVE goal
      val theorem = Thm.INST
        [{redex = variable, residue = proposition}] schema
      val _ = Term.aconv (Thm.concl theorem) target orelse
        raise ERR "rewrite_boolean_constant_schema"
          "schema endpoint mismatch"
    in theorem end
    end

  fun rewrite_fp_sub_boolean_normal_form target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val _ = boolSyntax.is_neg left andalso
        boolSyntax.is_neg right andalso
        boolSyntax.is_forall (boolSyntax.dest_neg left) andalso
        boolSyntax.is_forall (boolSyntax.dest_neg right) orelse
        raise ERR "rewrite_fp_sub_boolean_normal_form"
          "not a negated quantified rewrite"
      fun sub_operator term =
        let
          val (head, _) = boolSyntax.strip_comb term
          val {Thy, Name, ...} = Term.dest_thy_const head
        in Thy = "smtfloat" andalso Name = "smtfp_sub" end
        handle Feedback.HOL_ERR _ => false
      val _ = Lib.can (HolKernel.find_term sub_operator) target orelse
        raise ERR "rewrite_fp_sub_boolean_normal_form"
          "no floating-point subtraction"
    in
      SmtResource.with_resource_step_time
        "FloatingPoint" "z3-rewrite-fp-sub-boolean"
        (fn target =>
          (SmtResource.check_nodes "rewrite_fp_sub_boolean_normal_form"
             SmtResource.term_nodes_up_to
             SmtResource.max_bitblast_term_nodes target;
           Tactical.TAC_PROOF (([], target),
             Rewrite.REWRITE_TAC
               [smtfloatReplayRoundingTheory.smtfp_sub_add_negate,
                boolTheory.IMP_DISJ_THM,
                boolTheory.CONJ_ASSOC]))) target
    end

  fun rewrite_fp_pack_roundtrip target =
    let
      fun is_pack term =
        let
          val (head, _) = boolSyntax.strip_comb term
          val {Thy, Name, ...} = Term.dest_thy_const head
        in Thy = "smtfloat" andalso Name = "smtfp_pack_bv" end
        handle Feedback.HOL_ERR _ => false
      val pack = HolKernel.find_term is_pack target
      val (_, value) = Term.dest_comb pack
      val schema = smtfloatTheory.smtfp_bits_pack_bv
      val (_, quantified) = boolSyntax.dest_imp (Thm.concl schema)
      val (schema_value, _) = boolSyntax.dest_forall quantified
      val schema = Drule.INST_TY_TERM
        (Term.match_term schema_value value) schema
      val (_, quantified) = boolSyntax.dest_imp (Thm.concl schema)
      val (_, body) = boolSyntax.dest_forall quantified
      val schema_pack = HolKernel.find_term is_pack body
      val packed_word = Term.mk_var
        ("packed_word", Term.type_of schema_pack)
      val schema = Drule.INST_TY_TERM
        (Term.match_term packed_word pack) schema
      val schema = bossLib.SIMP_RULE (bossLib.srw_ss()) [] schema
      val theorem = Thm.SPEC value schema
      val theorem =
        if Term.aconv (Thm.concl theorem) target then theorem
        else Thm.SYM theorem
      val _ = Term.aconv (Thm.concl theorem) target orelse
        raise ERR "rewrite_fp_pack_roundtrip"
          "packed reconstruction does not match the target"
    in theorem end

  (* Initial native simplification allowance for packed word atoms. *)
  val packed_atom_node_budget = 256

  fun rewrite_fp_packed_atom_internal field_schema
      (context : fp_context) target =
    let
      val _ = #refresh context ()
      val (left, right) = boolSyntax.dest_eq target
      val (original_atom, _, _) =
        if SmtFpGraph.lower_atom_domain left then
          (left, right, true)
        else if SmtFpGraph.lower_atom_domain right then
          (right, left, false)
        else raise ERR "rewrite_fp_packed_atom"
          "no supported floating-point atom"
      val value_equality =
        case Lib.total boolSyntax.dest_eq original_atom of
          SOME (first, _) => Term.type_of first <> Type.bool
        | NONE => false
      fun is_fp_type ty =
        let val {Thy, Tyop, ...} = Type.dest_thy_type ty
        in Thy = "smtfloat" andalso Tyop = "smtfp" end
        handle Feedback.HOL_ERR _ => false
      val source_order = SmtSkeletonProve.new_semantic_order ()
      val sources = ref ([] : Term.term list)
      val source_seen = ref (HOLset.empty source_order)
      fun collect term =
        if HOLset.member (!source_seen, term) then ()
        else
          (source_seen := HOLset.add (!source_seen, term);
           if is_fp_type (Term.type_of term) andalso
              not (Term.is_var term) then
             if List.exists
                 (fn saved => source_order (saved,term)=EQUAL) (!sources)
             then () else sources := term :: !sources
           else List.app collect (SmtResource.term_children term))
      val direct_atom = Option.isSome
        (SmtReplayImport.bounded_raw_size
          SmtResource.max_bitblast_term_nodes original_atom)
      val _ = if direct_atom then ()
        else if value_equality then raise ERR "rewrite_fp_packed_atom"
          "floating-point value equality needs circuit replay"
        else collect original_atom
      val source_variables =
        List.map (Term.genvar o Term.type_of) (!sources)
      val source_pairs = ListPair.zip (!sources, source_variables)
      val abstraction_memo = ref
        (Redblackmap.mkDict source_order :
          (Term.term, Term.term) Redblackmap.dict)
      fun abstract term =
        case Redblackmap.peek (!abstraction_memo, term) of
          SOME result => result
        | NONE =>
            let
              val result =
                case List.find
                    (fn (source, _) => source_order (source,term)=EQUAL)
                    source_pairs of
                  SOME (_, variable) => variable
                | NONE =>
                    if Term.is_comb term then
                      Term.mk_comb
                        (abstract (Term.rator term),
                         abstract (Term.rand term))
                    else term
              val _ = abstraction_memo :=
                Redblackmap.insert (!abstraction_memo, term, result)
            in result end
      val schematic_target =
        if List.null source_pairs then target else abstract target
      val shared_target =
        SmtResource.term_nodes_up_to
          SmtResource.max_bitblast_term_nodes schematic_target >
        SmtResource.max_bitblast_term_nodes
      val (left, right) = boolSyntax.dest_eq schematic_target
      val (atom, encoded, atom_on_left) =
        if SmtFpGraph.lower_atom_domain left then
          (left, right, true)
        else (right, left, false)
      fun packed term =
        let
          val (head, _) = boolSyntax.strip_comb term
          val {Thy, Name, ...} = Term.dest_thy_const head
        in Thy = "smtfloat" andalso Name = "smtfp_pack_bv" end
        handle Feedback.HOL_ERR _ => false
      (* Only the internal, bounded field schema may omit packed sources.
         The artifact-facing entry point retains its original admission. *)
      val _ = field_schema orelse
        Lib.can (HolKernel.find_term packed) encoded orelse
        raise ERR "rewrite_fp_packed_atom"
          "encoded side has no packed floating-point word"
      fun node_conversion term =
        if packed term then
          Conv.REWR_CONV smtfloatTheory.smtfp_pack_bv_def term
        else
          (SmtFpGraph.convert_word_projection term
           handle Conv.UNCHANGED =>
             if shared_target andalso
                (wordsSyntax.is_word_extract term orelse
                 (case Lib.total boolSyntax.dest_eq term of
                    SOME (left, _) =>
                      wordsSyntax.is_word_type (Term.type_of left)
                  | NONE => false)) andalso
                (let val limit = SmtResource.scaled packed_atom_node_budget
                 in not (SmtResource.exceeds_effective limit
                   (SmtResource.term_nodes_up_to limit term)) end) then
               simpLib.SIMP_CONV
                 (simpLib.++
                   (bossLib.srw_ss(), wordsLib.WORD_EXTRACT_ss)) []
                 term
             else raise Conv.UNCHANGED)
      fun phase name f x =
        if shared_target then
          SmtResource.with_resource_step_time "FloatingPoint" name f x
        else f x
      fun known_bridge () =
        let
          fun decline ()=raise ERR "fp_known_bridge" "no compact value schema"
          val _=direct_atom andalso List.null source_pairs
            orelse (decline (); false)
          val (head,arguments)=boolSyntax.strip_comb original_atom
          val representations=List.map (#representation context) arguments
          val _=List.exists Option.isSome representations
            orelse (decline (); false)
          val parameters=ref []
          fun id term=case #node_id context term of SOME id=>id
            | NONE=>(decline (); 0)
          fun parameter actual =
            let val key=id actual in
              case List.find (fn (saved,_,_)=>saved=key) (!parameters) of
                SOME (_,variable,_)=>variable
              | NONE=>let
                  val variable= #hole context (List.length (!parameters))
                    (Term.type_of actual)
                  val _=parameters:=(key,variable,actual):: !parameters
                in variable end
            end
          fun argument (actual,representation)=case representation of
              NONE=>if Term.is_var actual then
                  (parameter actual,Thm.REFL actual)
                else (decline (); (actual,Thm.REFL actual))
            | SOME theorem=>
                let val fields=boolSyntax.rhs (Thm.concl theorem)
                    val (constructor,components)=boolSyntax.strip_comb fields
                    val _=List.length components=3 orelse (decline (); false)
                in (Term.list_mk_comb (constructor,List.map parameter components),
                  theorem) end
          val converted=ListPair.map argument (arguments,representations)
          val generic_atom=Term.list_mk_comb (head,List.map #1 converted)
          val memo=ref (Redblackmap.mkDict Int.compare)
          fun abstract term=
            let val key=id term in
              case Redblackmap.peek (!memo,key) of SOME result=>result
              | NONE=>let
                  val result=case List.find (fn (saved,_,_)=>saved=key)
                      (!parameters) of SOME (_,variable,_)=>variable
                    | NONE=>if Term.is_comb term then
                        Term.mk_comb (abstract (Term.rator term),
                          abstract (Term.rand term))
                      else if Term.is_abs term then (decline (); term)
                      else term
                  val _=memo:=Redblackmap.insert (!memo,key,result)
                in result end
            end
          val generic_encoded=abstract encoded
          val generic_goal=boolSyntax.mk_eq (generic_atom,generic_encoded)
          val _=Option.isSome
              (SmtReplayImport.bounded_raw_size 2048 generic_goal)
            orelse (decline (); false)
          val allowed=List.map (fn (_,variable,_)=>variable) (!parameters)
          val _=List.all (fn variable=>List.exists
              (Term.aconv variable) allowed) (Term.free_vars generic_goal)
            orelse (decline (); false)
          val _=SmtResource.dag_nodes_up_to
              (SmtResource.max_skeleton_replay_dag_nodes+1) target
              <=SmtResource.max_skeleton_replay_dag_nodes
            orelse (decline (); false)
          val law= #word_law context generic_goal
            (fn () => rewrite_fp_packed_atom_internal true context generic_goal)
          val actual=Thm.INST (List.map
            (fn (_,variable,actual)=>variable |-> actual) (!parameters)) law
          val equality=List.foldl
            (fn ((_,theorem),proof)=>Thm.MK_COMB (proof,theorem))
            (Thm.REFL head) converted
          val actual=SmtSkeletonProve.exact_conclusion
            (boolSyntax.mk_eq
              (boolSyntax.rhs (Thm.concl equality),encoded)) actual
          val theorem=Thm.TRANS equality actual
        in SmtSkeletonProve.exact_conclusion target
          (if atom_on_left then theorem else Thm.SYM theorem) end
      fun value_definition_schema atom_theorem =
        let
          fun decline () = raise ERR "fp_representation"
            "no compact value-definition schema"
          val _=value_equality andalso direct_atom andalso
            Term.aconv (boolSyntax.rhs (Thm.concl atom_theorem))
              boolSyntax.T orelse (decline (); false)
          val (a,b)=boolSyntax.dest_eq original_atom
          fun bits term =
            let val (head,arguments)=boolSyntax.strip_comb term
                val {Thy,Name,...}=Term.dest_thy_const head
            in if Thy="smtfloat" andalso Name="smtfp_bits" andalso
                List.length arguments=3 then SOME (head,arguments)
               else NONE end handle Feedback.HOL_ERR _=>NONE
          val (value,constructor,fields)=case bits b of
              SOME (head,arguments)=>(a,head,arguments)
            | NONE=>(case bits a of
                SOME (head,arguments)=>(b,head,arguments)
              | NONE=>(decline (); (a,a,[])))
          fun canonical_width term =
            let val ty=Term.type_of term
                val remaining=ref 64
                fun small ty=if !remaining=0 then false else
                  (remaining:= !remaining-1;
                   Type.is_vartype ty orelse
                     List.all small (#Args (Type.dest_thy_type ty)))
                val _=small ty orelse (decline (); false)
                fun find n=if n>32 then (decline (); 0)
                  else if Type.compare (ty,wordsSyntax.mk_int_word_type n)
                      =EQUAL then n else find (n+1)
            in find 1 end
          val _=List.foldl (fn (field,n)=>canonical_width field+n)
              0 fields<=32 orelse (decline (); false)
          fun calculated conjunct field =
            let fun find []=(decline (); field)
                  | find (equality::rest)=
                    (case Lib.total boolSyntax.dest_eq equality of
                       SOME (l,r)=>
                         if source_order (field,l)=EQUAL then r
                         else if source_order (field,r)=EQUAL then l
                         else find rest
                     | NONE=>find rest)
            in find (boolSyntax.strip_conj conjunct) end
          fun branch []=(decline (); [])
            | branch (conjunct::rest)=
                SmtResource.or_else
                  (fn () => List.map (calculated conjunct) fields)
                  (fn () => branch rest)
          val calculated_fields=branch (boolSyntax.strip_disj encoded)
          fun id term=case #node_id context term of SOME id=>id
            | NONE=>(decline (); 0)
          val value_variable= #hole context 0 (Term.type_of value)
          val parameters=ref [(id value,value_variable,value)]
          fun parameter (position,field)=
            case List.find (fn (saved,_,_)=>saved=id field)
                (!parameters) of
              SOME (_,variable,_)=>variable
            | NONE=>let
                val variable=if wordsSyntax.is_word_literal field then
                    field else #hole context position (Term.type_of field)
                val _=parameters:=(id field,variable,field):: !parameters
              in variable end
          val variables=ListPair.map parameter
            ([1,2,3],calculated_fields)
          val memo=ref (Redblackmap.mkDict Int.compare)
          fun abstract term=
            let val key=id term in
              case Redblackmap.peek (!memo,key) of SOME result=>result
              | NONE=>let
                  val result=case List.find (fn (saved,_,_)=>saved=key)
                      (!parameters) of
                      SOME (_,variable,_)=>variable
                    | NONE=>if Term.is_comb term then
                        Term.mk_comb (abstract (Term.rator term),
                          abstract (Term.rand term))
                      else if Term.is_abs term then (decline (); term)
                      else term
                  val _=memo:=Redblackmap.insert (!memo,key,result)
                in result end
            end
          val generic_encoded=abstract encoded
          val _=Option.isSome
            (SmtReplayImport.bounded_raw_size 2048 generic_encoded)
            orelse (decline (); false)
          val allowed=List.concat (List.map
            (Term.free_vars o (fn (_,variable,_)=>variable)) (!parameters))
          val _=List.all (fn variable=>List.exists
              (Term.aconv variable) allowed)
              (Term.free_vars generic_encoded) orelse (decline (); false)
          val value_atom=boolSyntax.mk_eq
            (value_variable,Term.list_mk_comb (constructor,variables))
          val generic_goal=boolSyntax.mk_eq (value_atom,generic_encoded)
          val law= #word_law context generic_goal
            (fn () => rewrite_fp_packed_atom_internal false context generic_goal)
          val substitution=List.mapPartial (fn (_,variable,actual)=>
              if Term.is_var variable then SOME (variable |-> actual)
              else NONE) (!parameters)
          val actual_atom=boolSyntax.mk_eq
            (value,Term.list_mk_comb (constructor,calculated_fields))
          val instantiated=SmtSkeletonProve.exact_conclusion
            (boolSyntax.mk_eq (actual_atom,encoded))
            (Thm.INST substitution law)
        in (value,actual_atom,instantiated) end
      fun convert () =
        let
          fun known_atom term =
            let
              fun decline ()=raise ERR "fp_known_atom" "no compact observation"
              fun small ty=
                let val remaining=ref 64
                    fun visit ty=if !remaining=0 then false else
                      (remaining:= !remaining-1;
                       Type.is_vartype ty orelse
                         List.all visit (#Args (Type.dest_thy_type ty)))
                in visit ty end
              val (head,arguments)=boolSyntax.strip_comb term
              val _=List.all (small o Term.type_of) arguments
                orelse (decline (); false)
              val representations=List.map (#representation context) arguments
              val _=List.exists Option.isSome representations
                orelse (decline (); false)
              val substitutions=ref []
              fun parameter position actual =
                let val _=small (Term.type_of actual) orelse (decline (); false)
                    val variable= #hole context position (Term.type_of actual)
                    val _=substitutions:=(variable |-> actual):: !substitutions
                in variable end
              fun argument (position,(actual,representation))=
                case representation of
                  NONE=>(parameter position actual,Thm.REFL actual)
                | SOME theorem=>
                    let val fields=boolSyntax.rhs (Thm.concl theorem)
                        val (constructor,components)=boolSyntax.strip_comb fields
                        val _=List.length components=3 orelse (decline (); false)
                        val variables=ListPair.map
                          (fn (i,component)=>parameter (3*position+i) component)
                          ([0,1,2],components)
                    in (Term.list_mk_comb (constructor,variables),theorem) end
              val converted=ListPair.map argument
                (List.tabulate (List.length arguments,fn i=>i),
                 ListPair.zip (arguments,representations))
              val schema=Term.list_mk_comb (head,List.map #1 converted)
              val law=SmtFpGraph.convert_atom schema
              val _=Option.isSome
                (SmtReplayImport.bounded_raw_size 8192 (Thm.concl law))
                orelse (decline (); false)
              fun binder_free term=not (Term.is_abs term) andalso
                List.all binder_free (SmtResource.term_children term)
              val _=binder_free (Thm.concl law) orelse (decline (); false)
              val equality=List.foldl
                (fn ((_,theorem),proof)=>Thm.MK_COMB (proof,theorem))
                (Thm.REFL head) converted
              val instantiated=SmtSkeletonProve.anchor_left
                (boolSyntax.rhs (Thm.concl equality))
                (Thm.INST (!substitutions) law)
            in Thm.TRANS equality instantiated end
            handle Feedback.HOL_ERR _=>SmtFpGraph.convert_atom term
                 | SmtFpGraph.Declined _=>SmtFpGraph.convert_atom term
                 | Conv.UNCHANGED=>SmtFpGraph.convert_atom term
          val atom_theorem = phase "z3-fp-packed-atom-lower"
            (
              (if direct_atom then
                 if value_equality then
                   (fn term => SmtResource.or_else
                      (fn () =>
                        Drule.EQT_INTRO (rewrite_fp_pack_roundtrip term))
                      (fn () => known_atom term))
                 else known_atom
               else SmtFpGraph.lower_atom)) atom
          val word_theorem =
            if direct_atom then Thm.REFL encoded
            else phase "z3-fp-packed-word-lower"
              (SmtWordGraph.normalize_with_node_conversion
                node_conversion) encoded
          val word_residue = boolSyntax.rhs (Thm.concl word_theorem)
          val simplified =
            if shared_target orelse direct_atom then Thm.REFL word_residue
            else
              (simpLib.SIMP_CONV
                (simpLib.++
                  (bossLib.srw_ss(), wordsLib.WORD_EXTRACT_ss)) []
                word_residue
               handle Conv.UNCHANGED => Thm.REFL word_residue)
          val encoded_theorem = Thm.TRANS word_theorem simplified
          val equality_head = Term.rator (Term.rator schematic_target)
          val normalized =
            if atom_on_left then Thm.MK_COMB
              (Thm.MK_COMB (Thm.REFL equality_head, atom_theorem),
               encoded_theorem)
            else Thm.MK_COMB
              (Thm.MK_COMB (Thm.REFL equality_head,
                 encoded_theorem), atom_theorem)
          val residue = boolSyntax.rhs (Thm.concl normalized)
          val source_facts =
            if shared_target then
              List.map
                (fn (source, variable) =>
                  let
                    val descriptor = phase "z3-fp-packed-source"
                      SmtFpGraph.represent source
                    val theorem = #representation descriptor
                    val fields = boolSyntax.rhs (Thm.concl theorem)
                  in (boolSyntax.mk_eq (variable, fields), theorem) end)
                source_pairs
            else []
          val antecedents = List.map Lib.fst source_facts
          val implication = boolSyntax.list_mk_imp
            (antecedents, residue)
          val proof =
            if direct_atom then
              let
                val remaining=ref (Term.free_vars original_atom)
                val ordered=ref []
                fun order_variables term = if List.null (!remaining) then ()
                  else if Term.is_var term then
                    let val name= #1 (Term.dest_var term)
                        val (found,rest)=List.partition
                          (fn variable=> #1 (Term.dest_var variable)=name)
                          (!remaining)
                    in ordered:=List.revAppend (found,!ordered);
                       remaining:=rest end
                  else if Term.is_comb term then
                    (order_variables (Term.rator term);
                     order_variables (Term.rand term))
                  else ()
                val _=order_variables original_atom
                val variables=List.rev (!ordered) @ !remaining
                val (mode,_) = boolSyntax.dest_forall (Thm.concl
                  smtfloatReplayRoundingTheory.smtfp_rounding_onehot)
                val facts = List.map SmtFpProve.canonical_fields
                    (List.filter (is_fp_type o Term.type_of) variables) @
                  List.map (fn variable => Thm.SPEC variable
                    smtfloatReplayRoundingTheory.smtfp_rounding_onehot)
                    (List.filter (fn variable =>
                      Term.type_of variable = Term.type_of mode) variables)
                fun diagnostic text =
                  if OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "full"
                  then (print ("Z3_FP_STAGE " ^ text ^ "\n");
                    TextIO.flushOut TextIO.stdOut) else ()
                val scalar_visits = ref 0
                val leaf = CPC_ProofReplay.word_circuit_node_conversion ()
                val projection_laws = #projections context
                fun projection term =
                  let
                    val (word,index) = wordsSyntax.dest_index term
                    val (head,arguments) = boolSyntax.strip_comb word
                    fun data argument = wordsSyntax.is_word_literal argument
                      orelse Term.type_of argument = numSyntax.num andalso
                        Option.isSome (SmtReplayImport.bounded_raw_size
                          32 argument) andalso
                        List.null (Term.free_vars argument)
                    fun matches (saved_head,saved_index,variables,_) =
                      Term.aconv saved_head head andalso
                      Term.aconv saved_index index andalso
                      ListPair.allEq (fn (variable,argument) =>
                        if Term.is_var variable then
                          Type.compare (Term.type_of variable,
                            Term.type_of argument) = EQUAL
                        else Term.aconv variable argument)
                        (variables,arguments)
                    val (variables,law) = case List.find matches
                        (!projection_laws) of
                        SOME (_,_,variables,law) => (variables,law)
                      | NONE =>
                        let
                          val variables = List.map (fn argument =>
                            if data argument then argument
                            else Term.genvar (Term.type_of argument)) arguments
                          val schematic = wordsSyntax.mk_index
                            (Term.list_mk_comb (head,variables),index)
                          val law =
                            SmtWordGraph.normalize_with_node_conversion
                              node_conversion schematic
                          val _ = if List.length (!projection_laws) <
                              SmtResource.max_skeleton_replay_dag_nodes then
                            projection_laws :=
                              (head,index,variables,law) :: !projection_laws
                            else ()
                        in (variables,law) end
                    val substitutions = List.mapPartial
                      (fn (variable,argument) => if Term.is_var variable
                        then SOME (variable |-> argument) else NONE)
                      (ListPair.zip (variables,arguments))
                  in SmtSkeletonProve.anchor_left term
                    (Thm.INST substitutions law) end
                fun pack_conversion term =
                  case #representation context (Term.rand term) of
                    SOME theorem => Thm.AP_TERM (Term.rator term) theorem
                  | NONE => let
                    val (head,value) = Term.dest_comb term
                  in
                    if Term.is_var value then
                      Conv.REWR_CONV smtfloatTheory.smtfp_pack_bv_def term
                    else
                      let
                        val (constructor,arguments)=boolSyntax.strip_comb value
                        fun small_type ty=
                          let val remaining=ref 64
                              fun visit ty=if !remaining=0 then false else
                                (remaining:= !remaining-1;
                                 Type.is_vartype ty orelse List.all visit
                                   (#Args (Type.dest_thy_type ty)))
                          in visit ty end
                        fun canonical_width argument=
                          let val ty=Term.type_of argument
                              fun find n=if n>32 then NONE else
                                if Type.compare
                                  (ty,wordsSyntax.mk_int_word_type n)=EQUAL
                                then SOME n else find (n+1)
                          in if small_type ty then find 1 else NONE end
                        val widths=List.map canonical_width arguments
                        val already_bits=Term.is_const constructor andalso
                          small_type (Term.type_of constructor) andalso
                          List.all Option.isSome widths andalso
                          List.foldl (fn (w,n)=>valOf w+n) 0 widths<=32 andalso
                          let val {Thy,Name,...}=Term.dest_thy_const constructor
                          in Thy="smtfloat" andalso Name="smtfp_bits" andalso
                            List.length arguments=3 end
                        val (represented,fields)=if already_bits then
                            (Thm.REFL term,value)
                          else let
                            val _=diagnostic "represent begin"
                            val descriptor=SmtFpGraph.represent value
                            val _=diagnostic "represent end"
                          in (Thm.AP_TERM head (#representation descriptor),
                            boolSyntax.rhs
                              (Thm.concl (#representation descriptor))) end
                        val (constructor,arguments) = boolSyntax.strip_comb fields
                        val variables = ListPair.map
                          (fn (position,argument) => #hole context
                            (1000+position) (Term.type_of argument))
                          (List.tabulate (List.length arguments,fn i=>i),
                           arguments)
                        val schema = Term.mk_comb (head,
                          Term.list_mk_comb (constructor,variables))
                        fun make_law () =
                          SmtResource.with_bitblast_step_time
                            "z3-fp-pack-schema"
                            (simpLib.SIMP_CONV (bossLib.srw_ss())
                              [smtfloatTheory.smtfp_pack_bv_def,
                               smtfloatTheory.smtfp_rep_bits,
                               smtfloatTheory.canon_def,
                               smtfloatTheory.float_canon_qnan_def,
                               binary_ieeeTheory.float_is_nan_def,
                               boolTheory.COND_RAND]) schema
                        val law = #field_law context schema make_law
                          handle Feedback.HOL_ERR detail =>
                            if Feedback.top_function_of detail =
                                 "fp_field_law" then make_law ()
                            else raise Feedback.HOL_ERR detail
                        val _ = diagnostic "pack schema end"
                        val inserted = Thm.INST (ListPair.mapEq
                          (fn (variable,argument)=>variable |-> argument)
                          (variables,arguments)) law
                        val _ = diagnostic "pack inst end"
                        val converted = Thm.TRANS represented
                          (SmtSkeletonProve.anchor_left
                            (boolSyntax.rhs (Thm.concl represented)) inserted)
                        val _ = diagnostic "pack share begin"
                        val shared = SmtReplayCanon.share_conv
                          (boolSyntax.rhs (Thm.concl converted))
                        val _ = diagnostic "pack share end"
                      in Thm.TRANS converted shared end
                  end
                fun word_atom term =
                  let
                    val (head,arguments)=boolSyntax.strip_comb term
                    val {Thy,Name,...}=Term.dest_thy_const head
                  in Term.type_of term = Type.bool andalso
                    (Thy="words" orelse Thy="min" andalso Name="="
                      andalso List.exists
                        (wordsSyntax.is_word_type o Term.type_of) arguments)
                  end handle Feedback.HOL_ERR _ => false
                val atom_laws = #atoms context
                fun atom_projection term =
                  let
                    val (head,arguments)=boolSyntax.strip_comb term
                    val (variables,law) = case List.find
                        (fn (saved,_,_) => Term.aconv saved head)
                        (!atom_laws) of
                        SOME (_,variables,law) => (variables,law)
                      | NONE =>
                        let
                          val variables=List.map
                            (Term.genvar o Term.type_of) arguments
                          val schema=Term.list_mk_comb (head,variables)
                          val law=
                            SmtWordGraph.normalize schema
                          val _ = if List.length (!atom_laws) <
                              SmtResource.max_skeleton_replay_dag_nodes then
                            atom_laws := (head,variables,law) :: !atom_laws
                            else ()
                        in (variables,law) end
                    val inserted=Thm.INST (ListPair.mapEq
                      (fn (variable,argument)=>variable |-> argument)
                      (variables,arguments)) law
                  in SmtSkeletonProve.anchor_left term inserted end
                val boolean_laws = #booleans context
                fun boolean_projection term =
                  let
                    val (head,arguments)=boolSyntax.strip_comb term
                    val _ = Term.type_of term=Type.bool andalso
                      Term.is_const head andalso
                      List.all (fn argument =>
                        Term.type_of argument=Type.bool) arguments andalso
                      (boolSyntax.is_conj term orelse boolSyntax.is_disj term
                       orelse boolSyntax.is_imp term orelse
                       boolSyntax.is_eq term orelse boolSyntax.is_neg term
                       orelse boolSyntax.is_cond term) orelse
                      raise Conv.UNCHANGED
                    val data=ref ([] : Term.term list)
                    fun locate _ [] _ = NONE
                      | locate index (saved::rest) argument =
                          if Portable.pointer_eq (saved,argument) then
                            SOME index
                          else locate (index+1) rest argument
                    fun tag argument =
                      if Term.aconv argument boolSyntax.T then ~2
                      else if Term.aconv argument boolSyntax.F then ~1
                      else case locate 0 (!data) argument of
                          SOME index => index
                        | NONE => let val index=List.length (!data)
                            in data:= !data @ [argument]; index end
                    val tags=List.map tag arguments
                    val _ = List.length (!data)<List.length arguments orelse
                      raise Conv.UNCHANGED
                    val (variables,law)=case List.find
                        (fn (saved,keys,_,_) =>
                          Term.aconv saved head andalso keys=tags)
                        (!boolean_laws) of
                        SOME (_,_,variables,law) => (variables,law)
                      | NONE => let
                          val variables=List.map
                            (fn _ => Term.genvar Type.bool) (!data)
                          fun argument tag = if tag= ~2 then boolSyntax.T
                            else if tag= ~1 then boolSyntax.F
                            else List.nth (variables,tag)
                          val schema=Term.list_mk_comb
                            (head,List.map argument tags)
                          val law=simpLib.SIMP_CONV boolSimps.bool_ss [] schema
                          val _ = boolean_laws :=
                            (head,tags,variables,law) :: !boolean_laws
                        in (variables,law) end
                    val _ = not (Term.aconv
                      (boolSyntax.lhs (Thm.concl law))
                      (boolSyntax.rhs (Thm.concl law))) orelse
                      raise Conv.UNCHANGED
                    val inserted=Thm.INST (ListPair.mapEq
                      (fn (variable,argument) => variable |-> argument)
                      (variables,!data)) law
                  in SmtSkeletonProve.anchor_left term inserted end
                fun index_source term =
                  let
                    val (operator,index)=Term.dest_comb term
                    val (head,word)=Term.dest_comb operator
                    val source =
                      (fn word =>
                        if packed word then pack_conversion word
                        else (rewrite_fp_compact_fields_in context word
                          handle Conv.UNCHANGED =>
                            (Conv.REWR_CONV
                              (Conv.GSYM wordsTheory.WORD_NEG_MUL) word
                             handle Feedback.HOL_ERR _ =>
                               SmtFpGraph.convert_word_projection word))) word
                    val source=SmtSkeletonProve.nodewise_exact_left word source
                    val operator_proof=SmtSkeletonProve.anchor_left operator
                      (Thm.MK_COMB (Thm.REFL head,source))
                  in SmtSkeletonProve.anchor_left term
                    (Thm.MK_COMB (operator_proof,Thm.REFL index)) end
                (* Native rounding modes transfer to conditionals. Expose
                   their branches before reducing equality on constructors. *)
                fun conditional_mode term =
                  boolSyntax.is_cond term andalso
                  Term.type_of term = Term.type_of mode
                fun scalar term =
                  (scalar_visits := !scalar_visits + 1;
                   if !scalar_visits mod 1000 = 0 then
                     diagnostic ("scalar visits=" ^
                       Int.toString (!scalar_visits)) else ();
                  if boolSyntax.is_eq term andalso
                      (let val (left,right)=boolSyntax.dest_eq term
                       in Portable.pointer_eq (left,right) end) then
                    Drule.EQT_INTRO
                      (Thm.REFL (boolSyntax.lhs term))
                  else if boolSyntax.is_eq term andalso
                          conditional_mode (boolSyntax.lhs term) then
                    Conv.THENC
                      (Conv.RATOR_CONV (Conv.REWR_CONV boolTheory.COND_RAND),
                       Conv.REWR_CONV boolTheory.COND_RATOR) term
                  else if boolSyntax.is_eq term andalso
                          conditional_mode (boolSyntax.rhs term) then
                    Conv.REWR_CONV boolTheory.COND_RAND term
                  else if boolSyntax.is_cond term andalso
                      (let val (_,yes,no)=boolSyntax.dest_cond term
                       in Portable.pointer_eq (yes,no) end) then
                    Conv.REWR_CONV boolTheory.COND_ID term
                  else if Term.is_comb term andalso packed term then
                    pack_conversion term
                  else if Term.is_comb term andalso
                      (let val (head,_)=boolSyntax.strip_comb term
                           val {Thy,Name,...}=Term.dest_thy_const head
                       in Thy="smtfloat" andalso
                         Name="smt_rounding_CASE" end
                       handle Feedback.HOL_ERR _ => false) then
                    Conv.REWR_CONV
                      smtfloatReplayRoundingTheory.smtfp_rounding_case_pack term
                  else if wordsSyntax.is_index term andalso
                      (let
                         val (word,_)=wordsSyntax.dest_index term
                         val (head,_)=boolSyntax.strip_comb word
                         val {Thy,Name,...}=Term.dest_thy_const head
                       in Thy="smtfloat" andalso
                         Name="smtfp_pack_rounding" end
                       handle Feedback.HOL_ERR _ => false) then
                    Conv.REWR_CONV
                      smtfloatReplayRoundingTheory.smtfp_pack_rounding_index term
                  else if Term.is_comb term andalso
                      (let val (head,_)=boolSyntax.strip_comb term
                           val {Thy,Name,...}=Term.dest_thy_const head
                       in Thy="smtfloat" andalso
                         Name="smtfp_unpack_rounding" end
                       handle Feedback.HOL_ERR _ => false) then
                    Conv.REWR_CONV smtfloatTheory.smtfp_unpack_pack_rounding term
                  else if Term.is_const (#1 (boolSyntax.strip_comb term))
                      andalso Term.same_const
                        (#1 (boolSyntax.strip_comb term))
                        (Term.prim_mk_const
                          {Thy="smtfloat",Name="smtfp_nan_pattern"}) then
                    Conv.REWR_CONV smtfloatTheory.smtfp_nan_pattern_def term
                  else if Term.is_comb term andalso
                      (let val (head,_)=boolSyntax.strip_comb term
                           val {Thy,...}=Term.dest_thy_const head
                       in Thy="pair" orelse
                         String.isPrefix "smtfloatReplay" Thy end
                       handle Feedback.HOL_ERR _ => false) then
                    ((rewrite_fp_compact_fields_in context term
                      handle Conv.UNCHANGED =>
                        SmtFpGraph.convert_word_projection term)
                     handle SmtFpGraph.Declined _ => raise Conv.UNCHANGED
                          | SmtSkeletonProve.REANCHOR_LIMIT =>
                       (diagnostic "helper reanchor limit";
                        raise SmtSkeletonProve.REANCHOR_LIMIT))
                  else if word_atom term then
                    (atom_projection term handle Conv.UNCHANGED => leaf term)
                  else if wordsSyntax.is_word_mul term then
                    (Conv.REWR_CONV (Conv.GSYM wordsTheory.WORD_NEG_MUL)
                      term handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED)
                  else if wordsSyntax.is_index term then
                    (index_source term
                     handle Conv.UNCHANGED =>
                       (projection term handle Conv.UNCHANGED => leaf term)
                          | SmtFpGraph.Declined _ =>
                       (projection term handle Conv.UNCHANGED => leaf term))
                  else if boolSyntax.is_let term then
                    Conv.REWR_CONV boolTheory.LET_THM term
                  else if Term.is_comb term andalso
                      Term.is_abs (Term.rator term) then
                    Thm.BETA_CONV term
                  else if Term.type_of term = Type.bool orelse
                      Term.type_of term = numSyntax.num then
                    (boolean_projection term
                     handle Conv.UNCHANGED => leaf term)
                  else raise Conv.UNCHANGED)
                fun new_normalizer () =
                  let
                    val admission =
                      SmtSkeletonProve.new_type_admission_context ()
                    val order = SmtSkeletonProve.new_semantic_order ()
                    val index = SmtReplaySchemaBuilder.node_ids_for_replay
                      (SmtSkeletonProve.new_cache_index
                        SmtResource.max_bv_replay_term_nodes)
                    val memo = ref (Redblackmap.mkDict Int.compare)
                    fun same left right =
                      Portable.pointer_eq (left,right) orelse
                      (case (index left,index right) of
                         (SOME key,SOME other) => key=other
                       | _ => order (left,right)=EQUAL)
                    val dependencies=ref (Redblackmap.mkDict Int.compare)
                    val dependency_epoch=ref (!(#generation context))
                    fun dependency term =
                      (if !dependency_epoch= !(#generation context) then ()
                       else (dependencies:=Redblackmap.mkDict Int.compare;
                         dependency_epoch:= !(#generation context));
                       case index term of NONE=> !(#generation context)
                       | SOME key=>case Redblackmap.peek (!dependencies,key)
                           of SOME result=>result | NONE=>let
                             val own=if not (Term.is_var term) andalso
                                 is_fp_type (Term.type_of term) then
                               #known_generation context term else 0
                             val result=if Term.is_abs term then
                                 !(#generation context)
                               else if Term.is_comb term then Int.max
                                 (own,Int.max (dependency (Term.rator term),
                                   dependency (Term.rand term))) else own
                           in dependencies:=Redblackmap.insert
                             (!dependencies,key,result); result end)
                    fun lookup term =
                      (ignore (#intern admission (Term.type_of term));
                       case index term of NONE => NONE
                       | SOME key => case Redblackmap.peek (!memo,key) of
                           NONE=>NONE | SOME (stamp,theorem)=>
                             if stamp= !(#generation context) orelse
                                dependency term<=stamp then SOME theorem
                             else NONE)
                    fun cached term theorem =
                      let val left=boolSyntax.lhs (Thm.concl theorem)
                      in if Portable.pointer_eq (term,left) then theorem
                        else if Term.is_var term orelse Term.is_const term then
                          Thm.TRANS (SmtSkeletonProve.checked_leaf_transport
                            (#intern admission) (#metadata admission)
                            term left) theorem
                        else
                          (SmtSkeletonProve.reanchor_cached_theorem term)
                          theorem
                      end
                    (* Recursive results retain the exact source children;
                       this kernel comparison sees only the new outer node. *)
                    val anchor = SmtSkeletonProve.anchor_left
                  in fn scalar => let
                    fun visit term =
                      case (lookup term
                          handle SmtSkeletonProve.REANCHOR_LIMIT =>
                            (diagnostic "normalizer order limit";
                             raise SmtSkeletonProve.REANCHOR_LIMIT)) of
                        SOME theorem =>
                          (cached term theorem
                           handle SmtSkeletonProve.REANCHOR_LIMIT =>
                             compute term)
                      | NONE => compute term
                    and compute term =
                      let
                        fun step term = SmtResource.or_else
                          (fn () => Conv.QCONV scalar term)
                          (fn () => Thm.REFL term)
                        val initial=step term
                        val after=boolSyntax.rhs (Thm.concl initial)
                        fun descend () =
                      let
                        val children =
                          if Term.is_comb term then
                            let val (operator,operand)=Term.dest_comb term
                            in anchor term (Thm.MK_COMB
                              (visit operator,visit operand)) end
                          else if Term.is_abs term then
                            let
                              val _ = #admit_abstraction admission
                                "dag-normalization-abstraction" term
                              val _ = SmtResource.term_children term
                              val (variable,body)=Term.dest_abs term
                            in anchor term (Thm.ABS variable (visit body)) end
                          else Thm.REFL term
                        val current=boolSyntax.rhs (Thm.concl children)
                        val changed = step current
                        val right=boolSyntax.rhs (Thm.concl changed)
                        val tail = if same current right then changed
                          else Thm.TRANS changed (visit right)
                      in Thm.TRANS children tail end
                        val theorem = if same term after then
                            descend ()
                          else Thm.TRANS initial (visit after)
                        val _ = case index term of NONE => ()
                          | SOME key =>
                            memo:=Redblackmap.insert (!memo,key,
                              (!(#generation context),theorem))
                      in theorem end
                  in visit end end
                val normalize_scalar =
                  (case !(#normalizer context) of SOME normalize => normalize
                   | NONE => let val normalize=new_normalizer ()
                       in #normalizer context:=SOME normalize; normalize end)
                    scalar
                val reduce = normalize_scalar
                fun normalize theorem = Thm.EQ_MP
                  (reduce (Thm.concl theorem)) theorem
                val facts = List.map normalize facts
                val _ = diagnostic "facts end"
                fun decide goal =
                  let
                    val complete=boolSyntax.list_mk_imp
                      (List.map Thm.concl facts,goal)
                    val conversion=reduce complete
                    val final=boolSyntax.rhs (Thm.concl conversion)
                    val proved=
                      (fn () => SmtReplayWordProgram.prove_in (#sat context)
                        (#hole context) complete (fn () =>
                          let val native=SmtReplayWordProgram.prepare_source
                                (#sat context) final
                          in fn () =>Thm.EQ_MP (Thm.SYM conversion)
                            (native ()) end)) ()
                  in Drule.LIST_MP facts proved end
                fun field_definition () =
                  let
                    val (value,actual_atom,encoding)=
                      value_definition_schema atom_theorem
                    val descriptor=SmtFpGraph.represent value
                    val represented= #representation descriptor
                    val computed=boolSyntax.rhs (Thm.concl represented)
                    val calculated=boolSyntax.rhs actual_atom
                    val (_,computed_fields)=boolSyntax.strip_comb computed
                    val (constructor,calculated_fields)=
                      boolSyntax.strip_comb calculated
                    val fields=computed_fields @ calculated_fields
                    val _=List.length computed_fields=3 andalso
                      List.length calculated_fields=3 orelse
                      raise Conv.UNCHANGED
                    val variables=ListPair.mapEq (fn (i,field)=>
                      #hole context (3000+i) (Term.type_of field))
                      (List.tabulate (6,fn i=>i),fields)
                    val schema=boolSyntax.mk_eq
                      (Term.list_mk_comb
                         (constructor,List.take (variables,3)),
                       Term.list_mk_comb
                         (constructor,List.drop (variables,3)))
                    val law= #field_law context schema
                      (fn () => SmtFpGraph.convert_atom schema)
                    val inserted=Thm.INST (ListPair.mapEq
                      (fn (variable,field)=>variable |-> field)
                      (variables,fields)) law
                    val field_lowering=SmtSkeletonProve.nodewise_exact_left
                      (boolSyntax.mk_eq (computed,calculated)) inserted
                    val head=Term.rator (Term.rator actual_atom)
                    val congruence=SmtSkeletonProve.nodewise_exact_left
                      actual_atom (Thm.MK_COMB
                        (Thm.MK_COMB (Thm.REFL head,represented),
                         Thm.REFL calculated))
                    val lowered=Thm.TRANS congruence field_lowering
                    val fact=decide (boolSyntax.rhs (Thm.concl lowered))
                    val value_fact=Thm.EQ_MP (Thm.SYM lowered) fact
                    val encoded_fact=Thm.EQ_MP encoding value_fact
                    val _= #remember context value_fact
                    val result=Drule.EQT_INTRO encoded_fact
                  in SmtSkeletonProve.exact_conclusion residue
                    (if atom_on_left then Thm.SYM result else result) end
              in
                (field_definition ()
                 handle Feedback.HOL_ERR _=>decide residue
                      | SmtFpGraph.Declined _=>decide residue
                      | SmtSkeletonProve.REANCHOR_LIMIT=>decide residue
                      | Conv.UNCHANGED=>decide residue)
              end
            else if shared_target then
              CPC_ProofReplay.prove_boolean_circuit implication
            else tautLib.TAUT_PROVE residue
          val assumptions = List.map Thm.ASSUME antecedents
          val residue_proved = Drule.LIST_MP assumptions proof
          val schematic = Thm.EQ_MP
            (Thm.SYM normalized) residue_proved
          val schematic = List.foldr
            (fn (fact, theorem) => Thm.DISCH fact theorem)
            schematic antecedents
          val substitutions = ListPair.mapEq
            (fn (source, variable) =>
              {redex = variable, residue = source})
            (!sources, source_variables)
          val instantiated = phase "z3-fp-packed-atom-instantiate"
            (Thm.INST substitutions) schematic
          val result = Drule.LIST_MP
            (List.map Lib.snd source_facts) instantiated
          val _ = source_order (Thm.concl result,target)=EQUAL orelse
            raise ERR "rewrite_fp_packed_atom"
              "abstracted proof endpoint mismatch"
          val exact=SmtSkeletonProve.exact_conclusion target result
          fun learn () =
            let
              val (_,_,instantiated)=value_definition_schema atom_theorem
              val true_atom=Drule.EQT_ELIM atom_theorem
              val encoded_fact=Thm.EQ_MP
                (if atom_on_left then exact else Thm.SYM exact) true_atom
              val representation=Thm.EQ_MP (Thm.SYM instantiated) encoded_fact
            in #remember context representation end
          val _=(learn () handle Feedback.HOL_ERR _=>()
                   | SmtFpGraph.Declined _=>()
                   | Conv.UNCHANGED=>())
          val _ = #remember context exact
        in exact end
      fun produce () =
        (known_bridge ()
         handle Feedback.HOL_ERR _=>convert ()
              | SmtFpGraph.Declined _=>convert ()
              | Conv.UNCHANGED=>convert ())
    in
      if shared_target then
        let
          val maximum = SmtResource.max_skeleton_replay_dag_nodes
          val _ = SmtResource.check_nodes "rewrite_fp_packed_atom"
            SmtResource.dag_nodes_up_to maximum schematic_target
        in SmtResource.with_resource_step_time
          "Skeleton" "z3-rewrite-fp-packed-atom"
          (fn () => produce ()) () end
      else SmtResource.with_resource_step_time
        "FloatingPoint" "z3-rewrite-fp-packed-atom"
        (fn target =>
          (SmtResource.check_nodes "rewrite_fp_packed_atom"
             SmtResource.term_nodes_up_to
             SmtResource.max_bitblast_term_nodes target;
           produce ())) schematic_target
    end

  fun rewrite_fp_packed_atom_in context target =
    rewrite_fp_packed_atom_internal false context target

  fun rewrite_fp_packed_atom target =
    rewrite_fp_packed_atom_in (new_fp_context ()) target

  (* A Z3 definition axiom may be a shared Boolean circuit over word
     operations.  Normalize those operations by checked word theorems, then
     replay the remaining propositional circuit with a checked SAT proof.
     This keeps shared bit-vector structure intact instead of repeatedly
     splitting the same conditional branches. *)
  fun def_axiom_word_circuit target =
    let
      val _ = SmtResource.check_nodes "def_axiom_word_circuit"
        SmtResource.dag_nodes_up_to SmtResource.max_skeleton_replay_dag_nodes
        target
      val _ = Library.term_contains_type wordsSyntax.is_word_type target orelse
        raise ERR "def_axiom_word_circuit"
          "goal is outside the bounded word-circuit domain"
    in
      SmtResource.with_resource_step_time "BitVector"
        "z3-def-axiom-word-circuit"
        (fn target =>
          if CPC_ProofReplay.compact_word_target target then
            SmtWordGraph.prove_with_node_conversion
              (CPC_ProofReplay.word_circuit_node_conversion ()) target
          else let
            val normalized = SmtWordGraph.normalize target
            val residue = boolSyntax.rhs (Thm.concl normalized)
            val circuit =
              CPC_ProofReplay.prove_boolean_circuit residue
            val theorem = Thm.EQ_MP (Thm.SYM normalized) circuit
            val _ = Term.aconv (Thm.concl theorem) target orelse
              raise ERR "def_axiom_word_circuit"
                "normalized proof endpoint mismatch"
          in theorem end) target
    end

  (* Laws over operand objects for clause and rewrite shapes that the set
     simplifier, the case split and rewrite(19)'s simplifier prove by
     walking their operands as trees.  One classification reads the
     disjunction spine and a fixed number of nodes per literal and picks
     the one law that can apply; a miss raises once and the rung's own
     procedure runs as before.  Every instance is a step that procedure
     proves, with the same conclusion and no hypothesis. *)
  fun no_operand_law () = raise ERR "operand_law" "shape has no law"

  (* Shape tests that read a fixed number of nodes and raise nothing *)
  fun applied_const constant term =
    Term.is_comb term andalso Term.same_const constant (Term.rator term)
  fun binary_const constant term =
    Term.is_comb term andalso applied_const constant (Term.rator term)
  fun is_conditional term =
    Term.is_comb term andalso binary_const boolSyntax.conditional
      (Term.rator term)

  val cond_clauses_law = Library.conditional_clauses_law
  val guarded_branch = Library.guarded_conditional_branch
  val cond_id_law = Library.specialised_law boolTheory.COND_ID
  val imp_disj_law = Library.specialised_law boolTheory.IMP_DISJ_THM
  val disj_eq_imp_law = Library.specialised_law boolTheory.DISJ_EQ_IMP
  val disj_comm_law = Library.specialised_law boolTheory.DISJ_COMM
  val int_ge_law = Library.specialised_law integerTheory.int_ge
  val real_ge_law = Library.specialised_law realTheory.real_ge

  (* For an equation I = v or v = I where I is a conditional: whether I is
     the left side, I, and v.  The left side wins when both are. *)
  fun conditional_sides equation =
    let val (left, right) = boolSyntax.dest_eq equation in
      if is_conditional left then (true, left, right)
      else if is_conditional right then (false, right, left)
      else no_operand_law ()
    end

  (* The equation from |- I = v, on the side [conditional_sides] found *)
  fun oriented left theorem = if left then theorem else Thm.SYM theorem

  (* l1 \/ ... \/ ln as [l1, ..., ln] *)
  fun clause_literals clause =
    if binary_const boolSyntax.disjunction clause then
      Term.rand (Term.rator clause) :: clause_literals (Term.rand clause)
    else [clause]

  (* |- l1 \/ ... \/ ln from |- li, i = [index] + 1 *)
  fun disjoin clause index theorem =
    if index > 0 then
      Thm.DISJ2 (Term.rand (Term.rator clause))
        (disjoin (Term.rand clause) (index - 1) theorem)
    else if binary_const boolSyntax.disjunction clause then
      Thm.DISJ1 theorem (Term.rand clause)
    else theorem

  val empty_applied = Drule.GEN_ALL pred_setTheory.EMPTY_applied

  (* A literal that holds by a set law: UNIV a or ~EMPTY a, the forms of
     Z3's select on the parsed universe and empty set. *)
  fun set_literal literal =
    if applied_const pred_setSyntax.univ_tm literal then
      SOME (fn () =>
        Drule.ISPEC (Term.rand literal) pred_setTheory.UNIV_applied)
    else if applied_const boolSyntax.negation literal andalso
      applied_const pred_setSyntax.empty_tm (Term.rand literal)
    then
      SOME (fn () =>
        Drule.EQF_ELIM (Drule.ISPEC (Term.rand (Term.rand literal))
          empty_applied))
    else NONE

  (* ~g1 \/ g2 \/ ... \/ (I = v): the guard literals select a branch of
     the nested conditional I that is v.  A literal ~g selects the then
     branch of a guard g, assumed as g; a literal g selects the else
     branch, assumed as ~g. *)
  fun guarded_path_clause clause literals =
    let
      val guards = List.take (literals, List.length literals - 1)
      val (left, conditional, value) =
        conditional_sides (List.last literals)
      fun selector guard =
        let
          fun find [] = no_operand_law ()
            | find (literal :: rest) =
                if Term.aconv literal guard then (literal, false)
                else if applied_const boolSyntax.negation literal andalso
                  Term.aconv (Term.rand literal) guard
                then (literal, true)
                else find rest
        in
          find guards
        end
      (* |- I = branch and the literals assumed in their then role *)
      fun path current then_literals =
        let
          val (literal, positive) =
            selector (Term.rand (Term.rator (Term.rator current)))
          val step = guarded_branch positive current
          val then_literals =
            if positive then literal :: then_literals else then_literals
          val branch = boolSyntax.rhs (Thm.concl step)
        in
          if Term.aconv branch value then (step, then_literals)
          else if is_conditional branch then
            let val (rest, then_literals) = path branch then_literals in
              (Thm.TRANS step rest, then_literals)
            end
          else no_operand_law ()
        end
      val (theorem, then_literals) = path conditional []
      fun discharge (literal, theorem) =
        if List.exists (fn used => Portable.pointer_eq (used, literal))
             then_literals
        then
          let val guard = Term.rand literal in
            Thm.EQ_MP
              (Library.law_specl imp_disj_law
                 [guard, Thm.concl theorem])
              (Thm.DISCH guard theorem)
          end
        else
          Thm.EQ_MP
            (Thm.SYM (Library.law_specl disj_eq_imp_law
               [literal, Thm.concl theorem]))
            (Thm.DISCH (boolSyntax.mk_neg literal) theorem)
    in
      List.foldr discharge (oriented left theorem) guards
    end

  (* (I = x) \/ (I = y) for I = (if c then x else y), in either order and
     orientation *)
  fun conditional_both_clause clause first second =
    let
      val (first_left, conditional, first_value) =
        conditional_sides first
      val (second_left, other, second_value) = conditional_sides second
      val _ = Term.aconv conditional other orelse no_operand_law ()
      val (guard, x, y) = boolSyntax.dest_cond conditional
      val then_first =
        if Term.aconv first_value x andalso Term.aconv second_value y
        then true
        else if Term.aconv first_value y andalso Term.aconv second_value x
        then false
        else no_operand_law ()
      fun case_theorem positive =
        if positive = then_first then
          Thm.DISJ1
            (oriented first_left (guarded_branch positive conditional))
            second
        else
          Thm.DISJ2 first
            (oriented second_left (guarded_branch positive conditional))
    in
      Thm.DISJ_CASES (Drule.ISPEC guard boolTheory.EXCLUDED_MIDDLE)
        (case_theorem true) (case_theorem false)
    end

  (* (if T then x else y) = x, (if F then x else y) = y,
     (if c then x else x) = x and (if c then T else F) = c, either
     orientation *)
  fun conditional_law equation =
    let
      val (left, conditional, value) = conditional_sides equation
      val (guard, x, y) = boolSyntax.dest_cond conditional
      val theorem =
        if Term.same_const guard boolSyntax.T andalso Term.aconv x value then
          Thm.CONJUNCT1 (Library.law_specl cond_clauses_law [x, y])
        else if Term.same_const guard boolSyntax.F andalso
          Term.aconv y value
        then Thm.CONJUNCT2 (Library.law_specl cond_clauses_law [x, y])
        else if Term.aconv x y andalso Term.aconv x value then
          Library.law_specl cond_id_law [guard, x]
        else if Term.same_const x boolSyntax.T andalso
          Term.same_const y boolSyntax.F andalso Term.aconv guard value
        then Drule.ISPEC guard boolTheory.bool_case_ID
        else no_operand_law ()
    in
      oriented left theorem
    end

  fun def_axiom_operand_law clause =
    let
      val literals = clause_literals clause
      fun set_law _ [] = NONE
        | set_law index (literal :: rest) =
            case set_literal literal of
              SOME law => SOME (index, law)
            | NONE => set_law (index + 1) rest
      fun equation_with_conditional literal =
        binary_const boolSyntax.equality literal andalso
        (is_conditional (Term.rand literal) orelse
         is_conditional (Term.rand (Term.rator literal)))
    in
      case set_law 0 literals of
        SOME (index, law) => disjoin clause index (law ())
      | NONE =>
          case literals of
            [equation] => conditional_law equation
          | [first, second] =>
              if equation_with_conditional first andalso
                equation_with_conditional second
              then
                conditional_both_clause clause first second
              else guarded_path_clause clause literals
          | _ => guarded_path_clause clause literals
    end

  (* rewrite(19): the conditional laws above; T = (x <= x) and x >= x
     over integers and reals; p /\ q and p \/ q = v by a unit or
     idempotence clause; (p ==> q) = (~p \/ q) or (q \/ ~p) under
     negations of both sides; either orientation *)
  fun rewrite_operand_law equation =
    let
      val (left, right) = boolSyntax.dest_eq equation
      fun reflexive_order term =
        let
          val (le, refl, ge) =
            if binary_const intSyntax.leq_tm term then
              (true, integerTheory.INT_LE_REFL, int_ge_law)
            else if binary_const intSyntax.geq_tm term then
              (false, integerTheory.INT_LE_REFL, int_ge_law)
            else if binary_const realSyntax.leq_tm term then
              (true, realTheory.REAL_LE_REFL, real_ge_law)
            else if binary_const realSyntax.geq_tm term then
              (false, realTheory.REAL_LE_REFL, real_ge_law)
            else no_operand_law ()
          val x = Term.rand (Term.rator term)
          val _ = Term.aconv x (Term.rand term) orelse no_operand_law ()
          val reflexive = Drule.ISPEC x refl
        in
          if le then reflexive
          else Thm.EQ_MP (Thm.SYM (Library.law_specl ge [x, x])) reflexive
        end
      (* T op p, p op T, F op p, p op F and p op p: the conjuncts of
         AND_CLAUSES and OR_CLAUSES in that order *)
      fun connective term value =
        let
          val law =
            if binary_const boolSyntax.conjunction term then
              boolTheory.AND_CLAUSES
            else boolTheory.OR_CLAUSES
          val a = Term.rand (Term.rator term)
          val b = Term.rand term
          val (index, p) =
            if Term.same_const a boolSyntax.T then (0, b)
            else if Term.same_const b boolSyntax.T then (1, a)
            else if Term.same_const a boolSyntax.F then (2, b)
            else if Term.same_const b boolSyntax.F then (3, a)
            else if Term.aconv a b then (4, a)
            else no_operand_law ()
          val theorem =
            List.nth (Drule.CONJUNCTS (Drule.ISPEC p law), index)
        in
          if Term.aconv (boolSyntax.rhs (Thm.concl theorem)) value then
            theorem
          else no_operand_law ()
        end
      fun is_connective term =
        binary_const boolSyntax.conjunction term orelse
        binary_const boolSyntax.disjunction term
      (* |- term = value *)
      fun side term value =
        if is_connective term then connective term value
        else if Term.same_const value boolSyntax.T then
          Drule.EQT_INTRO (reflexive_order term)
        else no_operand_law ()
      fun is_negation term = applied_const boolSyntax.negation term
      fun is_implication term =
        binary_const boolSyntax.implication term orelse
        is_negation term andalso is_implication (Term.rand term)
      (* |- term = value for an implication [term] and a disjunction
         [value] in either order, as canonical orientation leaves it *)
      fun implication term value =
        let
          val theorem = Library.law_specl imp_disj_law
            [Term.rand (Term.rator term), Term.rand term]
          val disjunction = boolSyntax.rhs (Thm.concl theorem)
          val commuted = Library.law_specl disj_comm_law
            [Term.rand (Term.rator disjunction), Term.rand disjunction]
        in
          if Term.aconv disjunction value then theorem
          else if Term.aconv (boolSyntax.rhs (Thm.concl commuted)) value
          then Thm.TRANS theorem commuted
          else no_operand_law ()
        end
      fun disjunctive left right =
        if is_negation left andalso is_negation right then
          Thm.AP_TERM (Term.rator left)
            (disjunctive (Term.rand left) (Term.rand right))
        else if binary_const boolSyntax.implication left then
          implication left right
        else Thm.SYM (implication right left)
    in
      if is_conditional left orelse is_conditional right then
        conditional_law equation
      else if is_implication left orelse is_implication right then
        disjunctive left right
      else if is_connective left orelse Term.same_const right boolSyntax.T
      then side left right
      else Thm.SYM (side right left)
    end

  fun def_axiom_case_split target =
    Tactical.TAC_PROOF (([], target),
      Tactical.THEN
        (Tactical.REPEAT Tactic.COND_CASES_TAC,
         bossLib.ASM_SIMP_TAC boolSimps.bool_ss
           [boolTheory.EQ_SYM_EQ]))

  fun def_axiom_word_circuit_route target =
    (profile "def-axiom(2)(word-circuit)"
      def_axiom_word_circuit target)
    handle Conv.UNCHANGED =>
      raise ERR "def_axiom_word_circuit_route"
        "word normalization left the goal unchanged"

  (* Recognize the propositional grammar over the shared input, including
     leaf types. Theory terms stay with their existing replay methods. *)
  fun is_propositional_circuit target =
    let
      exception OutsideGrammar
      fun children _ node =
        if Term.is_var node andalso Term.type_of node = Type.bool then []
        else case SmtSkeletonProve.skeleton_children node of
          SOME operands => operands
        | NONE => raise OutsideGrammar
    in
      (ignore (SmtResource.walk_dag children ignore (fn _ => true) target);
       true)
      handle OutsideGrammar => false
    end

  fun def_axiom_resimplify state target =
    let
      (* The original proof cache compares whole terms. Its optional
         lookup may unpack the very sharing this retry has recovered.
         Keep the invocation's already checked entries for ordinary work. *)
      fun retry () =
        let
          val equality = SmtReplayCanon.share_conv target
          val shared = boolSyntax.rhs (Thm.concl equality)
          val cache = current_def_axiom_cache ()
          fun suspend () = let val saved = !cache in cache:=NONE;saved end
          val theorem =
            Portable.bracket suspend (fn saved => cache:=saved)
              (fn _ => def_axiom_skeleton_prove state shared)
            handle Feedback.HOL_ERR error =>
              if SmtResource.is_limit error andalso
                 Feedback.top_function_of error = "admitted_def_axiom_measure"
              then
                (profile "def-axiom(4)(propositional-circuit)"
                   SmtSkeletonProve.propositional_prove shared
                 handle Feedback.HOL_ERR _ => raise Feedback.HOL_ERR error)
              else raise Feedback.HOL_ERR error
        in Thm.EQ_MP (Thm.SYM equality) theorem end
      fun native () = SmtArrayProve.set_simp_prove target
    in
      if is_propositional_circuit target andalso
         not (Option.isSome (SmtReplayImport.bounded_raw_size
           SmtResource.max_bv_replay_term_nodes target)) then
        SmtResource.or_else
          (fn () => profile "def-axiom(3)(shared-propositional)" retry ())
          native
      else native ()
    end

  fun def_axiom_legacy_fallback set_fallback state t =
    SmtResource.or_else
      (fn () =>
        (state, profile "def-axiom(1e)(guarded-conditional)"
          (SmtResource.with_resource_step_time "Skeleton" "z3-def-axiom"
            def_axiom_guarded_conditional) t))
      (fn () =>
    SmtResource.or_else
      (fn () => (state, def_axiom_word_circuit_route t))
      (fn () =>
    (* or (or ... p ...) (not p) *)
    (* or (or ... (not p) ...) p *)
    (* This looks only at the disjunction spine, so it comes before the
       simplifier, which walks the clause as a tree: a clause over a shared
       Boolean circuit can have a few thousand distinct subterms and more
       than 10^8 occurrences of them. *)
    SmtResource.or_else
      (fn () => (state, Library.gen_excluded_middle t))
      (fn () =>
    (* Array-encoded Set literals appear in Z3's Tseitin clauses as a
       select of the parsed EMPTY/UNIV predicate.  Normalize those recorded
       const-array forms before the propositional def-axiom cases below. *)
    SmtResource.or_else
      (fn () => (state, def_axiom_operand_law t
         handle Feedback.HOL_ERR _ => set_fallback t))
      (fn () =>
    (* ~ALL_DISTINCT [x; y; z] \/ x <> y /\ x <> z /\ y <> z *)
    (* ~(ALL_DISTINCT [x; y; z] /\ T) \/ x <> y /\ x <> z /\ y <> z *)
    SmtResource.or_else
      (fn () =>
    let
      val (l, r) = boolSyntax.dest_disj t
      val all_distinct = boolSyntax.dest_neg l
      val all_distinct_th = ALL_DISTINCT_CONV all_distinct
        handle Feedback.HOL_ERR _ =>
          let
            val all_distinct = Lib.fst (boolSyntax.dest_conj all_distinct)
            val all_distinct_th = ALL_DISTINCT_CONV all_distinct
          in
            Thm.TRANS (Thm.SPEC all_distinct AND_T) all_distinct_th
          end
      (* get rid of parentheses *)
      val l_eq_r = Thm.TRANS all_distinct_th (Drule.CONJUNCTS_AC
        (boolSyntax.rhs (Thm.concl all_distinct_th), r))
    in
      (state, Drule.IMP_ELIM (Lib.fst (Thm.EQ_IMP_RULE l_eq_r)))
    end)
      (fn () => (state, def_axiom_case_split t))))))

  fun z3_def_axiom (state : state, t) =
    (* Prove the small gate clause before inspecting its potentially large
       Boolean inputs.  Only the bounded template is specialized.  The
       frontier reads the literals and the immediate arguments of one
       connective, counting each step against its spine bound, and keeps
       those arguments as opaque atoms, so it needs no admission on the size
       of the clause. *)
    let
      fun frontier keep_negated_disjunctions () =
        (state, profile "def-axiom(0)(clause-frontier)"
          (SmtResource.with_resource_step_time "Skeleton" "z3-def-axiom"
            (def_axiom_clause_frontier keep_negated_disjunctions state
               max_def_axiom_boolean_spine_nodes)) t)
      fun legacy_fallback () =
        def_axiom_legacy_fallback SmtArrayProve.set_simp_prove state t
      fun last_frontier () =
        legacy_fallback () handle error as Feedback.HOL_ERR _ =>
          SmtResource.or_else (frontier true) (fn () => raise error)
      (* If the old size admission refused the clause, there is no earlier
         proof to retain. The extended frontier can still prove its small
         schema without asking the Set simplifier to traverse the inputs. *)
      fun retry detail =
        if SmtResource.is_limit detail andalso
           Feedback.top_function_of detail = "admitted_def_axiom_measure"
        then SmtResource.or_else (frontier true) (fn () =>
          def_axiom_legacy_fallback (def_axiom_resimplify state) state t)
        else last_frontier ()
    in
      SmtResource.or_else (frontier false)
        (fn () =>
           (state, profile "def-axiom(1)(bounded)"
             (def_axiom_skeleton_prove state) t)
           handle DEF_AXIOM_STRUCTURAL_UNEXPECTED exn => raise exn
                | Feedback.HOL_ERR detail => retry detail)
    end

  (* With only variable applications in the operand, bool_ss has no
     rewrites inside it. Prove the same quantified equality over a Boolean
     variable and instantiate that proof without simplifying the body. *)
  val unused_binder_schemas = ThreadCell.new (fn () =>
    (simpLib.SIMP_PROVE boolSimps.bool_ss [] ``(!v:'a. p) = p``,
     simpLib.SIMP_PROVE boolSimps.bool_ss [] ``(?v:'a. p) = p``))

  fun variable_applications term =
    let
      val seen = SmtPointerTable.new
        {hint = SmtResource.pointer_code, initial = 31, plateau = 4093}
      fun visit term =
        if Term.is_comb term then
          SmtPointerTable.memo seen term (fn () =>
            let val (operator, argument) = Term.dest_comb term in
              visit operator andalso visit argument
            end)
        else Term.is_var term
    in visit term end

  fun unused_binder_instance t =
    let
      val (left, right) = boolSyntax.dest_eq t
      val (binder, abstraction) = Term.dest_comb left
      val (forall_schema, exists_schema) = !(unused_binder_schemas ())
      val schema =
        if Term.same_const binder boolSyntax.universal then forall_schema
        else if Term.same_const binder boolSyntax.existential then exists_schema
        else raise ERR "unused_binder_instance" "not a quantifier"
      val bound = Lib.fst (Type.dom_rng (Term.type_of abstraction))
      val schema = Thm.INST_TYPE [Type.alpha |-> bound] schema
      val instance = Thm.INST [boolSyntax.rhs (Thm.concl schema) |-> right] schema
    in
      Thm.EQ_MP (Thm.ALPHA (Thm.concl instance) t) instance
    end

  (* Size steers larger variable applications to a checked binder instance.
     The original simplifier remains available when the instance declines. *)
  val unused_binder_instance_threshold = 64

  (* Unused binders can occur beneath retained, used binders. *)
  fun z3_elim_unused (state, t) =
    let
      fun original () = simpLib.SIMP_PROVE boolSimps.bool_ss [] t
      val large_variable_application =
        (let
           val right = boolSyntax.rhs t
         in
           Term.is_comb right andalso
           let val (operator, argument) = Term.dest_comb right in
             Term.is_var operator andalso Term.is_comb argument andalso
             SmtResource.term_nodes_up_to unused_binder_instance_threshold
               argument > unused_binder_instance_threshold andalso
             variable_applications argument
           end
         end handle Feedback.HOL_ERR _ => false)
      val theorem =
        if large_variable_application then
          unused_binder_instance t handle Feedback.HOL_ERR _ => original ()
        else original ()
    in (state, theorem) end
    handle Conv.UNCHANGED =>
      raise ERR "z3_elim_unused" "unused-binder equality did not simplify"

  (* introduces a local hypothesis (which must be discharged by
     'z3_lemma' at some later point in the proof) *)
  fun z3_hypothesis_theorem_with
      free_variable_present char_domain char_prove assume t =
    let
      fun fallback () = assume t
      val open_hypothesis = free_variable_present t
    in
      if open_hypothesis then fallback ()
      else
        let
          val character_domain = char_domain t
        in
          if character_domain then
            SmtResource.or_else
              (fn () => char_prove t)
              fallback
          else fallback ()
        end
    end

  fun z3_hypothesis_theorem t =
    z3_hypothesis_theorem_with
      replay_has_free_variables SmtStringProve.char_word_expansion_domain
      SmtStringProve.char_prove Thm.ASSUME t

  fun z3_hypothesis (state, t) =
      (state, z3_hypothesis_theorem t)

  (* `apply-def` unfolds a name introduced by `intro-def`.

     Z3 documents this rule as deriving ``F ~ n`` from a proof that ``n`` is a
     name for ``F``.  This parser represents equivalence modulo naming (``~``)
     as HOL equality. The introduction has already been checked using the
     registered definition hypotheses. *)
  fun z3_apply_def (state, thm, t) =
  let
    fun oriented_def def =
      let
        val def_thm = Thm.ASSUME def
      in
        if Thm.concl def_thm ~~ t then
          def_thm
        else
          let val sym_def_thm = Thm.SYM def_thm
          in
            if Thm.concl sym_def_thm ~~ t then
              sym_def_thm
            else
              raise ERR "z3_apply_def" "definition has wrong orientation"
          end
      end
    val def_thm =
      if Thm.concl thm ~~ t then thm
      else Lib.tryfind oriented_def (HOLset.listItems (Thm.hypset thm))
           handle Feedback.HOL_ERR _ => SmtStepProve.prove [thm] t
  in
    (state, def_thm)
  end

  (*   ... |- ~p
     ------------
     ... |- p = F *)
  fun z3_iff_false (state, thm, _) =
    (state, Drule.EQF_INTRO thm)

  (*   ... |- p
     ------------
     ... |- p = T *)
  fun z3_iff_true (state, thm, _) =
    (state, Thm.MP (Thm.SPEC (Thm.concl thm) VALID_IFF_TRUE) thm)

  val intro_def_cond_law =
    Library.specialised_law HolSmtTheory.z3_intro_def_cond

  fun z3_intro_def (state : state, target) =
    let
      val stated = case Termtab.lookup (#named_definitions state) target of
          SOME equations => equations
        | NONE =>
            raise ERR "z3_intro_def" "no stated definition of a proof name"
      val known = #definition_hyps state
      fun other_claim () =
        let
          val equations =
            definition_closure state (replay_free_variables target)
          val assumptions = List.map Thm.ASSUME equations
          fun normalize () =
            let
              val conversion = Library.checked_definition_rewrite_conv
                assumptions target
              val result = boolSyntax.rhs (Thm.concl conversion)
              val proof = case Lib.total boolSyntax.dest_eq result of
                  SOME (lhs, rhs) =>
                    if Term.aconv lhs rhs then Thm.ALPHA lhs rhs
                    else SmtStepProve.prove [] result
                | NONE => SmtStepProve.prove [] result
            in Thm.EQ_MP (Thm.SYM conversion) proof end
        in normalize ()
           handle Conv.UNCHANGED => SmtStepProve.prove assumptions target
        end
      fun prove definition =
      let
        val (binders, body) = boolSyntax.strip_forall target
        val applied = List.foldl (fn (variable, theorem) =>
          (Conv.RIGHT_CONV_RULE (Conv.TRY_CONV Thm.BETA_CONV)
            (Thm.AP_THM theorem variable))) definition binders
        val (name, value) = boolSyntax.dest_eq (Thm.concl applied)

        (* Prove the clause structure without opening the formula that the
           name stands for, or the guard and equalities of a conditional. *)
        fun atom term =
          if boolSyntax.is_neg term then atom (boolSyntax.dest_neg term)
          else term
        fun propositional atoms premise =
          let
            val names =
              List.map (fn atom => (atom, Term.genvar Type.bool)) atoms
            fun abstract term =
              case List.find (fn (atom, _) => Term.aconv term atom) names of
                SOME (_, variable) => variable
              | NONE =>
                  case SmtSkeletonProve.skeleton_children term of
                    SOME [] => term
                  | SOME children => Term.list_mk_comb
                      (#1 (boolSyntax.strip_comb term),
                       List.map abstract children)
                  | NONE => raise ERR "z3_intro_def" "not a definition clause"
            val implication = boolSyntax.mk_imp
              (abstract (Thm.concl premise), abstract body)
            val theorem = SmtSkeletonProve.propositional_prove_in
              (#frontier_context state) implication
            val concrete = Thm.INST (List.map (fn (atom, variable) =>
              {redex = variable, residue = atom}) names) theorem
          in Thm.MP concrete premise end
        fun conditional () =
          let
            val (guard, yes, no) = boolSyntax.dest_cond value
            val clause_law = Thm.MP
              (Library.law_specl intro_def_cond_law [name, guard, yes, no])
              applied
            val atoms = [atom guard, boolSyntax.mk_eq (name, yes),
              boolSyntax.mk_eq (yes, name), boolSyntax.mk_eq (name, no),
              boolSyntax.mk_eq (no, name)]
          in propositional atoms clause_law end
        fun direct () =
          let
            val body_thm =
              if Term.aconv (Thm.concl applied) body then applied
              else if Term.aconv (boolSyntax.mk_eq (value, name)) body then
                Thm.SYM applied
              else if Term.type_of name = Type.bool then
                (propositional [name, atom value] applied
                 handle Feedback.HOL_ERR _ => conditional ())
              else conditional ()
          in List.foldr (fn (variable, theorem) => Thm.GEN variable theorem)
               body_thm binders
          end
        fun fallback () = SmtStepProve.prove [definition] target
      in direct ()
        handle Feedback.HOL_ERR _ => fallback ()
      end
      val theorem =
        case List.find (fn equation => HOLset.member (known, equation))
          stated of
          SOME equation => prove (Thm.ASSUME equation)
        | NONE => other_claim ()
    in (state, theorem) end

  fun literal_polarity term =
    let
      fun strip negative term =
        case Lib.total boolSyntax.dest_neg term of
          SOME body => strip (not negative) body
        | NONE => (negative,term)
    in strip false term end

  val double_negation = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES

  fun normalized_literal term =
    case Lib.total boolSyntax.dest_neg term of
      SOME rest =>
        (case Lib.total boolSyntax.dest_neg rest of
           SOME body => Thm.TRANS (Thm.SPEC body double_negation)
             (normalized_literal body)
         | NONE => Thm.REFL term)
    | NONE => Thm.REFL term

  (* Keep compound literals intact while removing double negation on the
     clause spine. The conversion retains the parsed input endpoint. *)
  fun normalized_clause term =
    let
      val memo = SmtReplayCanon.new_pointer_table ()
      fun clause term = SmtPointerTable.memo memo term (fn () =>
        let val bridge = normalized_literal term
            val residue = boolSyntax.rhs (Thm.concl bridge)
        in case Lib.total boolSyntax.dest_disj residue of
             NONE => bridge
           | SOME (left,right) =>
               let
                 val connective = Term.rator (Term.rator residue)
                 val applied = Thm.AP_TERM connective (clause left)
                 val proved = Thm.MK_COMB (applied,clause right)
                 val aligned =
                   SmtSkeletonProve.nodewise_exact_left residue proved
               in Thm.TRANS bridge aligned end
        end)
    in clause term end

  fun normalized_unit_resolution (premises,target) =
    let
      val conversion = normalized_clause target
      val normalized = List.map (Conv.CONV_RULE normalized_clause) premises
      val residue = boolSyntax.rhs (Thm.concl conversion)
      val compare = SmtSkeletonProve.new_semantic_order ()
      val proof =
        case List.find (fn theorem =>
          compare (Thm.concl theorem,residue) = EQUAL) normalized of
          SOME theorem => SmtSkeletonProve.exact_conclusion residue theorem
        | NONE => unit_resolution (normalized,residue)
    in Thm.EQ_MP (Thm.SYM conversion) proof end

  fun clause_lemma_from_hypotheses premise target =
    let
      val conversion = normalized_clause target
      val residue = boolSyntax.rhs (Thm.concl conversion)
      val denial = Thm.ASSUME (boolSyntax.mk_neg residue)
      fun discharge (hypothesis,(used,proof)) =
        let
          val law = normalized_clause hypothesis
          val literal = boolSyntax.rhs (Thm.concl law)
          val (negative,atom) =
            case Lib.total boolSyntax.dest_neg literal of
              SOME atom => (true,atom)
            | NONE => (false,boolSyntax.mk_neg literal)
          val implication =
            normalized_unit_resolution ([Thm.ASSUME atom],residue)
          val falsehood = Thm.MP denial implication
          val consequence = if negative then
              Thm.NOT_INTRO (Thm.DISCH atom falsehood)
            else Thm.CCONTR literal falsehood
          val exact = Thm.EQ_MP (Thm.SYM law) consequence
        in (true,Drule.PROVE_HYP exact proof) end
        handle Feedback.HOL_ERR _ => (used,proof)
      val (used,proof) = List.foldl discharge (false,premise) (Thm.hyp premise)
    in if used then
         Thm.EQ_MP (Thm.SYM conversion) (Thm.CCONTR residue proof)
       else raise ERR "clause_lemma_from_hypotheses" "no discharged hypothesis"
    end

  (*  [l1, ..., ln] |- F
     --------------------
     |- ~l1 \/ ... \/ ~ln

     'z3_lemma' could be implemented (essentially) by a single call to
     'TAUT_PROVE'.  The (less general) implementation below, however,
     is considerably faster. *)
  fun z3_lemma (state : state, thm, t) =
  let
    val hypotheses = Thm.hyp thm
    fun doubled term = boolSyntax.is_neg term andalso
      boolSyntax.is_neg (boolSyntax.dest_neg term)
    fun doubled_complement literal = boolSyntax.is_neg literal andalso
      doubled (boolSyntax.dest_neg literal)
    (* Follow the right clause spine and keep grouped left literals. *)
    fun needs_alignment clause =
      doubled_complement clause orelse
      (case satCommonTools.dest_disjunction clause of
         SOME (left,right) =>
           doubled_complement left orelse needs_alignment right
       | NONE => false)
    fun new_alignment () =
      let
        val scoped = List.filter (fn hypothesis =>
          not (HOLset.member (#definition_hyps state,hypothesis) orelse
               HOLset.member (#asserted_hyps state,hypothesis))) hypotheses
        val atom_order = SmtSkeletonProve.new_semantic_order ()
        val literal_order = Lib.pair_compare (Lib.bool_compare,atom_order)
        val by_literal = Susp.delay (fn () =>
          List.foldl (fn (hypothesis,groups) =>
            Redblackmap.insertWith (fn (old,new) => new @ old)
              (groups,literal_polarity hypothesis,[hypothesis]))
            (Redblackmap.mkDict literal_order) scoped)
        (* Move only present, equivalent scoped hypotheses to the exact
           complement used by the legacy disjunction proof. *)
        fun align term proof =
          case Redblackmap.peek
                 (Susp.force by_literal,literal_polarity term) of
            NONE => proof
          | SOME matching =>
              let
                val existing = Thm.hypset proof
                val different = List.filter (fn hypothesis =>
                  HOLset.member (existing,hypothesis) andalso
                  atom_order (hypothesis,term) <> EQUAL) matching
                fun restore proven (hypothesis,result) =
                  let
                    val conversion = normalized_literal hypothesis
                    val normalized = boolSyntax.rhs (Thm.concl conversion)
                    val aligned =
                      SmtSkeletonProve.exact_conclusion normalized proven
                    val supplied = Thm.EQ_MP (Thm.SYM conversion) aligned
                  in Drule.PROVE_HYP supplied result end
              in
                if null different then proof
                else
                  let val proven =
                    Conv.CONV_RULE normalized_literal (Thm.ASSUME term)
                  in List.foldl (restore proven) proof different end
              end
      in align end
    val align_complements =
      if List.exists doubled hypotheses orelse needs_alignment t
      then new_alignment () else Lib.K Lib.I
    fun prove_literal maybe_no_hyp (th, lit) =
    let
      val (is_neg, neg_lit) = (true, boolSyntax.dest_neg lit)
        handle Feedback.HOL_ERR _ => (false, boolSyntax.mk_neg lit)
      val th = align_complements neg_lit th
    in
      if maybe_no_hyp orelse HOLset.member (Thm.hypset th, neg_lit) then
        let
          val concl = Thm.concl th
          val th1 = Thm.DISCH neg_lit th
          val p = Term.mk_var ("p", Type.bool)
          val q = Term.mk_var ("q", Type.bool)
        in
          if is_neg then (
            if Feq concl then
              (* [...] |- ~neg_lit *)
              Thm.NOT_INTRO th1
            else
              (* [...] |- ~neg_lit \/ concl *)
              Thm.MP (Thm.INST [p |-> neg_lit, q |-> concl] IMP_DISJ_1) th1
          ) else
            if Feq concl then
              (* [...] |- lit *)
              Thm.MP (Thm.SPEC lit IMP_FALSE) th1
            else
              (* [...] |- lit \/ concl *)
              Thm.MP (Thm.INST [p |-> lit, q |-> concl] IMP_DISJ_2) th1
        end
      else
        raise ERR "z3_lemma" ""
    end
    fun prove (th, disj) =
      prove_literal false (th, disj)
        handle Feedback.HOL_ERR _ =>
          let
            val (l, r) = boolSyntax.dest_disj disj
          in
            (* We do NOT break 'l' apart recursively (because that would be
               slightly tricky to implement, and require associativity of
               disjunction).  Thus, 't' must be parenthesized to the right
               (e.g., "l1 \/ (l2 \/ l3)"). *)
            prove_literal true (prove (th, r), l)
          end
  in
    (state, prove (thm, t))
  end
  handle failure as Feedback.HOL_ERR _ =>
    ((state,clause_lemma_from_hypotheses thm t)
     handle Feedback.HOL_ERR _ => raise failure)

  val conversion_equal = Library.conversion_equal "conversion_equal"

  val beta_equal = conversion_equal Thm.BETA_CONV
  val eta_equal = conversion_equal Drule.ETA_CONV

  (* |- l1 = r1  ...  |- ln = rn
     ----------------------------
     |- f l1 ... ln = f r1 ... rn

     Beta and eta are closing rungs after structural application congruence
     has failed. *)
  (* Congruence below a lambda: `|- (\x. lbody) = (\x. rbody)` from a proof of
     `|- lbody = rbody`.  Both binders are alpha-converted to a fresh variable
     first, so a free variable on either side cannot be captured.  `prove_body`
     supplies the body equality. *)
  fun abs_congruence_avoiding avoid prove_body (l, r) =
  let
    val (lvar, _) = Term.dest_abs l
    val (rvar, _) = Term.dest_abs r
    val _ = if Term.type_of lvar = Term.type_of rvar then ()
      else raise ERR "abs_congruence" "lambda binder type mismatch"
    val var =
      if not (avoid lvar orelse Term.var_occurs lvar r) then
        lvar
      else if not (avoid rvar orelse Term.var_occurs rvar l) then
        rvar
      else
        Term.genvar (Term.type_of lvar)
    val lalpha = if Term.term_eq lvar var then Thm.REFL l
      else Drule.ALPHA_CONV var l
    val ralpha = if Term.term_eq rvar var then Thm.REFL r
      else Drule.ALPHA_CONV var r
    val (_, lbody) = Term.dest_abs
      (Lib.snd (boolSyntax.dest_eq (Thm.concl lalpha)))
    val (_, rbody) = Term.dest_abs
      (Lib.snd (boolSyntax.dest_eq (Thm.concl ralpha)))
    val body_thm = prove_body var (lbody, rbody)
  in
    Thm.TRANS lalpha (Thm.TRANS (Thm.ABS var body_thm) (Thm.SYM ralpha))
  end

  fun abs_congruence prove_body =
    abs_congruence_avoiding (Lib.K false) (Lib.K prove_body)

  fun monotonicity_prove (thms, t) =
  let
    val l_r_thms = List.map
      (fn thm => (boolSyntax.dest_eq (Thm.concl thm), thm)) thms
    (* thm, an equation between left and right, as l = r; the ALPHA step
       between an object and itself is left out *)
    fun between (l, r) (left, right) thm =
      let
        val from_left = if Portable.pointer_eq (l, left) then NONE
          else SOME (Thm.ALPHA l left)
        val thm = if Portable.pointer_eq (right, r) then thm
          else Thm.TRANS thm (Thm.ALPHA right r)
      in
        case from_left of
          NONE => thm
        | SOME alpha => Thm.TRANS alpha thm
      end
    fun from_premise (l, r) =
      Lib.tryfind (fn ((l', r'), thm) =>
        between (l, r) (l', r') thm
          handle Feedback.HOL_ERR _ => Thm.SYM (between (r, l) (l', r') thm))
        l_r_thms
    (* A shared operand reaches the same pair of sides along many paths.
       Once a step has decided more operand pairs than a small step does,
       it asks whether its sides are shared enough for an exact memo to
       pay; if so, each later operand pair is remembered by the physical
       identity of its sides, with its theorem or error, else the walk
       goes on as a tree walk.  Either costs O(min (tree, dag * dag)).
       Operators are partial applications, shared only through the
       applications that contain them, so they are decided where they are
       met.  MK_COMB concludes about new applications of its sides; a
       theorem used again is first restated about the given pair, which
       compares only pointers. *)
    val (l, r) = boolSyntax.dest_eq t
    fun operand_pairs (l, r) =
      if Portable.pointer_eq (l, r) orelse
         not (Term.is_comb l andalso Term.is_comb r)
      then []
      else [(Term.rator l, Term.rator r), (Term.rand l, Term.rand r)]
    val undecided = ref 64
    val decided = ref NONE
    val next_scope = ref 0
    val premises_free = Susp.delay (fn () =>
      SmtReplayImport.FVL_dag (List.concat (List.map Thm.hyp thms))
        Term.empty_tmset)
    fun application_arguments endpoint target =
      let
        fun prefix current args =
          if Term.aconv endpoint current then
            if List.null args then NONE else SOME args
          else if Term.is_comb current then
            prefix (Term.rator current) (Term.rand current :: args)
          else NONE
      in prefix target [] end
    (* Align the two beta-reduced premise sides on the same fresh
       variables, so either side can supply an operand. Only those
       variables can be instantiated. An unused operand may stay fresh. *)
    fun matched_arguments (left, right) (l, r) =
      let
        fun arity term = #1 (boolSyntax.strip_abs term)
        fun apply argument operator =
          let val application = Term.mk_comb (operator, argument) in
            if Term.is_abs operator then Term.beta_conv application
            else application
          end
        fun match binders =
          if List.null binders then NONE
          else
            let
              val arguments = List.map (Term.genvar o Term.type_of) binders
              val pattern = boolSyntax.mk_eq
                (List.foldl (fn (x, f) => apply x f) left arguments,
                 List.foldl (fn (x, f) => apply x f) right arguments)
              val bound = HOLset.addList (Term.empty_tmset, arguments)
              val outer = HOLset.difference
                (replay_free_variables pattern, bound)
              val (inst, _) = Term.match_terml (Term.type_vars_in_term pattern)
                outer pattern (boolSyntax.mk_eq (l, r))
            in SOME (List.map (Term.subst inst) arguments) end
            handle Feedback.HOL_ERR _ => NONE
        val left_binders = arity left
      in
        case match left_binders of
          SOME arguments => SOME arguments
        | NONE =>
            let val right_binders = arity right in
              if List.length left_binders = List.length right_binders then NONE
              else match right_binders
            end
      end
    fun from_pointwise (l, r) =
      let
        fun apply theorem arguments =
          let
            fun specialize (argument, proof) =
              Conv.CONV_RULE
                (Conv.BINOP_CONV (Conv.TRY_CONV Thm.BETA_CONV))
                (Thm.AP_THM proof argument)
            val result = List.foldl specialize theorem arguments
          in between (l, r) (boolSyntax.dest_eq (Thm.concl result)) result end
        fun try_orientation (left, right) theorem =
          let
            fun proof (SOME arguments) = apply theorem arguments
              | proof NONE =
                  raise ERR "monotonicity_prove"
                    "no pointwise premise instance"
          in
            proof (application_arguments left l)
              handle Feedback.HOL_ERR _ =>
                proof (application_arguments right r)
              handle Feedback.HOL_ERR _ =>
                proof (matched_arguments (left, right) (l, r))
          end
        fun try ((left, right), theorem) =
          try_orientation (left, right) theorem
          handle Feedback.HOL_ERR _ =>
            try_orientation (right, left) (Thm.SYM theorem)
      in Lib.tryfind try l_r_thms end
    fun abs_equal (l, r) =
      abs_congruence_avoiding (fn variable =>
        HOLset.member (Susp.force premises_free, variable))
        (fn _ => fn bodies =>
          (next_scope := !next_scope + 1; make_equal (!next_scope) bodies))
        (l, r)
    and comb_equal scope (l, r) =
      let
        val (l_op, l_arg) = Term.dest_comb l
        val (r_op, r_arg) = Term.dest_comb r
      in
        (* The same operator or operand object is equal by ALPHA. *)
        if Portable.pointer_eq (l_op, r_op) then
          Thm.AP_TERM l_op (make_equal scope (l_arg, r_arg))
        else if Portable.pointer_eq (l_arg, r_arg) then
          Thm.AP_THM (make_equal scope (l_op, r_op)) l_arg
        else Thm.MK_COMB (make_equal scope (l_op, r_op),
          make_equal scope (l_arg, r_arg))
      end
    and congruence scope (l, r) =
      (if Term.is_abs l andalso Term.is_abs r then abs_equal (l, r)
       else comb_equal scope (l, r))
      handle Feedback.HOL_ERR _ => beta_equal (l, r)
      handle Feedback.HOL_ERR _ => eta_equal (l, r)
    and decided_congruence scope pair =
      case !decided of
        SOME table => remembered_congruence table scope pair
      | NONE =>
          if !undecided > 0 then
            (undecided := !undecided - 1; congruence scope pair)
          else if !undecided < 0 then congruence scope pair
          else
            (undecided := ~1;
             if SmtPointerTable.shared_enough 8 operand_pairs
                  {hint = fn (left, _) => SmtReplayImport.pointer_code 4 left,
                   same = fn ((l, r), (l', r')) =>
                     Portable.pointer_eq (l, l') andalso
                     Portable.pointer_eq (r, r')} [(l, r)]
             then
               decided := SOME (SmtPointerTable.new
                 {hint = SmtReplayImport.pointer_code 4, initial = 31,
                  plateau = 4093})
             else ();
             decided_congruence scope pair)
    and remembered_congruence table scope (l, r) =
      let
        val known = Option.getOpt (SmtPointerTable.lookup table l, [])
        fun remember verdict =
          SmtPointerTable.insert table l ((scope, r, verdict) :: known)
      in
        case List.find (fn (previous, right, _) =>
            previous = scope andalso Portable.pointer_eq (right, r)) known of
          SOME (_, _, Portable.PASS theorem) =>
            let val (l', r') = boolSyntax.dest_eq (Thm.concl theorem) in
              if Portable.pointer_eq (l, l') andalso
                 Portable.pointer_eq (r, r') then theorem
              else
                let
                  val theorem = Thm.EQ_MP
                    (Thm.ALPHA (Thm.concl theorem) (boolSyntax.mk_eq (l, r)))
                    theorem
                in remember (Portable.PASS theorem); theorem end
            end
        | SOME (_, _, Portable.FAIL error) => raise error
        | NONE =>
            let val theorem = congruence scope (l, r)
              handle error as Feedback.HOL_ERR _ =>
                (remember (Portable.FAIL error); raise error)
            in remember (Portable.PASS theorem); theorem end
      end
    and make_equal scope (l, r) =
      Thm.ALPHA l r
      handle Feedback.HOL_ERR _ => from_premise (l, r)
      handle Feedback.HOL_ERR _ =>
        if scope = 0 then decided_congruence scope (l, r)
        else (from_pointwise (l, r)
              handle Feedback.HOL_ERR _ => decided_congruence scope (l, r))
  in
    make_equal 0 (l, r)
    handle Feedback.HOL_ERR _ =>
      (* Z3 also labels the injectivity of seq.unit followed by Char
         repacking as monotonicity.  The sequence characters in this schema
         are bounded by construction, so use the checked injectivity bridge
         rather than treating the premise as a congruence equality. *)
      Lib.tryfind (fn premise =>
        let
          fun apply theorem =
            let val result = Drule.MATCH_MP
              smtstringz3Theory.seq_unit_nth_i_word18_inj theorem
            in
              if Term.aconv (Thm.concl result) t then result
              else if Term.aconv (Thm.concl (Thm.SYM result)) t then
                Thm.SYM result
              else raise ERR "monotonicity_prove"
                "seq.unit injectivity conclusion mismatch"
            end
        in
          apply premise handle Feedback.HOL_ERR _ => apply (Thm.SYM premise)
        end) thms
    handle Feedback.HOL_ERR _ =>
      (* surprisingly, 'l' is sometimes of the form ``x /\ y ==> z``
         and must be transformed into ``x ==> y ==> z`` before any
         of the theorems in 'thms' can be applied - this is arguably
         a bug in Z3 (2.11) *)
      let
        val (xy, z) = boolSyntax.dest_imp l
        val (x, y) = boolSyntax.dest_conj xy
        val var_names = ["p", "q", "r"]
        val redexes = List.map (fn v => Term.mk_var (v, Type.bool)) var_names
        val substs = List.map Lib.|-> (ListPair.zip (redexes, [x, y, z]))
        val th1 = Thm.INST substs AND_IMP_INTRO_SYM
        val l' = Lib.snd (boolSyntax.dest_eq (Thm.concl th1))
      in
        Thm.TRANS th1 (make_equal 0 (l', r))
      end
  end

  fun z3_monotonicity (state, thms, t) =
    (state,
     if SmtRegLanProve.is_equiv t orelse
        List.exists (SmtRegLanProve.is_equiv o Thm.concl) thms then
       SmtRegLanProve.congruence thms t
     else monotonicity_prove (thms, t))

  fun z3_mp (state, thm1, thm2, t) =
    (state, Thm.MP thm2 thm1 handle Feedback.HOL_ERR _ => Thm.EQ_MP thm2 thm1)

  (* `z3_mp_eq` implements the inference rule corresponding to `Thm.EQ_MP` *)
  fun z3_mp_eq (state, thm1, thm2, t) =
    (state, Thm.EQ_MP thm2 thm1)

  (* `z3_nnf_neg` creates a proof for a negative NNF step.

     The structural rung rewrites with Boolean/quantifier NNF theorems and
     premise equivalences. METIS remains only as a profiled last resort. *)
  fun z3_nnf_neg (state, thms, t) =
    (state, nnf_prove (thms, t))

  (* `z3_nnf_pos` creates a proof for a positive NNF step.

     The structural rung rewrites with Boolean/quantifier NNF theorems and
     premise equivalences. METIS remains only as a profiled last resort. *)
  fun z3_nnf_pos (state, thms, t) =
    (state, nnf_prove (thms, t))

  (* proof-bind records exactly which free variables in a pointwise premise
     are bound by the surrounding NNF step.  Keep the pointwise theorem for
     ordinary rewriting and add its checked forall congruence; ABS/FORALL_EQ
     rejects any attempt to capture a variable occurring in a hypothesis. *)
  fun z3_nnf_bound z3_nnf (state, bound_thms, t) =
  let
    (* The congruence is an extra rewrite, not a precondition: a premise that
       is not a boolean equation, or whose binder occurs in its hypotheses,
       still feeds the rungs the NNF machinery is built around, so an
       unliftable premise must not abort the whole step. *)
    fun lift ([], thm) = [thm]
      | lift (vars, thm) =
          let
            val lifted = List.foldr
              (fn (var, result) => Drule.FORALL_EQ var result) thm vars
          in
            [thm, lifted]
          end
          handle Feedback.HOL_ERR _ => [thm]
    (* Normalize only the annotated prefix. Rewriting the body first can
       destroy the pointwise premise before a negated quantifier exposes it. *)
    fun prefix_conv 0 tm = Thm.REFL tm
      | prefix_conv depth tm =
          if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm then
            Conv.BINDER_CONV (prefix_conv (depth - 1)) tm
          else
            Conv.THENC
              (Conv.ORELSEC (Conv.NOT_FORALL_CONV, Conv.NOT_EXISTS_CONV),
               prefix_conv depth) tm
    fun exact_premise ([], _) =
          raise ERR "z3_nnf_bound" "no annotated binders"
      | exact_premise (vars, thm) =
          let
            val (l, r) = boolSyntax.dest_eq t
            val left = prefix_conv (List.length vars) l
            val right = prefix_conv (List.length vars) r
            val nl = boolSyntax.rhs (Thm.concl left)
            val nr = boolSyntax.rhs (Thm.concl right)
            fun close quant_eq =
              let
                val lifted = List.foldr
                  (fn (var, result) => quant_eq var result) thm vars
                val (pl, pr) = boolSyntax.dest_eq (Thm.concl lifted)
                val aligned =
                  if pl ~~ nl andalso pr ~~ nr then lifted
                  else if pl ~~ nr andalso pr ~~ nl then Thm.SYM lifted
                  else raise ERR "z3_nnf_bound" "prefix does not match"
              in
                Thm.TRANS left (Thm.TRANS aligned (Thm.SYM right))
              end
          in
            Lib.tryfind close [Drule.FORALL_EQ, Drule.EXISTS_EQ]
          end
    val thms = List.concat (List.map lift bound_thms)
    val thms = Lib.tryfind exact_premise bound_thms :: thms
      handle Feedback.HOL_ERR _ => thms
  in
    z3_nnf (state, thms, t)
  end

  (* The C1 HO corpus uses only nnf-pos.  Existing 4.15 FO certificates also
     put proof-bind below nnf-neg, so retain the same checked lifting there to
     avoid regressing the pre-existing replay surface. *)
  val z3_nnf_neg_bound = z3_nnf_bound z3_nnf_neg
  val z3_nnf_pos_bound = z3_nnf_bound z3_nnf_pos

  (* ~(... \/ p \/ ...)
     ------------------
             ~p         *)
  fun z3_not_or_elim (state, thm, t) =
  let
    val (is_neg, neg_t) = (true, boolSyntax.dest_neg t)
      handle Feedback.HOL_ERR _ =>
        (false, boolSyntax.mk_neg t)
    val disj = boolSyntax.dest_neg (Thm.concl thm)
    (* neg_t |- disj *)
    val th1 = Library.disj_intro (Thm.ASSUME neg_t, disj)
    (* |- ~disj ==> ~neg_t *)
    val th1 = Drule.CONTRAPOS (Thm.DISCH neg_t th1)
    (* |- ~neg_t *)
    val th1 = Thm.MP th1 thm
  in
    (state, if is_neg then th1 else Thm.MP (Thm.SPEC t NOT_NOT_ELIM) th1)
  end

  (*
     ------------------------------------------  QUANT_INST [u1,...,un]
       |- ~(!x1...xn. t) \/ t[u1/x1]...[un/xn]
  *)
  fun z3_quant_inst (state, terms, t) =
  let
    val t1 = Lib.fst (boolSyntax.dest_disj t)
    val t2 = boolSyntax.dest_neg t1
    val p_term = Term.mk_var ("p", Type.bool)
    val thm1 = Thm.INST [p_term |-> t2] HolSmtTheory.NOT_P_OR_P
    val thm2 = Thm.ASSUME t1
    val thm3_quant = Thm.ASSUME t2
    val thm3 = Drule.SPECL terms thm3_quant
    val thm = Drule.DISJ_CASES_UNION thm1 thm2 thm3
    (* The following is a quick workaround for the following Z3 issue:
       https://github.com/Z3Prover/z3/issues/7154
       The fix seems to be scheduled to be released in the Z3 version after
       v4.12.6. *)
    val thm' =
      if Thm.concl thm !~ t then
        metis_prove ([thm], t)
      else
        thm
  in
    (state, thm')
  end

  (*                     P = Q
     ---------------------------------------------
     (!x. ?y. !z. P x y z) = (!a. ?b. !c. Q a b c)

     The proof-bind variables are the binders introduced by this inference.
     Target binders determine only their logical kind; their variables are
     alpha-renamed to the annotation before rigidly checking the pointwise
     premise. *)
  fun quant_intro_annotation_mismatch detail =
    raise ERR "quant_intro_annotation_mismatch"
      ("quant_intro_annotation_mismatch: quant-intro proof-bind " ^
       "annotation mismatch: " ^ detail)

  fun z3_quant_intro (state, annotation, thm, t) =
  let
    datatype binder_kind = ForallBinder | ExistsBinder | AbsBinder

    (* Z3's quant-intro also introduces lambda binders for higher-order
       sequence functions. *)
    fun dest_binder term : (binder_kind * term * term) option =
      if boolSyntax.is_forall term then
        let val (var, body) = boolSyntax.dest_forall term
        in SOME (ForallBinder, var, body) end
      else if boolSyntax.is_exists term then
        let val (var, body) = boolSyntax.dest_exists term
        in SOME (ExistsBinder, var, body) end
      else if Term.is_abs term then
        let val (var, body) = Term.dest_abs term
        in SOME (AbsBinder, var, body) end
      else
        NONE

    fun kind_name ForallBinder = "forall"
      | kind_name ExistsBinder = "exists"
      | kind_name AbsBinder = "lambda"

    fun same_kind (ForallBinder, ForallBinder) = true
      | same_kind (ExistsBinder, ExistsBinder) = true
      | same_kind (AbsBinder, AbsBinder) = true
      | same_kind _ = false

    (* Peel exactly the annotated block and rename its target variables to
       the proof-bind variables.  This is recursive over the annotation, so
       neither supported binder forms nor arity depend on corpus examples. *)
    fun peel side term =
      let
        fun recurse [] body kinds = (List.rev kinds, body)
          | recurse (annotated :: rest) body kinds =
              (case dest_binder body of
                NONE => quant_intro_annotation_mismatch
                  (side ^ " has fewer binders than its annotation")
              | SOME (kind, target, residue) =>
                  if Type.compare
                      (Term.type_of annotated, Term.type_of target) = EQUAL
                  then recurse rest
                    (Term.subst [target |-> annotated] residue)
                    (kind :: kinds)
                  else quant_intro_annotation_mismatch
                    (side ^ " binder type differs from its annotation"))
      in
        recurse annotation term []
      end

    fun check_kinds [] = ()
      | check_kinds ((left, right) :: rest) =
          if same_kind (left, right) then check_kinds rest
          else quant_intro_annotation_mismatch
            ("conclusion binder kinds differ (" ^ kind_name left ^
             " versus " ^ kind_name right ^ ")")

    (* Replace H[v1,...,vn] by its universal closure as a hypothesis.  The
       closure still entails H at the current variables, but none of those
       variables remains free in the hypotheses seen by ABS/FORALL_EQ/
       EXISTS_EQ. *)
    fun close_hypothesis hyp result =
      let
        val captured = List.filter (fn var => Term.free_in var hyp) annotation
      in
        if List.null captured then result
        else
          let
            val closed = boolSyntax.list_mk_forall (captured, hyp)
            val instance = Drule.SPECL captured (Thm.ASSUME closed)
          in
            Drule.PROVE_HYP instance result
          end
      end

    fun add_binder (ForallBinder, var) result =
          Drule.FORALL_EQ var result
      | add_binder (ExistsBinder, var) result =
          Drule.EXISTS_EQ var result
      | add_binder (AbsBinder, var) result = Thm.ABS var result

    val _ = if List.null annotation then
        quant_intro_annotation_mismatch "annotation is empty"
      else if List.all Term.is_var annotation then ()
      else quant_intro_annotation_mismatch
        "annotation contains a non-variable binder"
    val (lhs, rhs) = boolSyntax.dest_eq t
      handle Feedback.HOL_ERR _ => quant_intro_annotation_mismatch
        "conclusion is not an equality"
    val (lhs_kinds, annotated_lhs) = peel "left conclusion" lhs
    val (rhs_kinds, annotated_rhs) = peel "right conclusion" rhs
    val _ = check_kinds (ListPair.zip (lhs_kinds, rhs_kinds))
    val (premise_lhs, premise_rhs) = boolSyntax.dest_eq (Thm.concl thm)
      handle Feedback.HOL_ERR _ => quant_intro_annotation_mismatch
        "pointwise premise is not an equality"
    val _ = if premise_lhs ~~ annotated_lhs then ()
      else quant_intro_annotation_mismatch
        ("annotated left conclusion body is not alpha-equal to the " ^
         "pointwise premise")
    val _ = if premise_rhs ~~ annotated_rhs then ()
      else quant_intro_annotation_mismatch
        ("annotated right conclusion body is not alpha-equal to the " ^
         "pointwise premise")
    val thm = List.foldl
      (fn (hyp, result) => close_hypothesis hyp result) thm (Thm.hyp thm)
    val _ = if List.exists
        (fn hyp => List.exists (fn var => Term.free_in var hyp) annotation)
        (Thm.hyp thm)
      then raise ERR "z3_quant_intro"
        "an annotated binder remains free in a premise hypothesis"
      else ()
    val thm = List.foldr
      (fn (binder, result) => add_binder binder result) thm
      (ListPair.zip (lhs_kinds, annotation))
    (* rename variables on rhs if necessary *)
    val (_, intermediate_rhs) = boolSyntax.dest_eq (Thm.concl thm)
    val thm = Thm.TRANS thm (Thm.ALPHA intermediate_rhs rhs)
  in
    (state, thm)
  end

  (* A proof for `R t t`, where R is a reflexive relation. The only `R` that are
     used are equivalence modulo namings, equality and equivalence, i.e. `~`,
     `=` or `iff`, all represented in HOL4 terms as `boolSyntax.mk_eq`. *)
  fun z3_refl (state, t) =
  if SmtRegLanProve.is_equiv t then
    (state, SmtRegLanProve.refl_between (SmtRegLanProve.dest_equiv t))
  else let
    val (lhs, rhs) = boolSyntax.dest_eq t
  in
    (state, Thm.ALPHA lhs rhs)
  end

  fun bv_next_rung first second target =
    SmtResource.or_else (fn () => first target) (fn () => second target)

  fun word_decide_raw target =
    let
      val decide = SmtWordProve.with_native_tree "word_decide_raw"
        Library.replay_bblast_prove
    in
      profile "word-decide(1)(BBLAST)"
        (HOLFlags.with_bflags [(blastLib.print_counterexamples, false)]
          (SmtWordProve.prove_with_shared_names decide)) target
    end

  fun occurring_translation_definitions definitions target =
    List.filter
      (fn definition =>
        let
          val head = SmtLib.emitted_definition_head definition
          fun matches subterm =
            if Term.is_const head andalso Term.is_const subterm then
              Term.same_const head subterm
            else
              subterm ~~ head
        in
          #found (Library.term_contains_measure matches target)
        end)
      definitions

  (* A definition can admit the BV rewrite rung only when its registered,
     kernel-checked unfolding itself exposes the word family.  Merely
     occurring in the target is not enough: integer totalizations, for
     example, are emitted definitions but do not make an integer goal BV. *)
  fun definition_exposes_bv_family definition =
    SmtWordProve.has_word_atom (Thm.concl
      (SmtLib.emitted_definition_theorem definition))

  datatype bv_rewrite_route =
      DirectBV of SmtLib.emitted_definition list
    | LoweredBV
    | DefinedBV of SmtLib.emitted_definition list
    | OutsideBV

  fun classify_bv_rewrite direct_bv lowered_bv definitions target =
    let
      val occurring = List.filter definition_exposes_bv_family
        (occurring_translation_definitions definitions target)
    in
      if direct_bv target then DirectBV occurring
      else if lowered_bv target then LoweredBV
      else if List.null occurring then OutsideBV
      else DefinedBV occurring
    end

  (* One resource envelope owns the complete rewrite(17) operation: both
     size checks, the kernel normalization, and the final BBLAST.  Filtering
     definitions before entering this boundary prevents unrelated emitted
     definitions from admitting or charging a non-BV rewrite. *)
  fun rewrite17_under_budget normalize decide definitions target =
    let
      val theorems = List.map SmtLib.emitted_definition_theorem definitions
      val _ = not (List.null definitions) orelse
        raise ERR "rewrite17_under_budget"
          "translation emitted no definitional symbols"
      fun work target =
        let
          val normalization = normalize theorems target
          val (normalization_lhs, normalized) =
            boolSyntax.dest_eq (Thm.concl normalization)
          val _ = normalization_lhs ~~ target orelse
            raise ERR "rewrite17_under_budget"
              "normalization theorem has the wrong left-hand side"
          val _ = not (Term.aconv target normalized) orelse
            raise ERR "rewrite17_under_budget"
              "translation definitions did not occur in rewrite"
          val _ = SmtWordProve.require_bv_family "rewrite17_under_budget"
            normalized
          val _ = SmtResource.check_nodes "rewrite17_under_budget"
            SmtResource.term_nodes_up_to
            SmtResource.max_bv_replay_term_nodes normalized
          val decision = decide normalized
        in Thm.EQ_MP (Thm.SYM normalization) decision end
    in SmtWordProve.with_native_tree "rewrite(17)" work target end
    handle Conv.UNCHANGED =>
      raise ERR "rewrite17_under_budget"
        "translation definitions did not occur in rewrite"

  (* Unfolds the translator's definitions.  The word division constants
     unfold to a zero-divisor case split, which BBLAST does not decide even
     for a literal divisor: settle conditions that compare word literals. *)
  fun unfold_translation_definitions theorems =
    let
      fun literal_word_eq_conv tm =
        let
          val (l, r) = boolSyntax.dest_eq tm
        in
          if wordsSyntax.is_word_literal l andalso
             wordsSyntax.is_word_literal r
          then wordsLib.WORD_EVAL_CONV tm
          else Conv.NO_CONV tm
        end
    in
      Conv.THENC (Rewrite.PURE_REWRITE_CONV theorems,
        Conv.TRY_CONV (Conv.THENC (Conv.DEPTH_CONV literal_word_eq_conv,
          Rewrite.PURE_REWRITE_CONV [boolTheory.COND_CLAUSES])))
    end

  fun rewrite17 normalize decide definitions target =
    SmtWordProve.bv_resource_prove_after_admission "rewrite(17)"
      (rewrite17_under_budget normalize decide definitions) target

  fun exposed_comparison_node term = Term.is_var term orelse Term.is_abs term

  fun comparison_tree_open root =
    let
      fun scan [] = false
        | scan (term :: rest) =
            exposed_comparison_node term orelse
            (if Term.is_comb term then
               let val (operator, operand) = Term.dest_comb term
               in scan (operator :: operand :: rest) end
             else scan rest)
    in scan [root] end

  (* Keep one bounded-cache walk throughout closure checking. After
     its first eviction, try argument-depth speculation and then a
     nonforgetting walk keyed by physical identity. Charge exact bucket
     comparisons to the bounded walk to limit collision work. *)
  fun comparison_dag_open root =
    let
      exception OpenComparison
      exception ClosedComparison
      exception Incomplete
      exception Evicted
      datatype 'a action = Done
                         | Visit of Term.term * int * 'a action
                         | Finish of Term.term * 'a * 'a action
      val bucket_count = 4093
      (* Memoize applications only. Leaves are settled by the head check. *)
      fun new_walk initial next advance lookup save =
        let
          val pending = ref initial
          fun visit term depth rest =
            (advance ();
             if exposed_comparison_node term then raise OpenComparison
             else if Term.is_comb term then
               (case lookup term depth of
                  NONE => pending := rest
                | SOME entry =>
                    let val (operator, operand) = Term.dest_comb term
                    in pending := Visit (operator, depth,
                         Visit (operand, depth+1,
                                Finish (term, entry, rest))) end)
             else pending := rest)
          fun step () =
            case !pending of
              Done =>
                (case next () of
                   NONE => raise ClosedComparison
                 | SOME (term, depth) => visit term depth Done)
            | Finish (term, entry, rest) =>
                (save term entry; pending := rest)
            | Visit (term, depth, rest) => visit term depth rest
        in (step, fn () => !pending) end
      fun run step = (step (); run step)
      val ways = 8
      val recent = Array.array (bucket_count * ways, NONE)
      val cursors = Array.array (bucket_count, 0)
      val evicted = ref false
      fun bucket term = SmtResource.pointer_bucket bucket_count term
      fun remember term slot =
        let val next = Array.sub (cursors, slot)
            val index = slot*ways + next
            val () = if !evicted orelse
                        not (Option.isSome (Array.sub (recent, index)))
                     then () else evicted := true
        in Array.update (recent, index, SOME term);
           Array.update (cursors, slot, (next+1) mod ways) end
      (* A walk can promote a hit to the newest slot. A miss replaces
         the oldest entry only after the subtree is known to be closed. *)
      fun known promote term slot =
        let
          val base = slot * ways
          val newest = (Array.sub (cursors, slot) + ways-1) mod ways
          val latest = Array.sub (recent, base+newest)
          fun seek 0 _ = false
            | seek count index =
                case Array.sub (recent, base+index) of
                  NONE => false
                | found as SOME saved =>
                    if Portable.pointer_eq (term, saved) then
                      (if not promote orelse index = newest then () else
                         (Array.update (recent, base+index, latest);
                          Array.update (recent, base+newest, found)); true)
                    else seek (count-1)
                      (if index = 0 then ways-1 else index-1)
        in seek ways newest end
      val group = 128
      val new_visits_left = ref 0
      val target = ref NONE
      fun recent_lookup term _ =
        let val slot = bucket term in
          case !target of
            SOME saved =>
              if Portable.pointer_eq (term, saved) then
                (if known true term slot then () else remember term slot;
                 target := NONE; new_visits_left := 0; NONE)
              else if known true term slot then NONE else SOME slot
          | NONE => if known true term slot then NONE else SOME slot
        end
      val (companion, pending) = new_walk (Visit (root, 0, Done))
        (fn () => NONE) (fn () => ()) recent_lookup remember
      (* A pending save only records a visit whose head was already
         checked. Read the remaining unchecked subtrees from a private
         cursor into the companion's immutable pending frames. *)
      fun unchecked () =
        let
          val remaining = ref (pending ())
          fun next () =
            case !remaining of
              Done => NONE
            | Visit (term, depth, rest) =>
                (remaining := rest; SOME (term, depth))
            | Finish (_, _, rest) => (remaining := rest; next ())
        in next end
      val advance = companion
      fun preview () =
        run (fn () => if !evicted then raise Evicted else companion ())
      fun speculate () =
        let
          val remaining = ref SmtResource.max_bv_replay_term_nodes
          fun spend () =
            if !remaining = 0 then raise Incomplete
            else remaining := !remaining - 1
          fun code (term, depth) =
            0w37 * SmtResource.pointer_code term + Word.fromInt depth
          val table = SmtPointerTable.new
            {hint = code, initial = 31, plateau = bucket_count}
          fun same ((left, depth), (right, other_depth)) =
            (spend (); depth = other_depth andalso
                       Portable.pointer_eq (left, right))
          (* Account for a depth-cache hit when the bounded cache
             lacks that closed subtree. Keep credit for at most one
             saved scan and spend it on subsequent miss batches. *)
          val credit = ref 0
          val miss_stride = 16
          fun advance_miss 0 = ()
            | advance_miss n = (companion (); advance_miss (n-1))
          fun lookup term depth =
            case SmtPointerTable.probe_with same table (term, depth) of
              SmtPointerTable.Bound cached_work =>
                (if cached_work > !credit andalso
                    not (known false term (bucket term))
                 then credit := cached_work else (); NONE)
            | SmtPointerTable.Unbound place =>
                let val paid = Int.min (miss_stride, !credit)
                in credit := !credit - paid;
                   advance_miss (miss_stride-paid);
                   SOME (place, depth, !remaining)
                end
          fun save term (place, depth, start) =
            SmtPointerTable.settle table place (term, depth)
              (start - !remaining)
          fun visit () = (companion (); spend ())
          val (step, _) = new_walk Done (unchecked ()) visit lookup save
        in run step end
      fun race () =
        let
          val eager = 2
          val comparisons_left = ref eager
          val complete = SmtPointerTable.new
            {hint = SmtResource.pointer_code, initial = 1,
             plateau = Array.maxLen}
          (* Give the exact walk a group of comparisons only when it
             supplies a completed application absent from the recent
             cache. The companion resumes eager steps after it uses the
             result or the exact walk has made a group of first visits.
             Each physical node may be offered once. *)
          val offered = ref (HOLset.empty Int.compare)
          (* Entry IDs track offers. The exact keys remain terms. *)
          val next_node = ref 0
          fun exact_hit node term =
            if Term.is_comb (Term.rator term) andalso
               not (HOLset.member (!offered, node)) andalso
               not (known true term (bucket term)) then
              (offered := HOLset.add (!offered, node);
               target := SOME term; new_visits_left := group)
            else ()
          fun charge compared =
            if compared < !comparisons_left then
              comparisons_left := !comparisons_left - compared
            else
              let val rest = compared - !comparisons_left
              in advance (); comparisons_left :=
                   (if !new_visits_left = 0 then eager else group);
                 charge rest end
          fun lookup term _ =
            let val (found, compared) =
                  SmtPointerTable.probe_counted complete term
            in
              case found of
                SmtPointerTable.Bound node =>
                  (exact_hit node term; charge compared; NONE)
              | SmtPointerTable.Unbound place =>
                  (new_visits_left := Int.max (0, !new_visits_left-1);
                   charge compared; SOME place)
            end
          fun save term place =
            let val node = !next_node
            in next_node := node+1;
               SmtPointerTable.settle complete place term node end
          val (step, _) = new_walk Done (unchecked ()) advance lookup save
        in run step end
    in (preview () handle Evicted =>
          (speculate () handle Incomplete => race ()))
       handle OpenComparison => true | ClosedComparison => false
    end

  datatype comparison_bound = UpperBound of int | TooDeep | UnknownSize

  (* A missed identity can only count a term again. The bounded buckets
     keep each visit cheap even when many allocated literals are equal.
     A single application path contains distinct nodes. Binders leave the
     decision to exact counting and its guarded opening. *)
  fun comparison_bound observe limit root =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      datatype task = Visit of Term.term * int | Finish of Term.term
      fun remember term = SmtPointerTable.remember seen (Lib.K ()) term
      fun children term =
        let val (operator, operand) = Term.dest_comb term in
          if Term.is_comb operand andalso not (Term.is_comb operator)
          then (operand, operator)
          else (operator, operand)
        end
      (* Once the upper bound is inconclusive, continue along only one
         path. This can still establish a depth breach on a long spine. *)
      fun depth remaining term =
        if remaining = 0 then TooDeep
        else if Term.is_comb term then
          depth (remaining - 1) (#1 (children term))
        else UnknownSize
      fun scan [] count = UpperBound count
        | scan (Finish term :: rest) count =
            (remember term; scan rest count)
        | scan (Visit (term, remaining) :: rest) count =
            if remaining = 0 then TooDeep
            else if Term.is_abs term then UnknownSize
            else if Option.isSome (SmtPointerTable.lookup seen term) then
              scan rest count
            else if count = limit then depth remaining term
            else if Term.is_comb term then
              let val (first, second) = children term
                  val next = remaining - 1
              in scan (Visit (first, next) :: Visit (second, next) ::
                       Finish term :: rest) (count + 1) end
            else (observe term; remember term; scan rest (count + 1))
    in scan [Visit (root, limit)] 0 end

  (* For an inconclusive bound, retain exact identities. Charge only
     bucket comparisons to the effective limit: node visits already have
     their own count. Exhaustion steers replay without giving a size. *)
  fun comparison_distinct_count observe limit root =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val remaining = ref limit
      fun scan [] nodes = nodes
        | scan ((term, under_binder) :: rest) nodes =
            let
              val (found, compared) =
                SmtPointerTable.lookup_counted seen (!remaining) term
              val () = remaining := !remaining - compared
              val () = if !remaining > 0 then () else
                (SmtResource.budget_breached ();
                 SmtResource.raise_limit "rewrite16"
                   ("DAG admission used " ^ Int.toString limit ^
                    " pointer comparisons"))
            in
              case found of
                SOME () => scan rest nodes
              | NONE =>
                  let val () = observe term
                      val children =
                        SmtResource.term_children_under under_binder term
                  in
                    if nodes = limit then limit + 1
                    else
                      let val under = under_binder orelse Term.is_abs term
                          val () = SmtPointerTable.insert seen term ()
                          val pending = List.foldr
                            (fn (child, todo) => (child, under) :: todo)
                            rest children
                      in scan pending (nodes + 1) end
                  end
            end
    in scan [(root, false)] 0 end

  (* Within this attempt a completed distinct count answers both
     limits. A tree upper bound admits either one when it fits. *)
  fun comparison_admission term =
    let
      val upper = ref NONE
      val distinct = ref NONE
      val exposed = ref NONE
      val witness = ref false
      fun observe node =
        if !witness orelse not (exposed_comparison_node node) then ()
        else witness := true
      (* A partial traversal cannot certify absence. *)
      fun complete result size =
        (result := SOME size; exposed := SOME (!witness); size)
      fun count_bounded limit =
        case comparison_bound observe limit term of
          UpperBound size => complete upper size
        | TooDeep => limit + 1
        | UnknownSize =>
            let val size = comparison_distinct_count observe limit term
            in if size <= limit then complete distinct size else size end
      fun count limit (_ : Term.term) =
        case !distinct of
          SOME size => if size <= limit then size else limit + 1
        | NONE =>
            case !upper of
              SOME size =>
                if size <= limit then size else count_bounded limit
            | NONE =>
                let val size = SmtResource.term_nodes_up_to limit term
                in
                  if size <= limit then (upper := SOME size; size)
                  else count_bounded limit
                end
      fun is_open () =
        case !exposed of
          SOME answer => answer
        | NONE => if Option.isSome (!upper) then comparison_tree_open term
                  else comparison_dag_open term
    in (count, is_open) end

  fun rewrite16 rewrite_profile target =
    let
      (* The shared evaluator also handles closed word comparisons that
         have a Boolean conclusion, outside the symbolic word-ring domain. *)
      fun ground_word is_open equation =
        if is_open ()
        then raise ERR "rewrite16" "word comparison is not closed"
        else Drule.EQT_ELIM (SmtReplayCanon.ground_reduce_conv equation)
      val boolean_equality = boolSyntax.is_eq target andalso
        Term.type_of (boolSyntax.lhs target) = Type.bool
      val (admit, require, name, arithmetic) =
        if boolean_equality then
          let val (measure, is_open) = comparison_admission target in
            (SmtWordProve.bv_resource_prove_after_admission_using measure,
             Library.require_fastpath_using measure, "ground-word",
             ground_word is_open)
          end
        else (SmtWordProve.bv_resource_prove_after_admission,
              Library.require_fastpath, "WORD_ARITH_CONV",
              SmtWordProve.ring_prove)
      val rule = "rewrite(16)(" ^ name ^ ")"
    in
      admit "rewrite(16)"
        (require ("Z3 rewrite " ^ name) target
          (rewrite_profile rule arithmetic)) target
    end

  (* Unfolded size steers an oversized optional proforma retry to the
     checked rewrite ladder. *)
  val proforma_retry_tree_limit = SmtResource.max_bv_replay_term_nodes
  fun native_rewrite_retry component target run input =
    if SmtResource.current_budget () = SmtResource.Unbudgeted andalso
       not (SmtResource.word_tree_within proforma_retry_tree_limit target) then
      raise ERR component "unfolded term exceeds native rewrite admission"
    else run input

  fun budgeted_rewrite pending run =
    case pending of
      NONE => run ()
    | SOME slot =>
        let
          fun refused error =
            (slot := SOME (fn () =>
               SmtResource.resume_rung (SmtResource.budget_rung run));
             raise error)
        in SmtResource.scoped_rung refused run SmtResource.Budgeted end

  (* Whether [target] has at most [limit] nodes, a word literal being one:
     its digits add nothing to the circuit that the target denotes. *)
  fun circuit_nodes_within limit target =
    let
      fun walk _ [] = true
        | walk 0 _ = false
        | walk left (term :: rest) =
            walk (left - 1)
              (if wordsSyntax.is_word_literal term then rest
               else if Term.is_comb term then
                 Term.rator term :: Term.rand term :: rest
               else if Term.is_abs term then Term.body term :: rest
               else rest)
    in walk limit [target] end

  (* Size steers the order of native and graph word proof. *)
  val word_rewrite_order_threshold = 256

  fun bv_rewrite_prove_with_word_prover word_prover word_arithmetic
      rewrite_profile direct_bv lowered_bv
      pre_bblast definitions remember_refutation target =
    let
      val route = classify_bv_rewrite
        direct_bv lowered_bv definitions target
      val decomposition_attempted = ref false
      fun decompose_once target =
        if !decomposition_attempted then
          raise ERR "bv_rewrite_prove" "congruence already declined"
        else (decomposition_attempted := true; pre_bblast target)
      (* BBLAST has proved an instance of the target false: no prover of the
         bare target can succeed. *)
      exception Refuted
      fun bblast original target =
        let
          val run = SmtWordProve.with_native_tree "bv_rewrite_prove"
            (fn named => case Library.replay_bblast_prove_outcome named of
              Library.Sat_proved theorem => theorem
            | Library.Sat_counterexample (SOME evaluation) =>
                if Portable.pointer_eq (named, original) andalso
                   Term.aconv boolSyntax.F
                     (boolSyntax.rhs (Thm.concl evaluation)) then
                  (remember_refutation evaluation; raise Refuted)
                else Library.sat_counterexample evaluation
            | Library.Sat_counterexample NONE => Library.sat_counterexample ())
        in SmtWordProve.prove_with_shared_names run target end
      (* The word-graph prover follows the other provers on a small goal and
         precedes them on a large one.  [arithmetic], if any, is tried first
         where the goal is large only by the digits of its literals: it
         normalizes a few operators over wide words at once, where the
         circuits are wide. *)
      fun shared_circuit arithmetic rest target =
        let
          fun word_graph target =
            rewrite_profile "rewrite(18)(word-graph)"
              (SmtResource.with_resource_step_time
                "BitVector" "word-circuit-replay"
                (SmtNonlinearAbstract.prove word_prover)) target
          val legacy =
            case arithmetic of
              NONE => rest
            | SOME first => bv_next_rung first rest
          fun circuit target = bv_next_rung word_graph legacy target
          (* [circuit], but for a goal of few operators over wide literals *)
          fun large target =
            case arithmetic of
              SOME first =>
                if circuit_nodes_within 256 target then
                  bv_next_rung first (bv_next_rung word_graph rest) target
                else circuit target
            | NONE => circuit target
        in
          (if SmtResource.term_nodes_up_to word_rewrite_order_threshold target
                <= word_rewrite_order_threshold then
             bv_next_rung legacy word_graph target
           (* SAT observes quantified formulas as opaque atoms.  First
              isolate checked body equalities by binder congruence rather
              than expand their word circuits beneath the binder.  A decline,
              or a breach of the congruence's size limit or budget, still
              reaches the complete circuit path. *)
           else if SmtResource.contains Term.is_abs target then
             bv_next_rung
               (SmtWordProve.bv_resource_prove_after_admission
                 "rewrite(18)(binder-congruence)" decompose_once)
               circuit target
           else large target)
          handle Refuted =>
            raise ERR "z3_rewrite(BBLAST)"
              "word decision procedure found a counterexample"
        end
      fun rewrite17_production definitions target =
        rewrite_profile "rewrite(17)(translator-definitions+word)"
          (rewrite17 unfold_translation_definitions word_decide_raw
            definitions)
          target
      fun rewrite18 case_id boolean_residue target =
        SmtWordProve.bv_resource_prove_after_admission case_id
          (fn target =>
            let
              (* A Boolean consequence of lowered word atoms can be proved
                 without expanding the atoms.  SAT's checked propositional
                 proof is only a preflight for the lowered Boolean route;
                 a counterexample to the abstraction is inconclusive. *)
              fun propositional target =
                rewrite_profile "rewrite(18)(lowered-boolean-sat)"
                  (SmtResource.with_resource_step_time "Skeleton"
                    "z3-lowered-bv-propositional"
                    (fn target =>
                      (SmtResource.check_nodes "z3-lowered-bv-propositional"
                         SmtResource.term_nodes_up_to
                         SmtResource.max_bitblast_term_nodes target;
                       SmtSkeletonProve.checked_sat_prove target))) target
                handle Feedback.HOL_ERR _ =>
                  raise ERR "bv_rewrite_prove"
                    "lowered Boolean abstraction declined"
              (* Congruence can isolate a small word rewrite inside any
                 shared application skeleton.  BBLAST remains complete. *)
              val word_route = bv_next_rung decompose_once
                (rewrite_profile "rewrite(18)(BBLAST)"
                  (SmtNonlinearAbstract.prove
                    (HOLFlags.with_bflags
                      [(blastLib.print_counterexamples, false)]
                      (bblast target))))
            in
              if boolean_residue then
                bv_next_rung propositional word_route target
              else word_route target
            end) target
    in
      case route of
        DirectBV occurring =>
          shared_circuit (SOME (word_arithmetic rewrite_profile))
            (if List.null occurring then
               rewrite18 "rewrite(18)" false
             else
               bv_next_rung (rewrite17_production occurring)
                 (rewrite18 "rewrite(18)" false)) target
      | LoweredBV =>
          (* Boolean fpa2bv residue bypasses inapplicable WORD_ARITH and
             definition scans, but uses the same gated complete BBLAST. *)
          shared_circuit NONE
            (rewrite18 "rewrite(18)(lowered-bv)" true) target
      | DefinedBV occurring => rewrite17_production occurring target
      | OutsideBV =>
          raise ERR "bv_rewrite_prove" "goal is outside the BV rewrite family"
    end

  (* Preserve contiguous slices as one extraction instead of expanding a
     separate word-width schema for every node in a long concat spine. *)
  fun concat_extract_conv term =
    let
      val (left, right) = wordsSyntax.dest_word_concat term
      val (high, left_low, source, _) = wordsSyntax.dest_word_extract left
      val (middle, low, other_source, _) = wordsSyntax.dest_word_extract right
      val _ = Term.aconv source other_source andalso
        numSyntax.dest_numeral left_low =
          Arbnum.plus1 (numSyntax.dest_numeral middle) orelse
        raise Conv.UNCHANGED
      (* Simplify only the bounded schema, before inserting a shared word. *)
      val variable = Term.genvar (Term.type_of source)
      val theorem = Drule.ISPECL [high, middle, low, variable]
        (Thm.INST_TYPE
          [{redex = Type.beta, residue = wordsSyntax.dim_of left},
           {redex = Type.gamma, residue = wordsSyntax.dim_of right},
           {redex = Type.delta, residue = wordsSyntax.dim_of term}]
          wordsTheory.CONCAT_EXTRACT)
      val theorem = simpLib.SIMP_RULE
        (simpLib.++ (bossLib.arith_ss, wordsLib.SIZES_ss)) [] theorem
      val theorem = Thm.INST [{redex = variable, residue = source}] theorem
      val _ = Term.aconv (boolSyntax.lhs (Thm.concl theorem)) term orelse
        raise Conv.UNCHANGED
    in theorem end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  fun concat_compact_conv term =
    let val (left, right) = wordsSyntax.dest_word_concat term
    in
      if wordsSyntax.is_word_literal left andalso
         wordsSyntax.is_word_literal right then wordsLib.WORD_EVAL_CONV term
      else concat_extract_conv term
    end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  (* Compact contiguous slices and lists of projections before blasting. *)
  fun fresh_word_prove (state : state) word_prover target =
    let
      fun compact term =
        if bitstringSyntax.is_v2w term then
          SmtListedBits.conv (#listed_bit_schemas state) term
        else concat_compact_conv term
      val normalized = if SmtResource.contains (fn subterm =>
          wordsSyntax.is_word_concat subterm orelse
          bitstringSyntax.is_v2w subterm) target then
        SmtReplayCanon.dag_rewrite_conv compact target
      else Thm.REFL target
      val theorem = word_prover (#word_context state)
        (boolSyntax.rhs (Thm.concl normalized))
    in Thm.EQ_MP (Thm.SYM normalized) theorem end

  fun divider_word_prove (state : state) retained target =
    #2 (SmtWordDivider.prove_division (#word_dividers state)
      (#word_context state) retained target)

  fun division_prove_with divider target =
    if SmtWordDivider.contains_division target then
      SmtResource.or_else
        (fn () => SmtWordRewrite.prove target)
        (fn () => divider target)
    else raise ERR "division_prove_with" "no word division"

  exception Refuted_bit_claim

  (* Proves [equation] from the definitions of the fresh bits in it. *)
  fun bit_definition_prove_using blast packed_owner state =
    let
      (* A packed carrier affects word admission only. Provisional carriers
         do not contribute assumptions to the proof of its bits. *)
      fun has_packed_carrier target =
        case packed_owner of NONE => false
        | SOME owns => SmtResource.exists_dag
            (fn term => Term.is_var term andalso owns term) target
      fun word_prover context target =
        if has_packed_carrier target then
          SmtWordGraph.prove_with_retained_in context target
        else case SmtWordGraph.prove_outcome_in context target of
          SmtWordGraph.Proved theorem => theorem
        | SmtWordGraph.Refuted => raise Refuted_bit_claim
    in
      fn definitions => fn equation =>
        blast (fn target => SmtResource.or_else
          (fn () => fresh_word_prove state word_prover target)
          (fn () => division_prove_with
            (divider_word_prove state (has_packed_carrier target)) target))
          definitions equation
    end

  fun bit_definition_prove (state : state) =
    let
      val words = #packed_words state
      val owner = if Redblackmap.numItems words = 0 then NONE else
        SOME (fn term => Option.isSome (Redblackmap.peek (words,term)))
      val prove = bit_definition_prove_using
        SmtFpProve.definition_bitblast_prove_with owner state
    in fn definitions => fn equation =>
      prove definitions equation
      handle Refuted_bit_claim => Library.sat_counterexample ()
    end

  (* [state] with [definitions] of fresh bits and the theorems that they
     prove. *)
  fun define_bits (state : state, definitions, theorems) =
    state_define_with_fresh_bits
      (List.foldl (fn (theorem, state) => state_cache_thm state theorem)
         state theorems)
      definitions
      (HOLset.addList
         (#fresh_bits state, List.map boolSyntax.lhs definitions))

  structure Fresh = Z3_FreshDefinitions

  type claim = {
    target : Term.term,
    names : Term.term list,
    checked : ((int * IntInf.int) list, bit_check) Redblackmap.dict ref
  }

  fun undefined_numbered (state : state) variable =
    Term.type_of variable = Type.bool andalso
    HOLset.member (#flexible_vars state, variable) andalso
    Fresh.numbered variable

  (* Follow definitions of the names in a claim before looking for word
     owners. Several claims can refer to the same chain of word aliases. *)
  fun fresh_bit_targets (state : state) data =
    let
      val edges = ref (Redblackmap.mkDict Term.compare)
      fun parents name =
        case Redblackmap.peek (!edges, name) of
          SOME found => found
        | NONE =>
            let
              val definitions =
                case Redblackmap.peek (#definitions_by_lhs state, name) of
                  NONE => []
                | SOME equations => List.filter SmtFpProve.pure_word_definition
                    (HOLset.listItems equations)
              val found = (definitions, HOLset.listItems
                (SmtReplayImport.FVL_dag (List.map boolSyntax.rhs definitions)
                  Term.empty_tmset))
            in edges := Redblackmap.insert (!edges, name, found); found end
      fun reachable [] _ found = found
        | reachable (name :: rest) seen found =
            if HOLset.member (seen, name) then reachable rest seen found
            else
              let val (definitions, dependencies) = parents name
              in reachable (dependencies @ rest) (HOLset.add (seen, name))
                     (definitions @ found)
              end
      val compare = SmtSkeletonProve.new_semantic_order ()
      fun collect ({target, variables, oriented} : Fresh.rewrite,
                   (targets, by_target, pending)) =
        let val variables = HOLset.listItems (Susp.force variables)
        in
          if List.exists (undefined_numbered state) variables andalso
             SmtResource.exists_dag
               (wordsSyntax.is_word_type o Term.type_of) target
          then
            let
              val start = oriented ()
              val known = reachable variables Term.empty_tmset []
              val normalized =
                if List.null known then Thm.REFL start
                else
                  (Library.checked_definition_rewrite_conv
                     (List.map Thm.ASSUME known) start
                   handle Conv.UNCHANGED => Thm.REFL start)
              val target = boolSyntax.rhs (Thm.concl normalized)
              val variables =
                if List.null known then variables else HOLset.listItems
                  (SmtReplayImport.free_variables_dag target)
              val names = List.filter (undefined_numbered state) variables
              val previous = Redblackmap.peek (by_target, target)
            in
              if List.null names then (targets, by_target, pending)
              else
                ((case previous of NONE => (target, names) :: targets
                  | SOME _ => targets),
                 Redblackmap.insert (by_target, target, normalized ::
                   Option.getOpt (previous, [])),
                 List.foldl (fn (variable, pending) =>
                   if wordsSyntax.is_word_type (Term.type_of variable) andalso
                      HOLset.member (#flexible_vars state, variable) then
                     HOLset.add (pending, variable)
                   else pending) pending variables)
            end
          else (targets, by_target, pending)
        end
        handle Conv.UNCHANGED => (targets, by_target, pending)
    in
      List.foldl collect ([], Redblackmap.mkDict compare, Term.empty_tmset)
        (Fresh.rewrites data)
    end

  val initial_bit_slice = SmtResource.max_bitblast_step_time

  fun check_claim (checks : bit_checks) packed prove_bits initial_slice
      budget on_failure ({target, checked, ...} : claim)
      (assignments : Fresh.assignment list) =
    let
      val key = List.map (fn {owner, bit, ...} => (owner, bit)) assignments
      fun run budget =
        let
          val definitions = List.map (Susp.force o #definition) assignments
          val obligation = (target, Listsort.sort Term.compare definitions,
                            packed)
          fun prove () =
            let
              val prove = SmtWordProve.bv_dag_resource_prove_after_admission
                "z3-fresh-bits" (prove_bits definitions)
            in
              SmtResource.budget_rung (fn () => prove target)
                (case budget of SmtResource.Initial => SmtResource.Budgeted
                 | _ => SmtResource.Unbudgeted)
            end
          fun bounded slice =
            case SmtResource.try_cpu_slice slice prove () of
              SOME (SOME theorem) => Proven theorem
            | _ => Stopped slice
          fun attempt () =
            (case budget of
               SmtResource.Initial => bounded initial_slice
             | SmtResource.Slice slice => bounded slice
             | SmtResource.Unlimited => Proven (valOf (prove ())))
            handle Refuted_bit_claim => Refuted_bit
                 | Feedback.HOL_ERR _ => Failed
          val allowance = (SmtResource.step_factor (),
            case budget of SmtResource.Initial => true | _ => false)
          fun save result =
            checks := Redblackmap.insert (!checks, obligation, result)
          fun fresh declined = profile "fresh-bits(claim-check)" (fn () =>
            let
              val ((result, exceeded_step), exceeded_local) =
                SmtResource.track_local_limits
                  (SmtResource.track_step_breach attempt) ()
              val _ = case result of
                Proven theorem => save (Checked_bit theorem)
              | Refuted_bit => save Checked_bit_refutation
              | Failed =>
                  if exceeded_step orelse exceeded_local then ()
                  else save (Declined_bit_at (allowance :: declined))
              | Stopped _ => ()
            in result end) ()
          fun reuse result = profile "fresh-bits(claim-reuse)" result ()
          val result =
            case Redblackmap.peek (!checks, obligation) of
              SOME (Checked_bit theorem) => reuse (fn () =>
                Proven (SmtSkeletonProve.exact_conclusion target theorem))
            | SOME Checked_bit_refutation => reuse (fn () => Refuted_bit)
            | SOME (Declined_bit_at declined) =>
                if List.exists (fn saved => saved = allowance) declined
                then reuse (fn () => Failed) else fresh declined
            | NONE => fresh []
          val () = checked := Redblackmap.insert (!checked, key, result)
          val () = case result of
            Failed => on_failure () | Refuted_bit => on_failure () | _ => ()
        in result end
    in
      case Redblackmap.peek (!checked, key) of
        NONE => run budget
      | SOME (result as Stopped previous) =>
          (case budget of
             SmtResource.Initial =>
               if Time.< (previous, initial_slice) then run budget else result
           | SmtResource.Slice next =>
               if Time.< (previous, next) then run budget else result
           | SmtResource.Unlimited => run budget)
      | SOME result => result
    end

  (* Evaluate neighbouring concrete inputs before lowering a word circuit.
     Each pair of evaluations fixes the other inputs and changes one bit. *)
  fun sample_bit_support source variables (owners : Fresh.owner list)
      maximum =
    let
      val bool_variables = List.filter
        (fn variable => Term.type_of variable = Type.bool) variables
      val bools = List.map
        (fn variable => Thm.ASSUME (boolSyntax.mk_eq (variable, boolSyntax.F)))
        bool_variables
      fun word_definition ({word, width, ...} : Fresh.owner, value) =
        Thm.ASSUME (boolSyntax.mk_eq
          (word, wordsSyntax.mk_word (value, Arbnum.fromLargeInt width)))
      fun evaluate_ground valuation =
        let
          val ground = Library.checked_definition_rewrite_conv
            (List.map word_definition valuation @ bools) source
          val result =
            wordsLib.WORD_EVAL_CONV (boolSyntax.rhs (Thm.concl ground))
          val value = boolSyntax.rhs (Thm.concl result)
        in
          if Term.aconv value boolSyntax.T then SOME true
          else if Term.aconv value boolSyntax.F then SOME false
          else NONE
        end
        handle Conv.UNCHANGED => NONE
             | Feedback.HOL_ERR _ => NONE
      val evaluations = ref
        (Redblackmap.mkDict (List.collate Arbnum.compare))
      val sampled_inputs = ref
        (Redblackset.empty (List.collate Arbnum.compare))
      fun evaluate valuation =
        let val key = List.map #2 valuation in
          case Redblackmap.peek (!evaluations, key) of
            SOME value => value
          | NONE =>
              let val value = evaluate_ground valuation
              in
                evaluations := Redblackmap.insert (!evaluations, key, value);
                value
              end
        end
      datatype word_value = Zero | One | AllOnes
      val corners = [Zero, One, AllOnes]
      fun value Zero _ = Arbnum.zero
        | value One _ = Arbnum.one
        | value AllOnes ({width, ...} : Fresh.owner) =
            Arbnum.- (Arbnum.pow (Arbnum.two, Arbnum.fromLargeInt width),
              Arbnum.one)
      val compare = Lib.pair_compare (Int.compare, IntInf.compare)
      val seen = ref (Redblackset.empty compare)
      exception Enough
      fun add key =
        (seen := Redblackset.add (!seen, key);
         if Redblackset.numItems (!seen) > maximum then raise Enough else ())
      fun test_new valuation =
        case evaluate valuation of
          NONE => ()
        | SOME original =>
            let
              fun walk _ [] = ()
                | walk prior ((owner as {width,id,...}, value) :: rest) =
                    let
                      fun flip bit weight =
                        if bit = width then ()
                        else
                          (if Redblackset.member (!seen, (id, bit)) then ()
                           else
                             let
                               val toggled = if Arbnum.mod
                                 (Arbnum.div (value, weight), Arbnum.two) =
                                   Arbnum.zero then Arbnum.+ (value, weight)
                                 else Arbnum.- (value, weight)
                             in
                               case evaluate (List.revAppend (prior,
                                   (owner, toggled) :: rest)) of
                                 SOME after =>
                                   if original <> after then add (id, bit)
                                   else ()
                               | NONE => ()
                             end;
                           flip (bit + 1) (Arbnum.times2 weight))
                    in flip 0 Arbnum.one; walk ((owner,value) :: prior) rest end
            in walk [] valuation end
      fun test valuation =
        let val key = List.map #2 valuation in
          if Redblackset.member (!sampled_inputs, key) then ()
          else
            (sampled_inputs := Redblackset.add (!sampled_inputs, key);
             test_new valuation)
        end
      fun sample common override = List.map
        (fn owner : Fresh.owner =>
           (owner, value (case override of
              SOME (id, changed) => if #id owner = id then changed else common
            | NONE => common) owner)) owners
      fun variations common =
        List.app (fn {id, ...} : Fresh.owner =>
          List.app (fn changed =>
            if changed = common then ()
            else test (sample common (SOME (id, changed)))) corners) owners
    in
      (List.app (fn value => test (sample value NONE)) corners;
       List.app variations corners;
       false)
      handle Enough => true
    end

  (* A bit-only formula can depend on at most as many independent word bits
     as there are names to replace. After a failed placement, establish
     whether the other side needs more bits than any placement can supply.
     A bit counts only if HOL witnesses a change in the word side's
     value when that bit alone is flipped. Distinct word variables are the
     only eligible owners here, and the Boolean side contains no word input
     outside the names, so missing that bit makes universal equality
     impossible. *)
  fun bit_support owners names target =
    let
      val (left, right) = boolSyntax.dest_eq target
      fun contains_word term = SmtResource.exists_dag
        (wordsSyntax.is_word_type o Term.type_of) term
      fun inspect source =
        let
          val free = SmtReplayImport.free_variables_dag source
          val source_owners = List.filter (fn {word, ...} : Fresh.owner =>
            Term.is_var word andalso HOLset.member (free, word)) owners
          val maximum = IntInf.fromInt (List.length names)
          val variables = HOLset.listItems free
          fun width ({width, ...} : Fresh.owner, total) = width + total
          val total = List.foldl width 0 source_owners
          fun depends word width bit =
            let
              val value = Arbnum.pow (Arbnum.two, Arbnum.fromLargeInt bit)
              val mask = wordsSyntax.mk_word (value, Arbnum.fromLargeInt width)
              val toggled = wordsSyntax.mk_word_xor (word, mask)
              val replace = Thm.ASSUME (boolSyntax.mk_eq (word, toggled))
              val changed = SmtReplayCanon.dag_orientation_conv
                (fn term =>
                   if Term.aconv word term then replace
                   else raise Conv.UNCHANGED)
                source
              val other = boolSyntax.rhs (Thm.concl changed)
              val invariant = boolSyntax.mk_eq (source, other)
              fun witness () =
                let
                  val theorem = Library.contain_sat blastLib.BBLAST_PROVE
                    (boolSyntax.list_mk_exists
                      (variables, boolSyntax.mk_neg invariant))
                  val () = Library.check_oracle_tags "Z3 replay"
                    "fresh bit dependence" theorem
                in true end
                handle Feedback.HOL_ERR _ => false
            in
              (case SmtWordGraph.prove_outcome invariant of
                 SmtWordGraph.Refuted => true
               | SmtWordGraph.Proved _ => false)
              handle Feedback.HOL_ERR _ => witness ()
            end
            handle Conv.UNCHANGED => false
          val next_bit = ref (source_owners, 0, maximum + 1, total)
          fun exact () =
            let
              val (rest, bit, needed, remaining) = !next_bit
            in
              if needed = 0 then true
              else if remaining < needed then false
              else
                case rest of
                  [] => false
                | ({word, width, ...} : Fresh.owner) :: tail =>
                    (next_bit :=
                       (if bit = width then (tail, 0, needed, remaining)
                        else (rest, bit + 1,
                          if depends word width bit then needed - 1
                          else needed, remaining - 1));
                     exact ())
            end
        in
          if total <= maximum orelse
             List.exists (fn name => HOLset.member (free, name)) names then
            NONE
          else SOME {sample = fn () =>
            sample_bit_support source variables source_owners
              (List.length names), exact = exact}
        end
    in
      if not (contains_word right) then inspect left
      else if not (contains_word left) then inspect right
      else NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  (* Provisional evidence lets a word participate in bit allocation.
     The bit theorem still has to hold for that word in its own right. *)
  fun packed_carriers (state : state) words =
    let
      val flexible = #flexible_vars state
      val evidence = Fresh.related_packs (#fresh_data state) flexible words
    in List.concat (List.map (Fresh.packed_carriers
      {declared= #var_set state, flexible=flexible}) evidence) end

  (* A candidate must cover and prove every required rewrite. The indexed
     prefix check looks only at claims that gained a name in this block. *)
  fun choose_bits (state : state) data =
    let
      val (targets, bridges, pending) = profile "fresh-bits(targets)"
        (fresh_bit_targets state) data
      val hinted = packed_carriers state pending
      val packed = HOLset.addList (Term.empty_tmset,
        Redblackmap.listKeys (#packed_words state) @ hinted)
      val owner = if HOLset.isEmpty packed then NONE else
        SOME (fn term => HOLset.member (packed,term))
      val check = check_claim (#proposed_bit_checks state)
        (HOLset.listItems packed)
      val prove_bits = bit_definition_prove_using
        SmtFpProve.definition_bitblast_uncapped_with owner state
      val {claims, candidates, owners} = profile "fresh-bits(placements)"
        Fresh.proposals {data=data, targets=List.rev targets,
         definitions= #definition_hyps state,
         assertions=HOLset.listItems (#allowed_asserted_hyps state),
         packed=HOLset.listItems packed}
      val owners_by_id = Vector.fromList owners
      fun owner_width id = #width (Vector.sub (owners_by_id, id))
      fun measure {target, names, owners} =
        (SmtResource.dag_nodes_up_to SmtResource.max_bv_replay_term_nodes
           target,
         ({target=target, names=names, checked=ref (Redblackmap.mkDict
             (List.collate (Lib.pair_compare (Int.compare, IntInf.compare))))}
          : claim, owners))
      val ranked = List.map #2 (Listsort.sort
        (fn ((a, _), (b, _)) => Int.compare (a, b)) (List.map measure claims))
      val claims = List.map #1 ranked
      val claims_by_id = Vector.fromList claims
      val competing = List.length owners > 1
      val divides = Vector.map (fn claim => competing andalso
        SmtWordDivider.contains_division (#target claim)) claims_by_id
      val division_claims = Vector.foldri (fn (index,divides_here,found) =>
        if divides_here then Vector.sub (claims_by_id,index) :: found
        else found) [] divides
      fun division_score (proposal : Fresh.proposal) =
        let
          fun score ({target,names,...} : claim, total) =
            let
              val facts = List.map (fn name =>
                Thm.ASSUME (Susp.force (#definition
                  (Redblackmap.find (proposal,name))))) names
              val rewrite = Library.checked_definition_rewrite_conv facts
              val residue = boolSyntax.rhs (Thm.concl (rewrite target))
            in SmtResource.saturated_add total
              (SmtWordDivider.unmatched (#word_dividers state) residue) end
        in List.foldl score 0 division_claims end
      exception PausePlacement
      val layout_preview : (unit -> unit) option ref = ref NONE
      fun checkpoint_layout () =
        Option.app (fn check => check ()) (!layout_preview)
      (* Ranking is speculative. Look at most one position per available
         owner within a split-query CPU slice. A zero score can be tried
         immediately, and unscored placements keep the original sequence. *)
      fun rank_division choices = seq.delay (fn () =>
        let
          val clock = SmtThreadClock.start ()
          val budget = SmtResource.max_split_query_time
          val lookahead = length owners
          fun remaining () =
            let val elapsed = Time.fromReal (SmtThreadClock.seconds clock)
            in
              if Time.< (elapsed,budget) then Time.- (budget,elapsed)
              else Time.zeroTime
            end
          fun compare ((score1,index1,_),(score2,index2,_)) =
            Lib.pair_compare (Int.compare,Int.compare)
              ((score1,index1),(score2,index2))
          fun finish ranked rest =
            seq.append (seq.fromList (List.map #3
              (Listsort.sort compare ranked))) rest
          fun score candidate =
            profile "fresh-bits(division-score)"
              (SmtResource.optional_step_metadata division_score) candidate
            handle Conv.UNCHANGED => NONE
          fun preview rest =
            let
              fun check () =
                if Time.<= (remaining (),Time.zeroTime)
                then raise PausePlacement else ()
              fun enter () =
                let val previous = !layout_preview
                in layout_preview := SOME check; previous end
              fun leave previous = layout_preview := previous
            in Portable.bracket enter leave (fn _ => SOME (seq.cases rest)) end
            handle PausePlacement => NONE
          fun rank index ranked rest =
            if index = lookahead orelse Time.<= (remaining (),Time.zeroTime)
            then finish ranked rest
            else
              case if null ranked then SOME (seq.cases rest)
                   else preview rest of
                NONE => finish ranked rest
              | SOME NONE => finish ranked seq.empty
              | SOME (SOME (candidate,other)) =>
                  let
                    val allowance = remaining ()
                    val scored = if Time.<= (allowance,Time.zeroTime) then NONE
                      else Option.join
                        (SmtResource.try_cpu_slice allowance score candidate)
                  in
                    case scored of
                      SOME 0 => seq.cons candidate (finish ranked other)
                    | SOME value =>
                        rank (index + 1) ((value,index,candidate) :: ranked)
                          other
                    | NONE => finish ranked (seq.cons candidate other)
                  end
        in rank 0 [] choices end)
      (* The support test needs at least one witness per indispensable bit.
         When there are fewer block orders, just check the placements. *)
      fun enough_orders owners needed =
        needed <= 1 orelse
        owners > 1 andalso enough_orders (owners - 1)
          ((needed - 1) div owners + 1)
      (* A speculative witness must cost much less than a full check. *)
      val brief_bit_slice = SmtResource.speculative_word_time
      fun support slice work =
        SmtResource.try_cpu_slice slice
          (fn () => profile "fresh-bits(support)" work ()
             handle Feedback.HOL_ERR _ => false) ()
      val variable_owners = List.all (fn {word, ...} : Fresh.owner =>
        Term.is_var word andalso
        not (HOLset.member (packed, word)))
        owners
      exception ImpossibleSupport
      fun refute (SOME true) = raise ImpossibleSupport
        | refute _ = ()
      val support_checks = Vector.fromList (List.map
        (fn ({target, names, ...} : claim, active) =>
           let
             val num_active = Redblackset.numItems active
             val checks = Susp.delay (fn () =>
               if variable_owners then
                 bit_support (List.map (fn id => Vector.sub (owners_by_id, id))
                   (Redblackset.listItems active)) names target
               else NONE)
             val sampled = ref false
             val sample = Susp.delay (fn () =>
               (sampled := true;
                case Susp.force checks of
                  SOME {sample, ...} => refute (support brief_bit_slice sample)
                | NONE => ()))
             val worth_sampling = Susp.delay (fn () =>
               num_active > 1 andalso Option.isSome (Susp.force checks)
               andalso SmtFpProve.use_word_graph target)
             val failures = ref (0 : IntInf.int)
             val next_stage = ref
               (if enough_orders num_active (List.length names + 1)
                then SOME (2 : IntInf.int, brief_bit_slice)
                else NONE)
             (* Charge a slice only after distinct checked failures. Double
                both the interval and the next slice when a stage stops.
                Completed bit checks stay available at the next stage. *)
             fun failed () =
               if not competing then ()
               else
                 (Susp.force sample;
                  failures := !failures + 1;
                  case !next_stage of
                    SOME (threshold, slice) =>
                      if !failures < threshold then ()
                      else
                        (case Susp.force checks of
                           NONE => next_stage := NONE
                         | SOME {exact, ...} =>
                             (case support slice exact of
                                SOME true => raise ImpossibleSupport
                              | SOME false => next_stage := NONE
                              | NONE => next_stage := SOME
                                  (threshold * 2, Time.+ (slice, slice))))
                  | NONE => ())
           in
             {sample=sample, sampled=sampled, failed=failed,
              worth_sampling=worth_sampling}
           end) ranked)
      val by_name = Vector.foldli
        (fn (id, claim, index) =>
           List.foldl (fn (name, index) =>
             Redblackmap.insert (index, name,
               id :: Option.getOpt (Redblackmap.peek (index, name), [])))
             index (#names claim))
        (Redblackmap.mkDict Term.compare) claims_by_id
      fun affected names =
        List.foldl (fn (name, affected) =>
          Redblackset.addList (affected, Redblackmap.find (by_name, name)))
          (Redblackset.empty Int.compare) names
      (* Equal-width placed owners can exchange blocks without changing
         the remaining layout. Different widths might have only one fit. *)
      fun swappable assignments =
        let
          fun seek _ [] = false
            | seek by_width (({owner, ...} : Fresh.assignment) :: rest) =
                let val width = owner_width owner
                in
                  case Redblackmap.peek (by_width, width) of
                    SOME other => owner <> other orelse seek by_width rest
                  | NONE => seek (Redblackmap.insert (by_width, width, owner))
                              rest
                end
        in seek (Redblackmap.mkDict IntInf.compare) assignments end
      fun viable (new, proposal) =
        List.all
          (fn id =>
             let
               val claim = Vector.sub (claims_by_id, id)
               val used = List.mapPartial
                 (fn name => Redblackmap.peek (proposal, name)) (#names claim)
               val {sample, sampled, failed, worth_sampling} =
                 Vector.sub (support_checks, id)
               fun check_initial slice =
                 check prove_bits slice SmtResource.Initial failed
                   claim used
               fun viable_result Failed = false
                 | viable_result Refuted_bit = false
                 | viable_result _ = true
             in
               if List.length used < List.length (#names claim) orelse
                  Vector.sub (divides,id)
               then true
               else if Option.isSome (!layout_preview)
               then raise PausePlacement
               else if !sampled orelse not (Susp.force worth_sampling)
                       orelse not (swappable used) then
                 viable_result (check_initial initial_bit_slice)
               else
                 case check_initial brief_bit_slice of
                   Proven _ => true
                 | Failed => false
                 | Refuted_bit => false
                 | Stopped _ =>
                     (Susp.force sample;
                      viable_result (check_initial initial_bit_slice))
             end)
          (Redblackset.listItems (affected new))
      fun judge budget proposal =
        let
          val remaining =
            case budget of
              SmtResource.Slice slice =>
                let val clock = SmtThreadClock.start ()
                in fn () =>
                  let val elapsed = Time.fromReal (SmtThreadClock.seconds clock)
                  in
                    if Time.< (elapsed, slice) then
                      SOME (SmtResource.Slice (Time.- (slice, elapsed)))
                    else NONE
                  end
                end
            | _ => fn () => SOME budget
          fun each ([], answers) = SmtResource.Chosen (proposal, answers)
            | each (claim :: claims, answers) =
                case remaining () of
                  NONE => SmtResource.Deferred
                | SOME budget =>
                    let
                      val used = List.map (fn name =>
                        Redblackmap.find (proposal, name)) (#names claim)
                    in
                      case check prove_bits initial_bit_slice budget
                             (fn () => ()) claim used of
                        Proven thm => each (claims, thm :: answers)
                      | Failed => SmtResource.Declined
                      | Refuted_bit => SmtResource.Declined
                      | Stopped _ => SmtResource.Deferred
                    end
        in each (claims, []) end
      fun chosen (proposal, theorems) =
        let
          fun record theorem table =
            List.foldl (fn (bridge, table) =>
              let val proved = Thm.EQ_MP (Thm.SYM bridge) theorem
              in Redblackmap.insert (table, Thm.concl proved, proved) end)
              table (Redblackmap.find (bridges, Thm.concl theorem))
          val theorems = List.foldl (fn (theorem, table) =>
            record theorem table) (Redblackmap.mkDict
              (SmtSkeletonProve.new_semantic_order ())) theorems
          val definitions = List.map
            (Susp.force o #definition o #2) (Redblackmap.listItems proposal)
        in {definitions=definitions, theorems=theorems} end
    in
      let
        val rank = not (null division_claims)
        val choices = candidates {viable=viable,
          checkpoint=if rank then SOME checkpoint_layout else NONE}
        val choices = if rank then rank_division choices else choices
      in Option.map chosen (SmtResource.search_candidates
        (Time.+ (initial_bit_slice, initial_bit_slice)) judge choices) end
      handle ImpossibleSupport => NONE
    end

  (* Install a proposal only in a compatible proof context. The same
     choice and exact proof cache are shared across replay contexts. *)
  fun with_proposed_bits (state : state) variables target =
    let
      fun apply NONE = (state, false)
        | apply (SOME ({definitions, theorems} : chosen_bits)) =
            let
              fun defined definition = HOLset.member
                (#fresh_bits state, boolSyntax.lhs definition)
              val new = List.filter (not o defined) definitions
              fun clashes definition =
                not (HOLset.member
                  (#flexible_vars state, boolSyntax.lhs definition)) andalso
                not (HOLset.member (#definition_hyps state, definition))
            in
              if List.null new orelse List.exists clashes definitions
              then (state, false)
              else
                let val installed = Redblackmap.foldl
                      (fn (_, theorem, s) =>
                        state_divider_hypotheses s theorem)
                      state theorems
                in (define_bits (installed, new, []), true) end
            end
      fun applicable () =
        Option.isSome (HOLset.find (undefined_numbered state) (variables ()))
        andalso SmtResource.exists_dag
          (wordsSyntax.is_word_type o Term.type_of) target
      fun search data =
        let
          val (found, breached) = SmtResource.track_step_breach
            (profile "fresh-bits(proposal)" (choose_bits state)) data
          val saved =
            if breached andalso not (Option.isSome found) then
              Bounded_miss (SmtResource.step_factor (), data)
            else Searched found
        in #proposed_bits state := saved; apply found end
    in
      case !(#proposed_bits state) of
        Searched NONE => (state, false)
      | Searched found =>
          if applicable () then apply found else (state, false)
      | Unsearched data =>
          if applicable () then search data else (state, false)
      | Bounded_miss (factor, data) =>
          if not (applicable ()) then (state, false)
          else if factor = SmtResource.step_factor () then
            (SmtResource.step_breached (); (state, false))
          else search data
    end

  fun has_fresh_bit (state : state) variables =
    Option.isSome (HOLset.find
      (fn variable => HOLset.member (#fresh_bits state, variable)) variables)

  fun bv_rewrite_prove word_arithmetic rewrite_profile pre_bblast
      remember_refutation (state : state) =
    bv_rewrite_prove_with_word_prover
      (if HOLset.isEmpty (#fresh_bits state) then
         SmtWordGraph.prove_in (#word_context state)
       else fresh_word_prove state SmtWordGraph.prove_in) word_arithmetic
      rewrite_profile SmtWordProve.has_word_atom
      (fn target => not (HOLset.isEmpty (#fresh_bits state)) andalso
        has_fresh_bit state (SmtReplayImport.free_variables_dag target))
      pre_bblast (#translation_definitions state) remember_refutation

  (* Check the listed bits of the word as it stands. A proof-local source
     stays flexible for a later definition of the whole word. *)
  fun define_stated_bits
      (link : Z3_FreshDefinitions.link, state : state) =
    let
      val {definitions, equation, ...} = link
      fun available definition =
        HOLset.member (#flexible_vars state, boolSyntax.lhs definition)
      fun conflicts definition =
        not (available definition) andalso
        not (HOLset.member (#definition_hyps state, definition))
      val new = List.filter available definitions
    in
      if #kind link <> Fresh.ListedBits orelse
         List.null new orelse List.exists conflicts definitions then state
      else
        let
          val theorem = profile "fresh-bits(definition-proof)"
            (bit_definition_prove state
               (new @ definitions_of state
                  (SmtReplayImport.free_variables_dag equation)))
            equation
        in
          define_bits (state, new, [theorem])
        end
        handle Feedback.HOL_ERR _ => state
    end

  fun packed_field (state : state) word =
    Susp.force (#fields (Redblackmap.find (#packed_words state, word)))

  fun packed_facts (state : state) =
    List.mapPartial (fn (word, witness) =>
      case Redblackmap.peek (#definitions_by_lhs state, word) of
        SOME definitions =>
          if HOLset.numItems definitions = 1 then SOME witness
          else NONE
      | NONE => NONE) (Redblackmap.listItems (#packed_words state))

  (* A word-only turn can use the aliases justified by two active packs
     as well. Project onto a word already in the goal without expanding the
     floating-point source into a bit circuit. *)
  fun packed_word_alias_prove (state : state) variables target =
    let
      val witnesses = List.filter
        (fn {word, ...} : SmtFpProve.packed_witness =>
          HOLset.member (variables, word)) (packed_facts state)
      val () = case witnesses of
        _ :: _ :: _ => ()
      | _ => raise ERR "packed_word_alias_prove" "no pair of packed words"
      val conversion = SmtFpProve.rewrite_packed witnesses target
      val residue = boolSyntax.rhs (Thm.concl conversion)
      val () = if Portable.pointer_eq (target, residue) then
          raise ERR "packed_word_alias_prove" "no packed alias in rewrite"
        else ()
      val theorem = SmtFpProve.word_circuit_prove_with
        (fresh_word_prove state SmtWordGraph.prove_with_retained_in) residue
    in
      Thm.EQ_MP (Thm.SYM conversion) theorem
    end

  fun pack_options (state : state) target =
    let
      fun add (_, witness : SmtFpProve.packed_witness, variables) =
        let val source = #source witness in
          if Term.is_var source then HOLset.add (variables, source)
          else variables
        end
      val linked = Redblackmap.foldl add Term.empty_tmset (#packed_words state)
    in
      Fresh.packed_candidates {declared= #var_set state,
        flexible= #flexible_vars state, linked=linked} target
    end

  fun establish_packs state definitions =
    let
      val (packs, choices) = List.partition
        (Option.isSome o SmtFpProve.dest_packed_definition) definitions
      val state = if List.null packs then state else state_define state packs
    in
      if List.null choices then state else define_bits (state, choices, [])
    end

  fun active_packed_signs (state : state) target =
    let
      fun collect (word, signs) =
        case Redblackmap.peek (#definitions_by_lhs state, word) of
          SOME definitions =>
            (case HOLset.listItems definitions of
               [definition] =>
                 if Fresh.is_packed_sign_definition definition
                 then Thm.ASSUME definition :: signs else signs
             | _ => signs)
        | NONE => signs
    in HOLset.foldl collect [] (SmtReplayImport.free_variables_dag target) end

  fun prove_in_packed_context (state : state) choices target =
    let
      val convert =
        if List.null choices then Thm.REFL target
        else Library.checked_definition_rewrite_conv choices target
      val proof = SmtFpProve.fp_prove_with_packed_witnesses
        (SmtWordGraph.prove_with_retained_in (#word_context state))
        (packed_facts state) (boolSyntax.rhs (Thm.concl convert))
    in SOME (Thm.EQ_MP (Thm.SYM convert) proof) end
    handle Feedback.HOL_ERR _ => NONE

  (* Try related field rewrites in the scope of the failing obligation.
     A checked related claim constrains a trial. A claim for which even
     the original state finds no proof leaves that trial unchanged. *)
  fun choose_packs (state : state) target =
    let
      val initial = (state, Term.empty_tmset)
      val options = pack_options state target
      val compare = SmtSkeletonProve.new_semantic_order ()
      val cache = ref (Redblackmap.mkDict
        (Lib.pair_compare (compare, List.collate Term.compare)))
      (* The base replay state is fixed throughout this search. Only the
         trial definitions and the checked conclusion vary. *)
      fun check (trial, known) target definitions =
        let
          val context = HOLset.addList (known, definitions)
          val key = (target, HOLset.listItems context)
          val provisional = establish_packs trial definitions
          val theorem =
            case Redblackmap.peek (!cache, key) of
              SOME result => result
            | NONE =>
                let
                  val choices = active_packed_signs provisional target
                  val result = prove_in_packed_context provisional choices
                    target
                  val () = cache := Redblackmap.insert (!cache, key, result)
                in result end
        in
          case theorem of
            NONE => NONE
          | SOME theorem =>
              let
                val theorem = SmtSkeletonProve.exact_conclusion target theorem
                val used = List.filter (fn definition =>
                  HOLset.member (Thm.hypset theorem, definition)) definitions
                val next =
                  if List.length used = List.length definitions then
                    provisional
                  else establish_packs trial used
              in
                SOME ((next, HOLset.addList (known, used)), theorem)
              end
        end
      fun results (trial as (state, _)) target =
        seq.mapPartial (check trial target)
          (seq.cons [] (pack_options state target))
      fun first candidates continue =
        case seq.cases candidates of
          NONE => NONE
        | SOME (candidate, rest) =>
            case continue candidate of
              SOME result => SOME result
            | NONE => first rest continue
      fun related () =
        let
          val evidence = Fresh.related_packs (#fresh_data state)
            (#flexible_vars state) (SmtReplayImport.free_variables_dag target)
          fun width (_, words) = HOLset.numItems words
          val sorted = Listsort.sort
            (fn (a, b) => Int.compare (width a, width b)) evidence
          fun prepare (claim, _) =
            let
              val canonical =
                boolSyntax.rhs (Thm.concl
                  (SmtReplayCanon.z3_rewrite_canon_conv claim))
                handle Conv.UNCHANGED => claim
                     | Feedback.HOL_ERR _ => claim
            in
              if compare (canonical, target) = EQUAL then NONE
              else SOME (canonical,
                Susp.delay (fn () => results initial canonical))
            end
        in List.mapPartial prepare sorted end
      fun finish proofs ((trial, definitions), theorem) =
        let
          val used = HOLset.intersection (definitions, Thm.hypset theorem)
          val committed =
            if HOLset.numItems used = HOLset.numItems definitions then trial
            else establish_packs state (HOLset.listItems used)
          fun cache (proof, state) =
            if available_hypotheses state proof
            then state_cache_thm state proof
            else state
        in SOME (List.foldl cache committed proofs, theorem) end
      fun satisfy [] (trial as (_, known)) proofs =
            let
              val candidates =
                if HOLset.isEmpty known
                then seq.mapPartial (check initial target) options
                else results trial target
            in first candidates (finish proofs) end
        | satisfy ((claim, initial) :: rest) (trial as (_, known)) proofs =
            let
              val original = HOLset.isEmpty known
              val candidates =
                if original then Susp.force initial
                else results trial claim
              fun continue (trial, theorem) =
                satisfy rest trial (theorem :: proofs)
            in
              case seq.cases candidates of
                SOME (candidate, rest) =>
                  first (seq.cons candidate rest) continue
              | NONE =>
                  if original orelse
                     not (Option.isSome (seq.cases (Susp.force initial))) then
                    satisfy rest trial proofs
                  else NONE
            end
    in
      case seq.cases options of
        NONE =>
          let val choices = active_packed_signs state target in
            if List.null choices then NONE
            else Option.map (fn thm => (state, thm))
              (prove_in_packed_context state choices target)
          end
      | SOME (first, rest) =>
          case seq.cases rest of
            NONE => Option.map (fn ((state, _), thm) => (state, thm))
              (check initial target first)
          | SOME _ => satisfy (related ()) initial []
    end

  fun fp_rewrite refuted state target =
    let
      val facts = Susp.delay (fn () => packed_facts state)
      val prove = SmtFpProve.fp_prove_with_word_prover
        (SmtWordGraph.prove_with_retained_in (#word_context state))
        SmtArithProve.prove refuted (fn () => Susp.force facts)
      val (state, theorem) =
        (state, prove target)
        handle error as Feedback.HOL_ERR _ =>
          case choose_packs state target of
            SOME checked => checked
          | NONE => raise error
    in (state_cache_thm state theorem, theorem) end

  (* This is Boolean normalization underneath a negated existential.
     HOL's simplifier descends through every quantifier, so this procedure
     covers any binder count without a one-binder proforma. *)
  fun quantified_boolean_rewrite_prove target =
    let
      fun dest_negated_exists tm =
        let
          val existential = boolSyntax.dest_neg tm
          val _ = boolSyntax.is_exists existential orelse
            raise ERR "quantified_boolean_rewrite_prove"
              "rewrite operand is not a negated existential"
          val (variables, body) = boolSyntax.strip_exists existential
          val _ = List.null variables andalso
            raise ERR "quantified_boolean_rewrite_prove"
              "negated existential has no binders"
        in body end
      val (left, right) = boolSyntax.dest_eq target
      val _ = (dest_negated_exists left; dest_negated_exists right)
        handle Feedback.HOL_ERR _ =>
        raise ERR "quantified_boolean_rewrite_prove"
          "rewrite is not between negated existential formulas"
    in
      Tactical.TAC_PROOF (([], target),
        bossLib.SIMP_TAC boolSimps.bool_ss [boolTheory.IMP_DISJ_THM])
    end

  fun assert_rewrite_definitions state definitions =
    List.app (fn definition =>
      let val (lhs, _) = boolSyntax.dest_eq definition in
        if HOLset.member (#var_set state, lhs) then ()
        else raise ERR "z3_rewrite"
          ("unification produced a definition outside the proof variable " ^
           "set: " ^ Library.term_to_string definition)
      end) definitions

  (* Canonicalize Boolean polarity before the proof-local unifier.  Even
     negation prefixes are eliminated with NOT_NOT_INTRO; if the remaining
     sides have opposite polarity, NOT_REVERSE reduces the obligation to a
     checked complementary definition.  No proposition is assumed. *)
  fun boolean_normalized_unification unify (lhs, rhs, var_set) =
    let
      fun try_unify action fallback input =
        with_expected_instantiation_fallback action
          (fn _ => raise ORDINARY_DEFINITION_UNIFICATION_DECLINE) input
        handle ORDINARY_DEFINITION_UNIFICATION_DECLINE => fallback input
      fun normalize tm =
        if boolSyntax.is_neg tm andalso
           boolSyntax.is_neg (boolSyntax.dest_neg tm) then let
          val body = boolSyntax.dest_neg (boolSyntax.dest_neg tm)
          val step = Thm.SYM (Thm.SPEC body NOT_NOT_INTRO)
        in
          Thm.TRANS step (normalize body)
        end else Thm.REFL tm
      val lhs_normalized = normalize lhs
      val rhs_normalized = normalize rhs
      val lhs' = boolSyntax.rhs (Thm.concl lhs_normalized)
      val rhs' = boolSyntax.rhs (Thm.concl rhs_normalized)
      datatype unification = Direct of Thm.thm
        | RightNegation of Term.term * Thm.thm
        | LeftNegation of Term.term * Thm.thm
      fun no_complementary_unification _ =
        raise ORDINARY_DEFINITION_UNIFICATION_DECLINE
      fun left_negation input =
        if boolSyntax.is_neg lhs' then
          let
            val lhs_body = boolSyntax.dest_neg lhs'
          in
            try_unify
              (fn input => LeftNegation
                (lhs_body, unify input))
              no_complementary_unification
              (lhs_body, boolSyntax.mk_neg rhs', var_set)
          end
        else no_complementary_unification input
      fun complementary input =
        if boolSyntax.is_neg rhs' then
          let
            val rhs_body = boolSyntax.dest_neg rhs'
          in
            try_unify
              (fn input => RightNegation
                (rhs_body, unify input))
              left_negation
              (rhs_body, boolSyntax.mk_neg lhs', var_set)
          end
        else left_negation input
      val plan = try_unify
        (Direct o unify) complementary
        (lhs', rhs', var_set)
      val p = Term.mk_var ("p", Type.bool)
      val q = Term.mk_var ("q", Type.bool)
      val unified =
        case plan of
          Direct theorem => theorem
        | RightNegation (rhs_body, premise) =>
            Thm.MP (Thm.INST [p |-> rhs_body, q |-> lhs'] NOT_REVERSE)
              premise
        | LeftNegation (lhs_body, premise) =>
            Thm.SYM
              (Thm.MP (Thm.INST [p |-> lhs_body, q |-> rhs'] NOT_REVERSE)
                premise)
    in
      Thm.TRANS lhs_normalized
        (Thm.TRANS unified (Thm.SYM rhs_normalized))
    end

  fun has_arithmetic_operator target =
    SmtResource.contains (fn tm =>
      Term.is_const tm andalso
      let val {Thy, ...} = Term.dest_thy_const tm in
        Thy = "integer" orelse Thy = "real" orelse Thy = "intreal"
      end) target

  fun linear_arithmetic_rewrite_prove target =
    let
      fun arithmetic_variable variable =
        SmtReplayCanon.is_arith_type (Term.type_of variable)
      val _ = HOLset.foldl (fn (variable, accepted) =>
        accepted andalso arithmetic_variable variable) true
        (replay_free_variables target) orelse
        raise ERR "linear_arithmetic_rewrite_prove"
          "rewrite has a non-arithmetic variable"
      val _ = has_arithmetic_operator target orelse
        raise ERR "linear_arithmetic_rewrite_prove"
          "rewrite has no integer or real operator"
      val _ = not (SmtResource.contains boolSyntax.is_cond target) orelse
        raise ERR "linear_arithmetic_rewrite_prove"
          "conditional rewrite is outside polynomial normal form"
    in
      SmtReplayCanon.arith_poly_norm_prove
        SmtArithProve.prove_with_cases target
    end

  fun unsupported_rewrite version attempts target =
    ERR "z3_rewrite"
      (unsupported_rewrite_diagnostic ^
       ": proof rule=rewrite; z3-version=" ^ version ^
       "; attempted fragment classes=[" ^
       String.concatWith ", " attempts ^
       "]; parsed HOL conclusion=" ^ Library.term_to_string target)

  (* Orient checked definitions away from their proof-local Z3 names.
     Library.checked_definition_rewrite_conv proves the equality to the
     normalized target. The caller saves this conversion to transport
     theorems from normalized replay and deferred orientation. *)
  fun checked_definition_normalization var_set definitions target =
    let
      fun oriented definition =
        let
          val theorem = Thm.ASSUME definition
          val (left, right) = boolSyntax.dest_eq definition
        in
          if Term.is_var left andalso HOLset.member (var_set, left) then
            SOME theorem
          else if Term.is_var right andalso HOLset.member (var_set, right) then
            SOME (Thm.SYM theorem)
          else
            NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      val definition_rewrites = List.mapPartial oriented definitions
      val _ = not (List.null definition_rewrites) orelse
        raise ERR "definition_normalization_prove"
          "no checked proof-local equality definition"
      val normalization =
        Library.checked_definition_rewrite_conv definition_rewrites target
      val normalized = boolSyntax.rhs (Thm.concl normalization)
      val _ = not (Term.aconv target normalized) orelse
        raise ERR "definition_normalization_prove"
          "checked definitions do not occur in target"
    in
      (normalization, normalized)
    end
    handle Conv.UNCHANGED =>
      raise ERR "definition_normalization_prove"
        "checked definitions do not occur in target"

  fun reflexive_definition_residue target =
    let val (left, right) = boolSyntax.dest_eq target in
      if Term.aconv left right then Thm.ALPHA left right
      else raise ERR "definition_normalization_prove"
        "normalized equality is not reflexive"
    end

  fun orient_definition_residue attempt =
    case Susp.force attempt of
      SOME theorem => theorem
    | NONE => raise ERR "definition_normalization_prove"
        "the oriented equality is not reflexive"

  (* Prove one arithmetic proposition before specializing it to the other
     side of the equivalence. The polarity estimate chooses a proof attempt;
     only the arithmetic theorem and its kernel instance establish equality. *)
  fun arithmetic_instance_equivalence target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val _ = Term.type_of left = Type.bool orelse
        raise ERR "arithmetic_instance_equivalence" "not a Boolean equality"
      val _ = not (SmtPointerTable.shared_enough 8 SmtResource.term_children
        {hint = SmtReplayImport.pointer_code 4, same = Portable.pointer_eq}
        [left, right]) orelse
        raise ERR "arithmetic_instance_equivalence" "shared arithmetic terms"
      val (general, instantiation, reversed) =
        (left, Term.match_term left right, false)
        handle Feedback.HOL_ERR _ => (right, Term.match_term right left, true)
      val truth_value =
        if SmtArithProve.ordered_counterexample general then
          Drule.EQF_INTRO (SmtArithProve.prove (boolSyntax.mk_neg general))
        else Drule.EQT_INTRO (SmtArithProve.prove general)
      val _ = List.null (Thm.hyp truth_value) orelse
        raise ERR "arithmetic_instance_equivalence"
          "arithmetic used hypotheses"
      val instance = Drule.INST_TY_TERM instantiation truth_value
      val equality = Thm.TRANS truth_value (Thm.SYM instance)
    in
      SmtSkeletonProve.exact_conclusion target
        (if reversed then Thm.SYM equality else equality)
    end

  fun definition_normalization_prove_with remember var_set definitions target =
    let
      val (normalization, normalized) =
        checked_definition_normalization var_set definitions target
      val orientation = Susp.delay (fn () =>
        let
          val theorem = SmtReplayCanon.z3_rewrite_canon_conv normalized
          val reflexive = reflexive_definition_residue
            (boolSyntax.rhs (Thm.concl theorem))
        in SOME (Thm.EQ_MP (Thm.SYM theorem) reflexive) end
        handle Feedback.HOL_ERR _ => NONE
             | Conv.UNCHANGED => NONE)
      val () = remember (normalization, normalized, orientation)
      fun transport theorem = Thm.EQ_MP (Thm.SYM normalization) theorem
      val decision = reflexive_definition_residue normalized
        handle Feedback.HOL_ERR _ =>
          let
            val variables = HOLset.listItems
              (replay_free_variables normalized)
            fun arithmetic () =
              profile "definition-normalization(owner:arithmetic)"
                SmtArithProve.prove normalized
            fun quantifier tm =
              boolSyntax.is_forall tm orelse boolSyntax.is_exists tm
          in
            if List.null variables orelse
               not (List.all (SmtReplayCanon.is_arith_type o Term.type_of)
                      variables) then
              raise ERR "definition_normalization_prove"
                "normalized target has no selected arithmetic owner"
            else if (SmtResource.exists_dag quantifier normalized
                     handle Feedback.HOL_ERR _ => false) then
              (* A quantified arithmetic guard may need only orientation;
                 the unquantified arithmetic owner still handles residue. *)
              orient_definition_residue orientation
                handle Feedback.HOL_ERR _ => arithmetic ()
            else (arithmetic_instance_equivalence normalized
                  handle Feedback.HOL_ERR _ => arithmetic ())
          end
    in
      transport decision
    end

  (* Z3's macro finder, which its auto-configuration turns on for quantified
     problems mixing Int and Real, expands an asserted definition
     !x1 ... xn. f x1 ... xn = t inside a bare rewrite step, without citing
     the assertion.  A macro rule is such an assertion, or a conjunct of one,
     whose arguments are its distinct bound variables, whose t is free only
     in them, and whose head f is a symbol the translation leaves
     uninterpreted and does not occur in t; datatype constructors are native
     solver symbols, not macros.  Rules are grouped by head and applied one
     head at a time, callers before the macros their bodies use, so one pass
     expands nested macros; macros on a cycle of uses are left out, so rules
     cannot loop, and the rest are kept.  Each comes from ASSUME of its
     assertion, so only assertions whose rules fire become hypotheses. *)
  fun asserted_macro_theorems assertions =
    let
      fun macro_parts assertion =
        if not (boolSyntax.is_forall assertion) then NONE else let
          val (vars, body) = boolSyntax.strip_forall assertion
          val (lhs, rhs) = boolSyntax.dest_eq body
          val (head, args) = boolSyntax.strip_comb lhs
          fun is_head tm =
            Term.aconv tm head orelse
            (Term.is_const tm andalso Term.is_const head andalso
             Term.same_const tm head)
          val eligible =
            List.length args = List.length vars andalso
            List.all (fn arg => Lib.op_mem Term.aconv arg vars) args andalso
            List.length (Lib.op_mk_set Term.aconv args) =
              List.length args andalso
            List.all (fn v => Lib.op_mem Term.aconv v args)
              (Term.free_vars rhs) andalso
            not (Lib.op_mem Term.aconv head vars) andalso
            not (Lib.can (HolKernel.find_term is_head) rhs) andalso
            SmtLib.outbound_collection_symbol head andalso
            not (TypeBase.is_constructor head) andalso
            not (Option.isSome (SmtLib.builtin_encoding lhs))
        in
          if eligible then SOME (head, rhs) else NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      fun group (th, state as (heads, groups, next)) =
        case macro_parts (Thm.concl th) of
          NONE => state
        | SOME (head, rhs) =>
            case Redblackmap.peek (heads, head) of
              SOME (_, rules) => (rules := (th, rhs) :: !rules; state)
            | NONE =>
                let val rules = ref [(th, rhs)] in
                  (Redblackmap.insert (heads, head, (next, rules)),
                   (head, rules) :: groups, next + 1)
                end
      val (heads, groups, _) = List.foldl group
        (Redblackmap.mkDict Term.compare, [], 0)
        (List.concat (List.map (Drule.CONJUNCTS o Thm.ASSUME) assertions))
      val groups = Vector.fromList (List.rev groups)
      val graph = Vector.foldli (fn (i, _, graph) =>
        Int_Graph.new_node (i, ()) graph) Int_Graph.empty groups

      (* Calls to one constant can connect multiple type instances. Use
         the kernel constant identity, as in same_const. *)
      fun constant_id tm = #Name (Term.dest_thy_constid tm)
      val constant_heads = Vector.foldli (fn (i, (head, _), index) =>
        if Term.is_const head then
          Redblackmap.update (index, constant_id head,
            fn NONE => [i] | SOME ids => i :: ids)
        else index) (Redblackmap.mkDict KernelSig.id_compare) groups
      fun add_calls i rhs graph =
        let
          fun edge (j, graph) =
            if i = j then graph else Int_Graph.add_edge (i, j) graph
          fun walk [] graph = graph
            | walk (tm :: rest) graph =
                if Term.is_comb tm then
                  let val (rator, rand) = Term.dest_comb tm in
                    walk (rator :: rand :: rest) graph
                  end
                else if Term.is_abs tm then
                  (* Like find_term, open the body without visiting the
                     binder declaration. *)
                  walk (Term.body tm :: rest) graph
                else if Term.is_const tm then
                  let val called = Redblackmap.peek
                    (constant_heads, constant_id tm)
                  in
                    walk rest (case called of NONE => graph
                      | SOME ids => List.foldl edge graph ids)
                  end
                else
                  walk rest (case Redblackmap.peek (heads, tm) of
                    NONE => graph | SOME (j, _) => edge (j, graph))
        in walk [rhs] graph end
      val graph =
        if Vector.length groups <= 1 then graph
        else Vector.foldli (fn (i, (_, rules), graph) =>
          List.foldl (fn ((_, rhs), graph) => add_calls i rhs graph)
            graph (!rules)) graph groups
      fun theorems [i] =
            let val (_, rules) = Vector.sub (groups, i)
            in SOME (List.foldl (fn ((th, _), ths) => th :: ths) [] (!rules))
            end
        | theorems _ = NONE
    in
      (* components come callers first *)
      List.mapPartial theorems (Int_Graph.strong_conn graph)
    end

  datatype assertion_direction = Forward | Backward | Either

  (* Freeze a back edge at its source. Completed proofs may refer to this
     source and can be reused directly wherever the equation occurs. *)
  fun indexed_assertion_conv choose indices target =
    let
      datatype expansion = Active | Complete of Thm.thm
      datatype replacement = Frozen | Unmatched | Rewritten of Thm.thm
      val expanded = ref Termtab.empty
      val seen = SmtReplayCanon.new_pointer_table ()
      fun equations term =
        List.concat (List.map (fn index =>
          case Termtab.lookup index term of
            SOME (forward, backward) =>
              (case choose of
                 Forward => forward
               | Backward => backward
               | Either => forward @ backward)
          | NONE => []) indices)
      fun extend theorem next =
        case next (boolSyntax.rhs (Thm.concl theorem)) of
          SOME further => Thm.TRANS theorem further
        | NONE => theorem
      fun replace term =
        case Termtab.lookup (!expanded) term of
          SOME Active => Frozen
        | SOME (Complete theorem) =>
            Rewritten (SmtReplayTermBridge.exact_left term theorem)
        | NONE =>
            case equations term of
              [] => Unmatched
            | theorem :: _ =>
                let
                  val _ = expanded :=
                    Termtab.update (term, Active) (!expanded)
                  val result = Portable.finally
                    (fn () => expanded := Termtab.delete term (!expanded))
                    (fn () => extend theorem recur) ()
                  val _ = expanded :=
                    Termtab.update (term, Complete result) (!expanded)
                in Rewritten (SmtReplayTermBridge.exact_left term result) end
      and replace_rebuilt term =
        case replace term of Rewritten theorem => SOME theorem | _ => NONE
      and recur term =
        case SmtPointerTable.probe seen term of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let
              fun remember result =
                (SmtPointerTable.settle seen place term result; result)
            in
              case replace term of
                Frozen => NONE
              | Rewritten theorem => remember (SOME theorem)
              | Unmatched => remember (rebuild term)
            end
      and rebuild term =
        if Term.is_comb term then
          let
            val (operator, operand) = Term.dest_comb term
            val application =
              case (recur operator, recur operand) of
                (NONE, NONE) => NONE
              | (SOME a, NONE) => SOME (Thm.AP_THM a operand)
              | (NONE, SOME b) => SOME (Thm.AP_TERM operator b)
              | (SOME a, SOME b) => SOME (Thm.MK_COMB (a, b))
          in Option.map (fn theorem => extend theorem replace_rebuilt)
               application end
        else if Term.is_abs term then
          (let
             val _ = SmtResource.term_children term
             fun body tm = case recur tm of SOME theorem => theorem
               | NONE => raise Conv.UNCHANGED
           in SOME (extend (Conv.ABS_CONV body term) replace_rebuilt) end
           handle Conv.UNCHANGED => NONE)
        else NONE
    in
      case recur target of
        SOME theorem => theorem | NONE => Thm.REFL target
    end

  (* Substitution retains the hypotheses used by the conversion. The
     residual equality is decided by its owning theory. *)
  fun asserted_equality_substitution_prove admit indices assertions
      target =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun same a b = order (a, b) = EQUAL
      val macros = Susp.delay (fn () => asserted_macro_theorems assertions)
      fun macro_conv tm =
        let
          fun rewrite group =
            let
              fun node term =
                SOME (Conv.FIRST_CONV (List.map Conv.REWR_CONV group) term)
                handle Feedback.HOL_ERR _ => NONE
              val convert = SmtReplayCanon.new_shared_rewriter
                SmtReplayTermBridge.exact_left
                {whole = fn _ => NONE, node = node}
            in
              fn term => case convert term of
                SOME theorem => theorem | NONE => Thm.REFL term
            end
        in
          Conv.EVERY_CONV (List.map rewrite (Susp.force macros)) tm
        end
      fun prove_with expand equality_step =
        let
          val equality_result = boolSyntax.rhs (Thm.concl equality_step)
          val macro_step =
            if expand then macro_conv equality_result
            else Thm.REFL equality_result
          val macro_fired =
            not (same (boolSyntax.lhs (Thm.concl macro_step))
              (boolSyntax.rhs (Thm.concl macro_step)))
          val substitution = Thm.TRANS equality_step macro_step
          val substituted = boolSyntax.rhs (Thm.concl substitution)
          val _ = not (same target substituted) orelse
            raise ERR "asserted_equality_substitution_prove"
              "explicit equalities do not occur in target"
          fun reflexive residue =
            let val (left, right) = boolSyntax.dest_eq residue
            in
              SmtReplayTermBridge.nodewise_equality left right
            end
          fun integer_conditional residue =
            SmtArithProve.conditional_prove residue
          (* An expanded real macro can leave pointwise arithmetic
             equalities under corresponding binders. *)
          fun real_macro residue =
            let
              val _ = macro_fired orelse
                raise ERR "asserted_equality_substitution_prove"
                  "no asserted macro expansion"
              fun arithmetic tm =
                let val (left, right) = boolSyntax.dest_eq tm in
                  if (boolSyntax.is_forall left andalso
                      boolSyntax.is_forall right) orelse
                     (boolSyntax.is_exists left andalso
                      boolSyntax.is_exists right)
                  then
                    Thm.AP_TERM (Term.rator left)
                      (abs_congruence (arithmetic o boolSyntax.mk_eq)
                        (Term.rand left, Term.rand right))
                  else if Library.term_contains_real_ty tm then
                    RealField.REAL_ARITH tm
                  else SmtArithProve.prove tm
                end
            in arithmetic residue end
          fun decide residue = reflexive residue
            handle Feedback.HOL_ERR _ => integer_conditional residue
            handle Feedback.HOL_ERR _ => real_macro residue
            handle Feedback.HOL_ERR _ =>
              SmtDatatypeProve.datatype_prove_without_metis_with_admission
                admit residue
          fun boolean_equality tm =
            let val (left, _) = boolSyntax.dest_eq tm
            in Term.type_of left = Type.bool end
            handle Feedback.HOL_ERR _ => false
          fun connective tm =
            boolSyntax.is_neg tm orelse boolSyntax.is_conj tm orelse
            boolSyntax.is_disj tm orelse boolSyntax.is_imp_only tm orelse
            boolean_equality tm
          fun connectives residue =
            let val (l, r) = boolSyntax.dest_eq residue
            in connective l andalso connective r end
          (* An expanded macro body differs from Z3's normal form atom by
             atom under the same Boolean connectives; deciding each atom
             alone keeps the arithmetic small. *)
          fun split residue =
            let
              val (l, r) = boolSyntax.dest_eq residue
              fun congruence () =
                let
                  val (left_head, left_args) = boolSyntax.strip_comb l
                  val (right_head, right_args) = boolSyntax.strip_comb r
                  val _ = Term.aconv left_head right_head andalso
                    List.length left_args = List.length right_args orelse
                    raise ERR "asserted_equality_substitution_prove"
                      "connectives differ"
                in
                  List.foldl (fn ((left, right), theorem) =>
                      Thm.MK_COMB (theorem,
                        split (boolSyntax.mk_eq (left, right))))
                    (Thm.REFL left_head) (ListPair.zip (left_args, right_args))
                end
              fun bridged side =
                Conv.REWR_CONV boolTheory.IMP_DISJ_THM side
            in
              if same l r then SmtReplayTermBridge.nodewise_equality l r
              else if not (connectives residue) then decide residue
              else if boolSyntax.is_imp_only l andalso
                      boolSyntax.is_disj r then
                let val bridge = bridged l
                in Thm.TRANS bridge (split (boolSyntax.mk_eq
                     (boolSyntax.rhs (Thm.concl bridge), r))) end
              else if boolSyntax.is_disj l andalso
                      boolSyntax.is_imp_only r then
                let val bridge = bridged r
                in Thm.TRANS (split (boolSyntax.mk_eq
                     (l, boolSyntax.rhs (Thm.concl bridge)))) (Thm.SYM bridge)
                end
              else congruence ()
            end
          val decision =
            if connectives substituted then
              split substituted
              handle Feedback.HOL_ERR _ => decide substituted
            else decide substituted
        in
          Thm.EQ_MP (Thm.SYM substitution) decision
        end
      fun conversion direction = Susp.delay (fn () =>
        indexed_assertion_conv direction indices target)
      val forward = conversion Forward
      val backward = conversion Backward
      val either = conversion Either
      fun attempt expand = map (fn plan => fn () =>
        prove_with expand (Susp.force plan)) [forward, backward, either]
      fun first [] =
            raise ERR "asserted_equality_substitution_prove" "no substitution"
        | first [last] = last ()
        | first (next :: rest) =
            SmtResource.or_else next (fn () => first rest)
    in
      SmtResource.or_else (fn () => first (attempt false))
        (fn () =>
          if List.null (Susp.force macros) then
            raise ERR "asserted_equality_substitution_prove"
              "no asserted macro expansion"
          else first (attempt true @
            [fn () => prove_with true (Thm.REFL target)]))
    end

    (* Boolean conditionals with a constant branch, implications and negated
       connectives, as the disjunction or conjunction Z3 writes for them. *)
    val (if_t_or, if_t_imp, if_f_and, if_and_f) =
      case List.map Drule.SPEC_ALL
          (Drule.CONJUNCTS boolTheory.COND_BOOL_CLAUSES) of
        [a, b, c, d] => (a, b, c, d)
      | _ => raise ERR "z3_rewrite" "COND_BOOL_CLAUSES"
    val double_negation = Drule.SPEC_ALL (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES)
    val (not_and, not_or) =
      Drule.CONJ_PAIR (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)
    val spine_disj_bridges =
      [if_t_or, if_t_imp, Drule.SPEC_ALL boolTheory.IMP_DISJ_THM, not_and,
       double_negation]
    val spine_conj_bridges =
      [if_f_and, if_and_f, Drule.SPEC_ALL boolTheory.NOT_IMP, not_or,
       double_negation]

  (* A direct literal link wins over an assignment inferred by unifying
     a compound formula. Consult these links only when reaching that ladder
     with an eligible variable, after the stated word bits are registered. *)
  fun with_literal_aliases (state : state) variables =
    let
      fun add (name, definitions) =
        if Term.type_of name = Type.bool andalso
           HOLset.member (#flexible_vars state, name) then
          case Termtab.lookup (Susp.force (#boolean_aliases state)) name of
            SOME equation => equation :: definitions
          | NONE => definitions
        else definitions
    in
      case HOLset.foldl add [] (variables ()) of
        [] => state
      | equations => state_define state equations
    end

  fun prove_closed_step name target =
    profile name (SmtStepProve.prove []) target

  (* The caller shares this prover only within one replay of a rewrite.
     Contextual calls have their own premises and never enter this table. *)
  fun new_closed_step_prover () =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val attempts = ref (Redblackmap.mkDict (Lib.pair_compare
        (Lib.pair_compare (IntInf.compare, Int.compare), order)))
      fun budget () =
        case SmtResource.current_scope () of
          NONE => 0
        | SOME (SmtResource.Budgeted, _) => 1
        | SOME (SmtResource.Unbudgeted, _) => 2
      fun prove name target =
        let
          val key = ((SmtResource.step_factor (), budget ()), target)
          fun attempt target =
            Exn.Res (prove_closed_step name target)
            handle failure as Feedback.HOL_ERR _ => Exn.Exn failure
          fun run () =
            let
              val ((outcome, step_limit), local_limit) =
                SmtResource.track_local_limits
                  (SmtResource.track_step_breach attempt) target
              val ordinary =
                case outcome of
                  Exn.Res theorem => null (Thm.hyp theorem)
                | Exn.Exn (Feedback.HOL_ERR error) =>
                    not (SmtResource.is_limit error)
                | Exn.Exn _ => false
              val _ =
                if ordinary andalso not (step_limit orelse local_limit) then
                  ignore (SmtResource.optional_step_metadata
                    (fn () => attempts :=
                      Redblackmap.insert (!attempts, key, outcome)) ())
                else ()
            in Exn.release outcome end
        in
          case SmtResource.optional_step_metadata
            (fn () => Redblackmap.peek (!attempts, key)) () of
            SOME (SOME (Exn.Res theorem)) =>
              (case SmtResource.optional_step_metadata
                  (SmtSkeletonProve.exact_conclusion target) theorem of
                 SOME checked => checked
               | NONE => prove_closed_step name target)
          | SOME (SOME (Exn.Exn error)) => raise error
          | SOME NONE => run ()
          | NONE => prove_closed_step name target
        end
    in prove end

    fun z3_rewrite_in_step prove_closed prefer_boolean defer_recovery
        under_binder
        source_match (refuted, remember_refutation) (state, t) =
  let
    val retry_required_rungs = not (isSome defer_recovery)
    val deferred_congruences = ref ([] : (unit -> state * thm) list)
    (* A recursive obligation has its own conclusion and cannot use
       the entry rewrite's concrete refutation. *)
    fun recorded_child prefer_boolean pending under_binder input =
      z3_rewrite_in_step prove_closed prefer_boolean
        (SOME (fn resume => pending := SOME resume)) under_binder NONE
        (Lib.K false, Lib.K ()) input
    fun required_child under_binder input =
      let val pending = ref NONE in
        recorded_child false pending under_binder input
        handle Feedback.HOL_ERR error =>
          (case !pending of
             NONE => raise Feedback.HOL_ERR error
           | SOME resume => resume ())
      end
    (* A failed child can have a checked recovery that is too expensive
       to run for each candidate pairing. Save it with the congruence that
       requested it. Retain the prefix of ordinary child results so resuming
       the congruence does not replay those obligations. *)
    fun with_ordered_children prefer_boolean prove =
      let
        val calls = ref []
        val can_resume = ref false
        fun first under_binder input =
          let
            val pending = ref NONE
            val result = Exn.Res
              (recorded_child prefer_boolean pending under_binder input)
              handle Feedback.HOL_ERR error =>
                Exn.Exn (Feedback.HOL_ERR error)
            val needed =
              case result of
                Exn.Res _ => NONE
              | Exn.Exn _ => !pending
            val () = can_resume := (!can_resume orelse isSome needed)
            val () = calls := (under_binder, input, result, needed) :: !calls
          in Exn.release result end
        fun resume () =
          let
            val prefix = ref (List.rev (!calls))
            fun next under_binder (input as (state, target)) =
              case !prefix of
                (bound, (previous, term), result, pending) :: rest =>
                  (* Rebuild under any state changed by a recovered child. *)
                  if bound = under_binder andalso
                     Portable.pointer_eq (previous, state) andalso
                     Term.aconv term target then
                    (prefix := rest;
                     case pending of
                       NONE => Exn.release result
                     | SOME finish => finish ())
                  else
                    (prefix := []; required_child under_binder input)
              | [] => required_child under_binder input
          in prove next end
      in
        prove first
        handle Feedback.HOL_ERR error =>
          (if !can_resume then
             deferred_congruences := resume :: !deferred_congruences
           else ();
           raise Feedback.HOL_ERR error)
      end
    val with_children = with_ordered_children false
    val free_vars = Susp.delay (fn () => replay_free_variables t)
    fun variables () = Susp.force free_vars
    val (l, r) = boolSyntax.dest_eq t
    fun paired is_op = is_op l andalso is_op r
    fun is_quantifier term =
      boolSyntax.is_forall term orelse boolSyntax.is_exists term
    fun paired_quantifier_operands dest =
      paired (fn term =>
        case Lib.total dest term of
          SOME (left, right) => is_quantifier left orelse is_quantifier right
        | NONE => false)
    fun quantified_context () =
      (under_binder andalso Term.type_of l = Type.bool) orelse
      paired boolSyntax.is_forall orelse paired boolSyntax.is_exists orelse
      paired_quantifier_operands boolSyntax.dest_conj orelse
      paired_quantifier_operands boolSyntax.dest_disj
    val attempts = ref ([] : string list)
    val first_failure = ref (NONE : exn option)
    fun remember_failure failure =
      if Option.isSome (!first_failure) then raise failure
      else (first_failure := SOME failure; raise failure)
    val deferred_unification = ref (NONE : (thm * term list) option)
    val checked_normalization =
      ref (NONE : (thm * term * thm option Susp.susp) option)
    val deferred_array = ref (NONE : (term -> thm) option)
    val pre_bblast_skeleton_attempted = ref false
    val earlier_refusals = ref (false,NONE : exn option)
    val pre_bblast_state = ref (NONE : state option)
    fun retry_slot () =
      if retry_required_rungs then SOME (ref (NONE : (unit -> thm) option))
      else NONE
    val word_arith_retry = retry_slot ()
    val divider_retry = ref (NONE : (unit -> thm) option)
    val proforma_retry = retry_slot ()
    val asserted_retry = retry_slot ()
    fun record_attempt fragment =
      if List.exists (Lib.equal fragment) (!attempts) then ()
      else attempts := !attempts @ [fragment]
    fun rewrite_profile fragment name prove input =
      (record_attempt fragment; profile name prove input)
    fun array_rewrite name prove =
      let
        val thm = rewrite_profile "arrays/set" name prove t
      in
        (state_cache_thm state thm, thm)
      end
    fun deferred_array_rewrite () =
      case !deferred_array of
        SOME prove => array_rewrite "rewrite(25b)(deferred-array-set)" prove
      | NONE => raise ERR "z3_rewrite" "Array replay was not deferred"
    fun skeleton_congruence rewrite_child =
      let
        fun same_head (left, right) =
          let
            val (left_head, _) = boolSyntax.strip_comb left
            val (right_head, _) = boolSyntax.strip_comb right
          in
            Term.aconv left_head right_head orelse
              raise ERR "skeleton_congruence" "skeleton heads differ"
          end
        fun prove_child rewrite (state, left_parent, right_parent)
            (left, right) =
          if Term.term_eq left right then
            (state, Thm.REFL left)
          else if Term.aconv left right then
            (state, Thm.ALPHA left right)
          else
            let
              (* Every caller peels a connective, application or binder.
                 The recursive obligations are its proper children; counting
                 their unfolded trees would destroy circuit sharing. *)
              val target = boolSyntax.mk_eq (left, right)
              val (state', theorem) = rewrite (state, target)
              (* Reject a circular use when this residue is itself one of the
                 original assertions.  Checked definition hypotheses stay. *)
              val _ = List.exists (fn hypothesis =>
                  Term.aconv hypothesis target) (Thm.hyp theorem) andalso
                raise ERR "skeleton_congruence"
                  "recursive residue was deferred as its own assumption"
              val exact = Thm.EQ_MP
                (Thm.ALPHA (Thm.concl theorem) target) theorem
            in
              (state', exact)
            end
        val child = prove_child (rewrite_child under_binder)
        fun unary dest (state, left, right) =
          let
            val _ = same_head (left, right)
            val (left_body, right_body) = (dest left, dest right)
            val (state', body_theorem) =
              child (state, left, right) (left_body, right_body)
          in
            (state', Thm.AP_TERM (Term.rator left) body_theorem)
          end
        fun binary dest (state, left, right) =
          let
            val _ = same_head (left, right)
            val (left_first, left_second) = dest left
            val (right_first, right_second) = dest right
            val (state', first_theorem) = child (state, left, right)
              (left_first, right_first)
            val (state'', second_theorem) = child (state', left, right)
              (left_second, right_second)
            val head = Term.rator (Term.rator left)
            val theorem = Thm.MK_COMB
              (Thm.MK_COMB (Thm.REFL head, first_theorem), second_theorem)
          in
            (state'', theorem)
          end
        fun quantified dest (state, left, right) =
          let
            val _ = same_head (left, right)
            val _ = dest left
            val _ = dest right
            val state_ref = ref state
            val abstraction_theorem = abs_congruence
              (fn (left_body, right_body) =>
                let
                  val (state', body_theorem) =
                    prove_child (rewrite_child true)
                      (!state_ref, left, right)
                      (left_body, right_body)
                in
                  state_ref := state'; body_theorem
                end)
              (Term.rand left, Term.rand right)
          in
            (!state_ref,
             Thm.AP_TERM (Term.rator left) abstraction_theorem)
          end
        fun conditional (state, left, right) =
          let
            val (left_guard, left_yes, left_no) = boolSyntax.dest_cond left
            val (right_guard, right_yes, right_no) = boolSyntax.dest_cond right
            fun propositional_guard guard =
              let
                val target = boolSyntax.mk_eq (left_guard, guard)
                val measure = admitted_def_axiom_measure
                  SmtSkeletonProve.term_measure target
              in
                case SmtSkeletonProve.attempt_with_owners
                    (def_axiom_skeleton_context state)
                    def_axiom_skeleton_owners measure target of
                  SmtSkeletonProve.Proved result => SOME (#theorem result)
                | SmtSkeletonProve.Declined => NONE
              end
            fun build state guard_theorem yes no flipped =
              let
                val (state', yes_theorem) = child (state, left, right)
                  (left_yes, yes)
                val (state'', no_theorem) = child (state', left, right)
                  (left_no, no)
                val head = Term.rator (Term.rator (Term.rator left))
                val congruence = Thm.MK_COMB
                  (Thm.MK_COMB
                    (Thm.MK_COMB (Thm.REFL head, guard_theorem),
                     yes_theorem), no_theorem)
                val result = if flipped then Thm.TRANS congruence
                    (Conv.REWR_CONV HolSmtTheory.COND_NEG
                      (boolSyntax.rhs (Thm.concl congruence)))
                  else congruence
              in (state'', result) end
          in
            case propositional_guard right_guard of
              SOME theorem =>
                build state theorem right_yes right_no false
            | NONE =>
                case propositional_guard (boolSyntax.mk_neg right_guard) of
                  SOME theorem =>
                    build state theorem right_no right_yes true
                | NONE =>
                    let
                      fun direct () =
                        let val (state', theorem) = child (state, left, right)
                            (left_guard, right_guard)
                        in build state' theorem right_yes right_no false end
                      fun flipped () =
                        let val (state', theorem) = child (state, left, right)
                            (left_guard, boolSyntax.mk_neg right_guard)
                        in build state' theorem right_no right_yes true end
                    in
                      if left_yes ~~ right_no orelse left_no ~~ right_yes then
                        flipped () handle Feedback.HOL_ERR _ => direct ()
                      else
                        direct () handle Feedback.HOL_ERR _ => flipped ()
                    end
          end
        (* Z3 writes a Boolean conditional with a constant branch, or an
           implication, as a disjunction or conjunction.  Along a spine of
           one connective, unfold those forms, then pair the flattened
           children; the reassociation and any permutation of the children
           is proved on fresh Boolean variables, never on the children. *)
        fun spine_conv bridges is_op tm =
          let
            val step = Conv.FIRST_CONV (List.map Conv.REWR_CONV bridges)
            fun go tm =
              (Conv.THENC (step, go) tm)
              handle Feedback.HOL_ERR _ =>
                if is_op tm then Conv.BINOP_CONV go tm
                else raise Conv.UNCHANGED
          in
            Conv.QCONV go tm
          end
        fun shape term =
          if boolSyntax.is_neg term then "~"
          else if boolSyntax.is_conj term then "/\\"
          else if boolSyntax.is_disj term then "\\/"
          else if boolSyntax.is_imp term then "==>"
          else if boolSyntax.is_cond term then "COND"
          else if boolSyntax.is_eq term then "="
          else
            let val (head, _) = boolSyntax.strip_comb term in
              if Term.is_const head then #Name (Term.dest_thy_const head)
              else "?"
            end
        fun permutation lefts rights =
          let
            val count = Vector.length rights
            val used = Array.array (count, false)
            (* Size steers larger permutations to queues for faster lookup. *)
            val scan_threshold = 16
            val short = count <= scan_threshold
            val indices = Susp.delay (fn () => List.tabulate (count, Lib.I))
            fun free j = not (Array.sub (used, j))
            fun select result =
              (Option.app (fn j => Array.update (used, j, true)) result;
               result)
            fun scan agrees = List.find (fn j => free j andalso
              agrees (Vector.sub (rights, j))) (Susp.force indices)
            (* Build queues in occurrence order. Same-position matches can
               consume an index away from the front of a shape queue. *)
            fun indexed compare key_of =
              let
                fun add (j, term, map) =
                  if not (free j) then map else
                    let val key = key_of term in
                      case Redblackmap.peek (map, key) of
                        SOME queue => (queue := j :: !queue; map)
                      | NONE => Redblackmap.insert (map, key, ref [j])
                    end
                val map = Vector.foldri add (Redblackmap.mkDict compare) rights
                fun take queue =
                  case !queue of
                    [] => NONE
                  | j :: rest =>
                      (queue := rest; if free j then SOME j else take queue)
              in
                fn key => Option.mapPartial take (Redblackmap.peek (map, key))
              end
            (* Identical children pair first, so that siblings of one shape
               are not paired across a reordering. *)
            fun exact_scan () = List.map (select o scan o Term.aconv) lefts
            fun exact_index compare key_of =
              let val take = indexed compare key_of in
                List.map (select o take o key_of) lefts
              end
            fun exact_compounds () =
              let
                exception IndexUnavailable
                val limit = SmtResource.max_skeleton_replay_dag_nodes
                (* Compare shared applications by their canonical child IDs. *)
                val intern = SmtResource.new_bounded_term_index_with_types
                  {admit_binder = fn tm => Option.isSome
                     (SmtReplayImport.bounded_raw_size limit tm),
                   intern_type = NONE} limit
                fun key_of term = case intern term of
                    SOME key => key
                  | NONE => raise IndexUnavailable
              in
                exact_index Int.compare key_of
                handle IndexUnavailable =>
                  (Array.modify (Lib.K false) used; exact_scan ())
              end
            val identical = if short then exact_scan ()
              else if List.exists Term.is_comb lefts orelse
                      Vector.exists Term.is_comb rights then exact_compounds ()
              else exact_index Term.compare Lib.I
            (* Then children of one shape, the same position first. *)
            val shape_index =
              Susp.delay (fn () => indexed String.compare shape)
            fun same_shape key term = shape term = key
            fun similar ((i, left), SOME j) = SOME j
              | similar ((i, left), NONE) =
                  let val key = shape left in
                    select (if free i andalso
                        same_shape key (Vector.sub (rights, i)) then SOME i
                      else if short then scan (same_shape key)
                      else Susp.force shape_index key)
                  end
            val shaped = ListPair.mapEq similar
              (Portable.enumerate 0 lefts, identical)
            (* The rest in order: a rewritten atom can change its head. *)
            val next = ref 0
            fun next_free j =
              if j = count then raise ERR "skeleton_congruence"
                  "spine children do not pair"
              else if free j then (next := j + 1; j)
              else next_free (j + 1)
            fun rest (SOME j) = j
              | rest NONE = next_free (!next)
          in
            List.map rest shaped
          end
        fun nary strip mk_op is_op dest (state, left, right) =
          let
            val lefts = strip left
            val rights = Vector.fromList (strip right)
            val n = List.length lefts
            val _ = n >= 2 andalso n = Vector.length rights orelse
              raise ERR "skeleton_congruence" "spine lengths differ"
            val pairs = permutation lefts rights
            val vars = List.map (fn _ => Term.genvar Type.bool) lefts
            val right_vars = Array.array (n, Term.genvar Type.bool)
            val _ = ListPair.appEq
              (fn (v, j) => Array.update (right_vars, j, v)) (vars, pairs)
            fun pattern leaves tm =
              if is_op tm then
                let val (a, b) = dest tm in mk_op (pattern leaves a,
                  pattern leaves b) end
              else
                (case !leaves of
                   v :: rest => (leaves := rest; v)
                 | [] => raise ERR "skeleton_congruence" "spine pattern")
            val left_pattern = pattern (ref vars) left
            val right_pattern =
              pattern (ref (Array.foldr op:: [] right_vars)) right
            val shape_theorem =
              if boolSyntax.is_conj left then
                Drule.CONJUNCTS_AC (left_pattern, right_pattern)
              else Drule.DISJUNCTS_AC (left_pattern, right_pattern)
            val left_theorem = Thm.INST
              (ListPair.map (fn (v, l) => {redex = v, residue = l})
                 (vars, lefts)) shape_theorem
            val (state', child_theorems) = ListPair.foldlEq
              (fn (left_child, j, (state, theorems)) =>
                let val (state', theorem) = child (state, left, right)
                      (left_child, Vector.sub (rights, j))
                in (state', theorem :: theorems) end)
              (state, []) (lefts, pairs)
            val substitution = ListPair.map
              (fn (v, theorem) => {redex = v, residue = theorem})
              (vars, List.rev child_theorems)
            val right_theorem = Drule.SUBST_CONV substitution right_pattern
              (boolSyntax.rhs (Thm.concl left_theorem))
          in
            (state', Thm.TRANS left_theorem right_theorem)
          end
        fun spine (state, left, right) =
          let
            val disjunctive =
              boolSyntax.is_disj left orelse boolSyntax.is_disj right
            val (bridges, is_op, strip, mk_op, dest) =
              if disjunctive then
                (spine_disj_bridges, boolSyntax.is_disj,
                 boolSyntax.strip_disj, boolSyntax.mk_disj,
                 boolSyntax.dest_disj)
              else
                (spine_conj_bridges, boolSyntax.is_conj,
                 boolSyntax.strip_conj, boolSyntax.mk_conj,
                 boolSyntax.dest_conj)
            val left_bridge = spine_conv bridges is_op left
            val right_bridge = spine_conv bridges is_op right
            val (left', right') = (boolSyntax.rhs (Thm.concl left_bridge),
              boolSyntax.rhs (Thm.concl right_bridge))
            val _ = is_op left' andalso is_op right' orelse
              raise ERR "skeleton_congruence" "no shared spine"
            val (state', aligned) =
              nary strip mk_op is_op dest (state, left', right')
              handle Feedback.HOL_ERR _ => binary dest (state, left', right')
          in
            (state', Thm.TRANS left_bridge
               (Thm.TRANS aligned (Thm.SYM right_bridge)))
          end
        fun spine_head term =
          boolSyntax.is_conj term orelse boolSyntax.is_disj term
        fun spine_operand term =
          spine_head term orelse boolSyntax.is_imp term orelse
          (boolSyntax.is_cond term andalso
           Term.type_of term = Type.bool) orelse
          (boolSyntax.is_neg term andalso
           spine_operand (boolSyntax.dest_neg term))
        fun boolean_equality term =
          let val (left, right) = boolSyntax.dest_eq term in
            Term.type_of left = Type.bool andalso
            Term.type_of right = Type.bool
          end
          handle Feedback.HOL_ERR _ => false
        fun nth_boundary_application (left as (left_head, _), right) =
          let
            val reversed = Term.same_const left_head boolSyntax.conditional
            val (nth, cond) = if reversed then (right, left) else (left, right)
          in
            case (nth, cond) of
              ((nth_head, seq :: index :: xs), (cond_head, p :: a :: b :: ys)) =>
                let
                  val _ = Term.same_const nth_head (Term.prim_mk_const
                      {Thy = "HolSmt", Name = "smt_seq_nth"}) andalso
                    Term.same_const cond_head boolSyntax.conditional andalso
                    not (null xs) andalso length xs = length ys orelse
                    raise ERR "skeleton_congruence" "skeleton heads differ"
                  val (state', prefix) = child (state, l, r)
                    (Term.list_mk_comb (nth_head, [seq, index]),
                     boolSyntax.mk_cond (p, a, b))
                  fun apply (x, y, (state, th)) =
                    let
                      val (state', argument) = child (state, l, r) (x, y)
                    in (state', Thm.MK_COMB (th, argument)) end
                in
                  if reversed then
                    ListPair.foldlEq apply (state', Thm.SYM prefix) (ys, xs)
                  else ListPair.foldlEq apply (state', prefix) (xs, ys)
                end
            | _ => raise ERR "skeleton_congruence" "skeleton heads differ"
          end
        val result =
          if boolSyntax.is_neg l andalso boolSyntax.is_neg r then
            unary boolSyntax.dest_neg (state, l, r)
          else if (spine_head l andalso spine_operand r) orelse
                  (spine_operand l andalso spine_head r) then
            spine (state, l, r)
          else if boolSyntax.is_imp l andalso boolSyntax.is_imp r then
            binary boolSyntax.dest_imp (state, l, r)
          else if boolean_equality l andalso boolean_equality r then
            binary boolSyntax.dest_eq (state, l, r)
          else if boolSyntax.is_cond l andalso boolSyntax.is_cond r then
            conditional (state, l, r)
          else if boolSyntax.is_forall l andalso boolSyntax.is_forall r then
            quantified boolSyntax.dest_forall (state, l, r)
          else if boolSyntax.is_exists l andalso boolSyntax.is_exists r then
            quantified boolSyntax.dest_exists (state, l, r)
          else if Term.is_comb l andalso Term.is_comb r then
            let
              val left as (left_head, _) = boolSyntax.strip_comb l
              val right as (right_head, _) = boolSyntax.strip_comb r
            in
              if Term.aconv left_head right_head then
                let
                  val (left_operator, left_operand) = Term.dest_comb l
                  val (right_operator, right_operand) = Term.dest_comb r
                  val (state', operator_theorem) = child (state, l, r)
                    (left_operator, right_operator)
                  val (state'', operand_theorem) = child (state', l, r)
                    (left_operand, right_operand)
                in
                  (state'', Thm.MK_COMB (operator_theorem, operand_theorem))
                end
              else nth_boundary_application (left, right)
            end
          else
            raise ERR "skeleton_congruence"
              "rewrite does not have a shared supported skeleton head"
        val (state', theorem) = result
        val exact = Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) t) theorem
      in
        (state_cache_thm state' exact, exact)
      end
    fun prove_skeleton () = with_children skeleton_congruence
    fun pre_bblast_skeleton _ =
      let
        (* The state update is transactional: recursive definitions and
           theorem-cache entries become visible only after the complete
           congruence proof succeeds.  A decline leaves BBLAST with the
           original state. *)
        val _ = not (#1 (!earlier_refusals)) orelse
          raise ERR "z3_rewrite" "skeleton congruence already declined"
        val _ = pre_bblast_skeleton_attempted := true
        val (state', theorem) =
          rewrite_profile "boolean/binder-skeleton"
            "rewrite(25a)(skeleton-congruence)" prove_skeleton ()
        val _ = pre_bblast_state := SOME state'
      in
        theorem
      end
    (* For wide Boolean equalities, first try the whole proposition with
       a short wall deadline. If necessary, try checked congruence on its
       corresponding operands before traversing the whole theory ladder. *)
    local
      fun eligible () =
        let val maximum = SmtResource.max_skeleton_replay_dag_nodes in
          case (SmtSkeletonProve.skeleton_view l,
                SmtSkeletonProve.skeleton_view r) of
            (SOME (head,[_,_]),SOME (other,[_,_])) =>
              Term.same_const head boolSyntax.equality andalso
              Term.same_const head other andalso
              SmtResource.dag_nodes_up_to maximum t > maximum
          | _ => false
        end
      val decide = SmtSkeletonProve.propositional_prove_in
        (#frontier_context state)
      fun propositional label prove () =
        (state,rewrite_profile "propositional" label prove t)
      fun checked_trial work () =
        let
          fun run () = Exn.Res (work ())
            handle error as Feedback.HOL_ERR _ => Exn.Exn error
          val ((result,breached),limited) = SmtResource.track_local_limits
            (SmtResource.track_step_breach run) ()
          val refusal = case result of
              Exn.Exn (Feedback.HOL_ERR error) =>
                SmtResource.is_limit error
            | _ => false
        in (result,not (breached orelse limited orelse refusal)) end
      fun trial slice time work = slice time (checked_trial work) ()
      fun skeleton () =
        let
          fun prove () = rewrite_profile "boolean/binder-skeleton"
            "rewrite(25a)(skeleton-trial)"
            (fn () => with_ordered_children true skeleton_congruence) ()
        in
          case trial SmtResource.try_cpu_slice
              SmtResource.max_skeleton_replay_step_time prove of
            SOME (Exn.Res answer,_) => answer
          | SOME (Exn.Exn error,ordinary) =>
              (if ordinary then
                 (pre_bblast_skeleton_attempted := true;
                  earlier_refusals := (true,#2 (!earlier_refusals)))
               else ();
               raise error)
          | NONE => raise ERR "z3_rewrite" "unfinished skeleton trial"
        end
    in
      fun earlier_boolean () =
        if eligible () then
          let val quick = propositional "rewrite(21-)(propositional-trial)"
            decide in
            case trial SmtResource.try_wall_slice
                SmtResource.max_split_query_time quick of
              SOME (Exn.Res answer,_) => answer
            | SOME (Exn.Exn error,true) =>
                (earlier_refusals := (#1 (!earlier_refusals),SOME error);
                 skeleton ())
            | _ => skeleton ()
          end
        else raise ERR "z3_rewrite" "no compatible large Boolean heads"
      fun ordinary_propositional () =
        case #2 (!earlier_refusals) of
          SOME error => raise error
        | NONE => propositional "rewrite(21-)(propositional)"
            (SmtResource.with_resource_step_time
              "Skeleton" "z3-rewrite-propositional" decide) ()
      (* Wide skeleton congruence already selects its checked recursive
         obligations. For a pure Boolean child, try its usual propositional
         owner before traversing the family-specific theory methods. *)
      fun earlier_pure_child () =
        if not (isSome (#2 (!earlier_refusals))) andalso
           is_propositional_circuit t then
          (case checked_trial
            (profile "rewrite(21-)(pure-child)" ordinary_propositional) () of
             (Exn.Res answer,_) => answer
           | (Exn.Exn error,ordinary) =>
               (if ordinary then
                  earlier_refusals := (#1 (!earlier_refusals),SOME error)
                else ();
                raise error))
        else raise ERR "z3_rewrite" "no pure Boolean child of wide skeleton"
    end
  in
    (* E1(a): kernel reflexivity decides the reflexive-equality fragment. *)
    (if l ~~ r then
      (state, Thm.REFL l)
    else
      case Lib.total rewrite_boolean_constant_schema t of
        SOME theorem => (state, theorem)
      | NONE =>
      (* E1(a): this decides Boolean AC-idempotent conjunction/disjunction. *)
      rewrite_profile "propositional-AC" "rewrite(1)(conj/disj)" (fn () =>
      if boolSyntax.is_conj l then
        (state, rewrite_conj (l, r))
      else if boolSyntax.is_disj l then
        (state, rewrite_disj (l, r))
      else
        raise ERR "" "") ()
    handle Feedback.HOL_ERR _ =>

    (* |- r1 /\ ... /\ rn = ~(s1 \/ ... \/ sn) *)
    (* E1(a): resolution decides the exact Z3 NNF shape implemented here:
       a conjunction of literals/equivalences equals the negation of a
       disjunction, including the two checked negated-equivalence variants. *)
    ((state, rewrite_profile "propositional-NNF" "rewrite(2)(nnf)"
      rewrite_nnf (l, r))
    handle error as Feedback.HOL_ERR _ =>
      case source_match of SOME attempt => attempt () | NONE => raise error)
    handle Feedback.HOL_ERR _ =>

    (if prefer_boolean then
       (earlier_boolean ()
        handle Feedback.HOL_ERR _ => earlier_pure_child ())
     else earlier_boolean ())
    handle Feedback.HOL_ERR _ =>

    (* A propositional identity can contain atoms of floating-point type. *)
    (if SmtFpProve.has_fp_theory_term t then
      (let
        fun bounded_propositional target =
          rewrite_profile "propositional"
            "rewrite(fp-preflight)(skeleton)"
            (SmtResource.with_resource_step_time
              "Skeleton" "z3-rewrite-propositional"
              (fn target =>
                let
                  val measure = admitted_def_axiom_measure
                    SmtSkeletonProve.term_measure target
                in
                  (* This rung decides only propositional identities:
                     theory atoms remain opaque.  A SAT abstraction declines
                     to the FP procedure, not to a tree-expanding tautology
                     search or an unrelated theory reduction. *)
                  case SmtSkeletonProve.attempt_with_owners
                      (def_axiom_skeleton_context state)
                      def_axiom_skeleton_owners measure target of
                    SmtSkeletonProve.Proved result => #theorem result
                  | SmtSkeletonProve.Declined =>
                      raise ERR "bounded_propositional"
                        "rewrite requires floating-point theory semantics"
                end)) target
      in
      (SmtResource.or_else
         (fn () => (state, bounded_propositional t))
         (fn () =>
           ((* E1(c): exact FP theorem reuse is a redundant performance
               cache. *)
            (state, rewrite_profile "cached-checked-theorems"
               "rewrite(3)(cache-fp)"
               (fn target =>
                 Library.require_fastpath "Z3 rewrite FP theorem cache" target
                   (state_exact_cached_thm state) target) t)
            handle Feedback.HOL_ERR _ =>
              rewrite_profile "floating-point" "rewrite(4)(fp)"
                (fp_rewrite refuted state) t)))
      end handle failure as Feedback.HOL_ERR _ => remember_failure failure)
    else raise ERR "z3_rewrite" "no floating-point theory term")
    handle Feedback.HOL_ERR _ =>

      (* The bag encoding uses pointwise integer lambdas. Try the count-array
         prover, then the native sequence prover, before generic proformas. *)
      SmtResource.or_else
        (fn () =>
          (let
             (* E1(b): the general Bag prover, on its family.  The
                ladder drops the error of a decline, so the family test
                comes first and the prover's diagnostic, which prints the
                whole term, is not built. *)
             val thm = rewrite_profile "bags" "rewrite(5)(bag)"
               (fn t =>
                  if SmtBagProve.has_bag_encoding t then
                    SmtBagProve.prove SmtStepProve.prove_multiplicities t
                  else raise ERR "z3_rewrite" "no bag encoding") t
           in
             (state_cache_thm state thm, thm)
           end
           handle Feedback.HOL_ERR _ =>
             (SmtResource.or_else
                (fn () =>
                  let
                    (* E1(b): the general Seq prover, on its family,
                       tested first as for bags. *)
                    val thm = rewrite_profile "sequences" "rewrite(6)(seq)"
                      (fn t =>
                         if SmtSeqProve.has_seq_type t then
                           SmtSeqProve.typed_seq_prove_with_admission
                             (datatype_admit state) t
                         else raise ERR "z3_rewrite" "no sequence operation")
                      t
                  in
                    (state_cache_thm state thm, thm)
                  end)
                (fn () =>
                  (* Equations between concatenations of strings, before
                     the rungs below search on their constructors. *)
                  (state, rewrite_profile "strings/regex"
                    "rewrite(6a)(word-equations)"
                    SmtStringProve.word_normalization_prove t)
                  handle Feedback.HOL_ERR _ =>

                  (* E1(a): canonicalization decides polynomial normal
                     forms. *)
                  (state, rewrite_profile "polynomial-normal-form"
                    "rewrite(7)(poly-normal-form)"
                    linear_arithmetic_rewrite_prove t)
                  handle Feedback.HOL_ERR _ =>
                  (* E1(a): simplification decides quantified Boolean
                     normality. *)
                  (state, rewrite_profile "quantified-propositional"
                    "rewrite(8)(quantified-boolean)"
                    quantified_boolean_rewrite_prove t)
                  handle Feedback.HOL_ERR _ =>
                  let
                    fun proforma () = rewrite_profile "proforma-fastpaths"
                      "rewrite(9)(proforma)"
                      (native_rewrite_retry "rewrite(proforma)" t
                        (Library.require_fastpath "Z3 rewrite proforma" t
                          Z3_ProformaThms.prove_rewrite)) t
                  in (state, budgeted_rewrite proforma_retry proforma) end
                  handle Feedback.HOL_ERR _ =>
                  (* Shared application structure is a kernel congruence
                     obligation even when its result has function type.  Try
                     that checked decomposition before admitting the equality
                     as an Array extensionality problem. *)
                  (if is_function_type (Term.type_of l) andalso
                      Term.is_comb l andalso Term.is_comb r then
                     (pre_bblast_skeleton_attempted := true;
                      rewrite_profile "boolean/binder-skeleton"
                        "rewrite(9a)(skeleton-congruence)"
                        prove_skeleton ())
                   else raise ERR "z3_rewrite"
                     "no function-valued application congruence")
                  handle Feedback.HOL_ERR _ =>
                  (case SmtArrayProve.classify_rewrite
                          (quantified_context ()) t of
                     SmtArrayProve.EarlyArray =>
                       array_rewrite "rewrite(10)(array-set)"
                         SmtArrayProve.admitted_rewrite_prove
                   | SmtArrayProve.EarlySimplifiers =>
                       (array_rewrite "rewrite(10)(array-set)"
                          SmtArrayProve.admitted_rewrite_simplify
                        handle error as Feedback.HOL_ERR _ =>
                          (deferred_array :=
                             SOME SmtArrayProve.admitted_rewrite_reduce;
                           raise error))
                   | SmtArrayProve.DeferredArray =>
                       (deferred_array :=
                          SOME SmtArrayProve.admitted_rewrite_prove;
                        raise ERR "z3_rewrite" "deferred Array replay")
                   | SmtArrayProve.NoArray =>
                       raise ERR "z3_rewrite" "no Array rewrite")))))
        (fn () =>
    (* E1(c): theorem reuse is a redundant performance cache. *)
      (state, rewrite_profile "cached-checked-theorems"
        "rewrite(11)(cache)"
        (fn target =>
          case state_exact_proposed_thm state target of
            SOME theorem => theorem
          | NONE => Library.require_fastpath "Z3 rewrite theorem cache" target
              (state_inst_cached_thm state) target) t)

    handle Feedback.HOL_ERR _ =>

    (* Z3's String theory emits rewrite steps for literal normalization,
       ground `str.*` evaluation, and regex normalization. *)
    let
      (* E1(b): the general String/regex procedure has a loud boundary. *)
      val thm = rewrite_profile "strings/regex" "rewrite(12)(string)"
        SmtStringProve.string_rewrite_evaluation_prove t
    in
      (state_cache_thm state thm, thm)
    end

    handle Feedback.HOL_ERR _ =>

    (* |- ALL_DISTINCT ... /\ T = ... *)
    (* E1(a): recursive expansion decides literal-list distinctness. *)
    (state, rewrite_profile "datatype-literal-distinctness"
      "rewrite(13)(all_distinct)"
      rewrite_all_distinct (l, r))
    handle Feedback.HOL_ERR _ =>

    let
      val state = with_literal_aliases state variables
    in
    (* Booleans that stand for bits of a word, without a stated link.  This
       comes before unification, which would let such a Boolean stand for
       the other side of the first rewrite that it occurs in. *)
    let
      val (state, chosen) = with_proposed_bits state variables t
      val _ = chosen orelse
        raise ERR "z3_rewrite" "no proposed definition of a Boolean"
    in
      rewrite_profile "bit-vectors" "rewrite(12a)(fresh-bits)"
        (fn target =>
           case state_exact_proposed_thm state target of
             SOME theorem => (state, theorem)
           | NONE =>
               let
                 val theorem = bit_definition_prove state
                   (definitions_of state (variables ())) target
               in (state_cache_thm state theorem, theorem) end) t
    end
    handle Feedback.HOL_ERR _ =>

    (* Existing checked definitions normalize fresh proof names before the
       unifier is allowed to invent another definition for the same name. *)
    let
      val theorem = rewrite_profile "proof-local-definition-normalization"
        "rewrite(13a)(definition-normalization)"
        (definition_normalization_prove_with
          (fn result => checked_normalization := SOME result)
          (#var_set state)
          (if HOLset.isEmpty (#definition_hyps state) then []
           else definition_closure state (variables ()))) t
    in
      (state_cache_thm state theorem, theorem)
    end
    handle Feedback.HOL_ERR _ =>

    (* Prove a listed word or projection from its checked bits before
       unification can give the source a definition in terms of itself. *)
    let
      val free_vars = variables ()
      val _ = has_fresh_bit state free_vars orelse
        raise ERR "z3_rewrite" "no checked fresh bit in rewrite"
      val thm = SmtResource.or_else
        (fn () =>
          rewrite_profile "floating-point/bit-vectors"
            "rewrite(15)(packed-bits)"
            (bit_definition_prove state (definitions_of state free_vars)) t)
        (fn () => SmtResource.or_else
          (fn () =>
            if Redblackmap.numItems (#packed_words state) < 2 then
              raise ERR "packed_word_alias_prove" "no pair of packed words"
            else rewrite_profile "bit-vectors" "rewrite(15a)(packed-alias)"
              (SmtWordProve.bv_resource_prove_after_admission
                "packed-word-alias"
                (packed_word_alias_prove state free_vars)) t)
          (fn () =>
            rewrite_profile "bit-vectors" "rewrite(15b)(conditional-BBLAST)"
              bounded_conditional_word_prove t))
    in
      (state_cache_thm state thm, thm)
    end

    handle Feedback.HOL_ERR _ =>

    (* Resolve proof-local names before arithmetic.  These rewrites are not
       arithmetic tautologies until the fresh Z3 variable is recorded as a
       definition, and nonlinear fallback can otherwise spend a long time on
       the deliberately underconstrained formula. *)
    (* E1(a): one checked unifier decides proof-local definitions.  Safe
       definitions return immediately; bare aliases are saved for the end so
       semantic theory procedures retain their established priority. *)
    (let
        fun turned_unification (left, right, flexible) =
          let
            fun check turned =
              let
                val oriented = boolSyntax.rhs (Thm.concl turned)
                val matched = gen_instantiation_with_expected_fallback
                  (fn _ => raise ORDINARY_DEFINITION_UNIFICATION_DECLINE)
                  (left, oriented, flexible)
              in SOME (Thm.TRANS matched (Thm.SYM turned)) end
              handle ORDINARY_DEFINITION_UNIFICATION_DECLINE => NONE
          in
            case Z3_FreshDefinitions.turn_equations flexible check
                   (left, right) of
              SOME theorem => theorem
            | NONE => raise ORDINARY_DEFINITION_UNIFICATION_DECLINE
          end
        fun normalized_unification unify input =
          case !checked_normalization of
            NONE => boolean_normalized_unification unify input
          | SOME (normalization, normalized, _) =>
              let
                val (left, right) = boolSyntax.dest_eq normalized
                val theorem = boolean_normalized_unification unify
                  (left, right, #flexible_vars state)
              in Thm.EQ_MP (Thm.SYM normalization) theorem end
        val thm = rewrite_profile "proof-local-definitions"
          "rewrite(14)(unification)"
          (fn () => gen_instantiation_with_expected_fallback
            (fn input =>
               normalized_unification Library.gen_instantiation input
               handle ORDINARY_DEFINITION_UNIFICATION_DECLINE =>
                 normalized_unification turned_unification input)
            (l, r, #flexible_vars state)) ()
        val asl = Thm.hyp thm
        val old_definitions = #definition_hyps state
        val new_definitions = List.filter
          (fn definition =>
            not (HOLset.member (old_definitions, definition))) asl
        val _ = assert_rewrite_definitions state new_definitions
        fun is_safe_early_definition tm =
          let val (name, residue) = boolSyntax.dest_eq tm
          in Term.type_of name = Type.bool orelse not (Term.is_var residue) end
        val safe = List.all is_safe_early_definition new_definitions
      in
        if List.null new_definitions then
          (state_cache_thm state thm, thm)
        else if safe then
          (state_define (state_cache_thm state thm) new_definitions, thm)
        else
          (deferred_unification := SOME (thm, new_definitions);
           raise ORDINARY_DEFINITION_UNIFICATION_DECLINE)
      end
      handle ORDINARY_DEFINITION_UNIFICATION_DECLINE =>
        raise ERR "z3_rewrite" "proof-local unification declined"
           | failure as Feedback.HOL_ERR _ => remember_failure failure)

    handle Feedback.HOL_ERR _ =>

    let
      fun smt_rdiv_prove () =
        (* E1(a): proved normalization decides side-condition-closed rdiv. *)
        rewrite_profile "linear-real-division" "rewrite(19)(smt-rdiv)"
          (fn t => rewrite_operand_law t
             handle Feedback.HOL_ERR _ =>
               SmtReplayCanon.smt_rdiv_simp_prove t) t
      fun word_arithmetic rewrite_profile target =
        budgeted_rewrite word_arith_retry
          (fn () => rewrite16 rewrite_profile target)
      val thm =
        (bv_rewrite_prove word_arithmetic (rewrite_profile "bit-vectors")
           pre_bblast_skeleton remember_refutation state t
         handle Feedback.HOL_ERR _ =>

        rewrite_profile "bit-vectors" "rewrite(18a)(divider)"
          (division_prove_with (fn target =>
            budgeted_rewrite (SOME divider_retry)
              (fn () => divider_word_prove state false target))) t
         handle Feedback.HOL_ERR _ =>

        (* Before arithmetic, use the semantic bridge whenever simp can
           discharge the non-zero divisor condition. *)
        smt_rdiv_prove ()
        handle Feedback.HOL_ERR _ =>

        (* Treat an applied lambda as part of the surrounding congruence
           before translating that entire equality into arithmetic cases. *)
        (if !pre_bblast_skeleton_attempted orelse
            not (SmtResource.exists_dag (fn term =>
              Term.is_comb term andalso Term.is_abs (Term.rator term)) t)
         then raise ERR "z3_rewrite" "no unchecked application congruence"
         else pre_bblast_skeleton t)
        handle Feedback.HOL_ERR _ =>

        (* E1(b): arithmetic combines complete linear and loud NLA routes. *)
        rewrite_profile "linear/nonlinear-arithmetic" "rewrite(20)(arith)"
          (fn t =>
            if SmtStepProve.mentions_arithmetic t then SmtArithProve.prove t
            else raise ERR "z3_rewrite" "no arithmetic term") t

        )
        handle Feedback.HOL_ERR _ =>

        (* E1(b): the TypeBase-driven simplification/cases/exhaustiveness/
           acyclicity procedure is general for selected registered datatype
           facts and fails loudly outside those shapes. *)
        rewrite_profile "datatypes" "rewrite(21)(datatype)"
          (SmtDatatypeProve.datatype_prove_without_metis_with_admission
            (datatype_admit state)) t

    in
      (case !pre_bblast_state of
         SOME state' => (state', thm)
       | NONE => (state_cache_thm state thm, thm))
    end

    handle Feedback.HOL_ERR _ =>

    ordinary_propositional ()
    handle Feedback.HOL_ERR _ =>

    (* Z3 can reduce datatype redexes (case of a constructor) and reorient or
       reorder the rest in one rewrite.  The datatype rung's simp reduces the
       redexes but not the rest, and the congruence rungs below do the rest
       but not the redexes.  After the datatype admission check on the target,
       normalize each side with srw_ss and the datatype rung's rewrites in
       the checked rewrite traversal, which admits every redex, condition
       and result, and use the normalized equality to prove the rewrite.
       Only a target with a datatype redex is normalized: on any other,
       simp's general normalization would send a target the datatype
       rewrites cannot touch back through the whole ladder. *)
    rewrite_profile "datatypes" "rewrite(21a)(datatype-normalize)" (fn () =>
      let
        val _ = datatype_admit state t
        val (l_thm, r_thm) =
          case SmtDatatypeProve.normalize_equation_with_admission
                 (datatype_admit state) t of
            SmtDatatypeProve.NoRewrites =>
              raise ERR "z3_rewrite" "no datatype rewrites"
          | SmtDatatypeProve.NoRedex =>
              raise ERR "z3_rewrite" "no datatype redex"
          | SmtDatatypeProve.Normalized sides => sides
        val (l', r') = (boolSyntax.rhs (Thm.concl l_thm),
                        boolSyntax.rhs (Thm.concl r_thm))
        val _ = not (Term.aconv l l' andalso Term.aconv r r') orelse
          raise ERR "z3_rewrite" "datatype rewrites leave the target unchanged"
        fun transport (state', normalized) =
          let
            val thm = Thm.TRANS l_thm (Thm.TRANS normalized (Thm.SYM r_thm))
            val thm = Thm.EQ_MP (Thm.ALPHA (Thm.concl thm) t) thm
          in
            (state_cache_thm state' thm, thm)
          end
        (* When only one side had a redex, the other side still has Z3's
           own skeleton, which the normalization of the reduced side need
           not reproduce: try congruence on the original target before
           replaying the normalized equality through the full ladder. *)
        fun original_skeleton () =
          if !pre_bblast_skeleton_attempted orelse
             not (Term.aconv l l' orelse Term.aconv r r') then NONE
          else
            (pre_bblast_skeleton_attempted := true;
             SOME (rewrite_profile "boolean/binder-skeleton"
               "rewrite(21a)(skeleton-first)" prove_skeleton ()))
            handle Feedback.HOL_ERR _ => NONE
      in
        if Term.aconv l' r' then transport (state, Thm.REFL l')
        else
          let val target = boolSyntax.mk_eq (l', r')
          in
            case (SOME (z3_commutativity (state, target))
                  handle Feedback.HOL_ERR _ => NONE) of
              SOME result => transport result
            | NONE =>
                case original_skeleton () of
                  SOME result => result
                | NONE => with_children (fn rewrite_child =>
                    transport (rewrite_child under_binder (state, target)))
          end
      end) ()
    handle Feedback.HOL_ERR _ =>

    (* Congruence one level below a Boolean equality.  Lambda definitions
       often appear as [(f = lhs) = (f = rhs)]; prove [lhs = rhs] through
       the ordinary rewrite ladder, then lift that checked theorem through
       the shared equality context with a kernel congruence step. *)
    (* E1(a): recursive kernel congruence decides shared Boolean equality. *)
    rewrite_profile "higher-order-congruence/beta/eta"
      "rewrite(22)(equality-congruence)"
      (fn () => with_children (fn rewrite_child =>
      let
        val (ll, lr) = boolSyntax.dest_eq l
        val (rl, rr) = boolSyntax.dest_eq r
        (* [lift] rebuilds the equality around the proved argument; the
           partial applications of [=] come from [l] itself, so they are
           already instantiated at the argument type. *)
        val (sub_l, sub_r, lift) =
          if ll ~~ rl then
            (lr, rr, Thm.AP_TERM (Term.rator l))
          else if lr ~~ rr then
            (ll, rl, fn sub_thm =>
              Thm.AP_THM (Thm.AP_TERM (Term.rator (Term.rator l)) sub_thm) lr)
          else raise ERR "z3_rewrite" "no shared equality argument"
        val (state', sub_thm) =
          rewrite_child under_binder (state, boolSyntax.mk_eq (sub_l, sub_r))
        val lifted = lift sub_thm
        val thm = Thm.EQ_MP (Thm.ALPHA (Thm.concl lifted) t) lifted
      in
        (state_cache_thm state' thm, thm)
      end)) ()
    handle Feedback.HOL_ERR _ =>

    (* Congruence below a lambda; the shared `abs_congruence` handles the
       capture-avoiding binder alignment, while the body is replayed through
       `z3_rewrite` (threading the state via `state_ref`). *)
    (* E1(a): kernel abstraction congruence decides lambda bodies. *)
    rewrite_profile "higher-order-congruence/beta/eta"
      "rewrite(23)(abs-congruence)"
      (fn () => with_children (fn rewrite_child =>
      let
        val state_ref = ref state
        val thm = abs_congruence (fn (lbody, rbody) =>
          let
            val (state', body_thm) =
              rewrite_child under_binder
                (!state_ref, boolSyntax.mk_eq (lbody, rbody))
          in
            state_ref := state'; body_thm
          end) (l, r)
      in
        (!state_ref, thm)
      end)) ()
    handle Feedback.HOL_ERR _ =>

    (* E1(a): kernel beta conversion decides beta equality. *)
    (state, rewrite_profile "higher-order-congruence/beta/eta"
      "rewrite(24)(beta)" beta_equal (l, r))
    handle Feedback.HOL_ERR _ =>

    (* E1(a): kernel eta conversion decides eta equality. *)
    (state, rewrite_profile "higher-order-congruence/beta/eta"
      "rewrite(25)(eta)" eta_equal (l, r))
    handle Feedback.HOL_ERR _ =>

    (* Binder-bearing BV targets already tried this general decomposition
       before BBLAST.  If both routes declined, do not repeat partially
       completed recursive work.  Other targets reach the original fallback
       here after every semantic theory rung has declined. *)
    (if !pre_bblast_skeleton_attempted then
       raise ERR "z3_rewrite"
         "skeleton congruence already declined before BBLAST"
     else
       rewrite_profile "boolean/binder-skeleton"
         "rewrite(25a)(skeleton-congruence)" prove_skeleton ())
    handle Feedback.HOL_ERR _ =>

    deferred_array_rewrite ()
    handle Feedback.HOL_ERR _ =>

    (* Proof-local terms have already reached the general unifier before the
       theory-specific procedures above.  The examples below document why
       that semantic path exists.
       As a motivating example, when proving `(if x < y then x else y) <= x`,
       Z3 v4.12.4 asks us to prove the following rewrite as one of the proof
       steps:

       ~(x + -1 * (if x + -1 * y >= 0 then y else x) >= 0) <=>
       ~(x + -1 * $var$(z3name!0) >= 0)

       ... where z3name!0 is a variable declared by Z3 at the beginning of its
       proof certificate, but which we know nothing about at this point.

       We use the following function to unify both sides of the equality such
       that we obtain instantiations for these variables invented by Z3 (i.e. in
       this example, we'll obtain ``z3name!0 = if x + -1 * y >= 0 then y else x``):

       > Unify.simp_unify_terms [] ``<lhs>`` ``<rhs>``;

       val it = [{redex = ``$var$(z3name!0)``, residue =
         ``if x + -1 * y >= 0 then y else x``}]: (term, term) subst

       We then prove the theorem by substituting the variable(s) and add
       ``z3name!0 = if ... then y else x`` to the list of Z3-provided
       definitions (as in the `z3_intro_def` handler), to make sure it gets
       removed from the set of hypotheses of the final theorem. *)

    (* solve-eqs may substitute only explicit equality facts reconstructed from
       assertions: first those this proof has already replayed, then the
       goal's own assertions.  Z3 4.11 eliminates a solved equality without
       ever asserting it in the proof; the final hypothesis check still
       confines every source to the goal. *)
    let
      fun substitute indices assertions =
        asserted_equality_substitution_prove (datatype_admit state)
          indices (HOLset.listItems assertions) t
      val theorem = rewrite_profile "asserted-equality-substitution"
        "rewrite(25c)(asserted-equality-substitution)"
        (fn () => budgeted_rewrite asserted_retry (fn () =>
          let
            val replayed = Susp.force (#asserted_equations state)
            fun work () =
              SmtResource.or_else
                (fn () => substitute [replayed] (#asserted_hyps state))
                (fn () =>
                   substitute [replayed, Susp.force (#allowed_equations state)]
                     (HOLset.union (#asserted_hyps state,
                       #allowed_asserted_hyps state)))
          in
            case SmtResource.current_budget () of
              SmtResource.Unbudgeted => work ()
            | SmtResource.Budgeted =>
                (case SmtResource.try_resource_step_time "Arithmetic"
                    "z3-asserted-substitution" work () of
                   SOME theorem => theorem
                 | NONE =>
                     (SmtResource.budget_breached ();
                      raise ERR "z3_rewrite" "assertion substitution budget"))
          end)) ()
    in
      (state_cache_thm state theorem, theorem)
    end
    handle Feedback.HOL_ERR _ =>

    (case !deferred_unification of
       SOME (thm, asl) =>
         profile "rewrite(14)(unification:deferred-alias-return)"
           (fn () =>
             (state_define (state_cache_thm state thm) asl, thm)) ()
     | NONE => raise ERR "z3_rewrite" "no deferred proof-local definition")

    handle Feedback.HOL_ERR _ =>

    (* Keep the existing word arithmetic retry ahead of the new recovery.
       Proforma retry can only extend replay when that route also declines. *)
    (let
       val previous_attempts = !attempts
       fun unsupported () = profile "rewrite(26)(unsupported)"
         (fn target =>
           case !first_failure of
             SOME failure => raise failure
           | NONE => raise unsupported_rewrite (#supplied_version state)
               previous_attempts target) t
       fun retry pending finish otherwise =
         case Option.mapPartial (fn slot => !slot) pending of
           NONE => otherwise ()
         | SOME rung =>
             finish (rung ()) handle Feedback.HOL_ERR _ => otherwise ()
       fun retry_assertions () =
         retry asserted_retry
           (fn theorem => (state_cache_thm state theorem, theorem)) unsupported
       fun normalized_step (conversion, normalized, orientation) =
         let
           (* Try the established owners of the normalized residue
              before speculative orientation can traverse it again. *)
           val (state, proved) =
             (required_child under_binder (state, normalized)
              handle Feedback.HOL_ERR _ =>
                (state, prove_closed "rewrite(step:defined-names)"
                  normalized))
             handle Feedback.HOL_ERR _ =>
               (state, orient_definition_residue orientation)
           val theorem = Thm.EQ_MP (Thm.SYM conversion) proved
         in (state_cache_thm state theorem, theorem) end
       fun resume_children [] = retry_assertions ()
         | resume_children (next :: rest) =
             next () handle Feedback.HOL_ERR _ => resume_children rest
       fun recover () =
         let
           fun children () = resume_children (List.rev (!deferred_congruences))
           fun divider () = retry (SOME divider_retry)
             (fn theorem => (state_cache_thm state theorem, theorem)) children
           fun resume () =
             case !checked_normalization of
               NONE => divider ()
             | SOME normalization =>
                 normalized_step normalization
                 handle Feedback.HOL_ERR _ => divider ()
         in
           case defer_recovery of
             NONE => resume ()
           | SOME defer =>
               if isSome (!checked_normalization) orelse
                  isSome (!divider_retry) orelse
                  not (List.null (!deferred_congruences)) then
                 (defer resume;
                  raise ERR "z3_rewrite"
                    "checked definition recovery deferred")
               else unsupported ()
         end
       fun retry_proforma () =
         retry proforma_retry (fn theorem => (state, theorem)) recover
     in
       retry word_arith_retry
         (fn theorem => (state_cache_thm state theorem, theorem))
         retry_proforma
     end) end))
  end

  fun z3_rewrite prove_closed =
    z3_rewrite_in_step prove_closed false NONE false

  (* Operand orientation preserves the unfolded circuit. When equally
     sized circuits have different sharing, try orientation first so that
     coincident subcircuits can become shared. Otherwise use the Boolean
     prover directly. The second count traverses only the compact graph. *)
  exception PURE_BOOLEAN_DECLINE

  datatype circuit_shape =
      CircuitLeaf
    | CircuitGate of int * IntInf.int * circuit_shape list

  fun rewrite_pure_boolean_schema (state : state) target =
    let
      val _ = if Library.no_fastpath () then raise PURE_BOOLEAN_DECLINE else ()
      val (left, right) = boolSyntax.dest_eq target
      val shapes = SmtPointerTable.new
        {hint = SmtResource.pointer_code, initial = 1, plateau = 4093}
      val gate_count = ref 0
      fun unfolded CircuitLeaf = 0
        | unfolded (CircuitGate (_, count, _)) = count
      fun shape term =
        SmtPointerTable.memo shapes term (fn () =>
          if Term.is_var term then
            if Term.type_of term = Type.bool then CircuitLeaf
            else raise PURE_BOOLEAN_DECLINE
          else case SmtSkeletonProve.skeleton_children term of
            NONE => raise PURE_BOOLEAN_DECLINE
          | SOME [] => CircuitLeaf
          | SOME operands =>
              let
                val children = List.map shape operands
                val count = List.foldl
                  (fn (child, total) => unfolded child + total) 1 children
                val id = !gate_count
              in gate_count := id + 1; CircuitGate (id, count, children) end)
      val left_shape = shape left
      val left_gates = !gate_count
      val right_shape = shape right
      fun distinct root =
        let
          val seen = Array.array (!gate_count, false)
          fun collect CircuitLeaf count = count
            | collect (CircuitGate (id, _, children)) count =
                if Array.sub (seen, id) then count
                else
                  (Array.update (seen, id, true);
                   List.foldl (Lib.uncurry collect) (count + 1) children)
        in collect root 0 end
      val _ = if unfolded left_shape = unfolded right_shape andalso
                 left_gates <> distinct right_shape
              then raise PURE_BOOLEAN_DECLINE else ()
      val decide = SmtSkeletonProve.propositional_prove_in
        (#frontier_context state)
      val full = SmtResource.with_resource_step_time "Skeleton"
        "z3-pure-Boolean-rewrite"
        (SmtSkeletonProve.propositional_prove_reusing_in (!gate_count)
          (#frontier_context state))
      (* Size steers larger Boolean sources to a preliminary common-gate
         cut. An oversized or unsuccessful cut falls through to full SAT. *)
      val common_gate_cut_limit = SmtResource.max_skeleton_replay_dag_nodes
      val common_gate_tree_limit = SmtResource.max_bv_replay_term_nodes
      (* Name common compound gates only on a large Boolean source. The
         schematic theorem restores their exact values with one INST. *)
      fun cut_prove target =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          val renamed = SmtReplayCanon.new_pointer_table ()
          val substitutions = ref []
          fun collect term =
            if not (SmtPointerTable.mark seen term) then ()
            else case SmtPointerTable.lookup shapes term of
              SOME (CircuitGate (id, _, _)) =>
                if id < left_gates then
                  let val name = Term.genvar Type.bool
                  in SmtPointerTable.insert renamed term name;
                     substitutions := (name |-> term) :: !substitutions end
                else List.app collect
                  (valOf (SmtSkeletonProve.skeleton_children term))
            | _ => ()
          val _ = collect right
          val _ = not (null (!substitutions)) orelse
            raise ERR "z3-rewrite-Boolean" "no common compound gates"
          val nodes = ref (List.length (!substitutions))
          fun abstract term = SmtPointerTable.memo renamed term (fn () =>
            (nodes := !nodes + 1;
             if !nodes > common_gate_cut_limit then
               raise ERR "z3-rewrite-Boolean" "common gate view is too large"
             else if Term.is_comb term then
               let
                 val (operator, operand) = Term.dest_comb term
                 val left = abstract operator
                 val right = abstract operand
               in
                 if Portable.pointer_eq (operator, left) andalso
                    Portable.pointer_eq (operand, right) then term
                 else Term.mk_comb (left, right)
               end
             else term))
          val schematic = abstract target
          val _ = if SmtResource.word_tree_within common_gate_tree_limit
              schematic then ()
            else raise ERR "z3-rewrite-Boolean" "common gate tree is too large"
          val theorem = Thm.INST (!substitutions) (decide schematic)
        in SmtSkeletonProve.exact_conclusion target theorem end
      fun prove target =
        if !gate_count <= common_gate_cut_limit orelse left_gates = 0
        then full target
        else
          case (SmtResource.try_cpu_slice SmtResource.max_bitblast_step_time
                  (profile "rewrite(entry)(pure-Boolean:common)" cut_prove)
                  target
                handle Feedback.HOL_ERR _ => NONE) of
            SOME theorem => theorem
          | NONE => full target
      val theorem = profile "rewrite(entry)(pure-Boolean)" prove target
    in SOME theorem end
    handle PURE_BOOLEAN_DECLINE => NONE
         | Feedback.HOL_ERR _ => NONE

  (* Match the source application spine using checked definitions at its
     endpoints. Canonical orientation may no longer match their defining
     values. Leave unrelated binder bodies to the ordinary replay path. *)
  fun source_definition_rewrite
      (lookup : term -> SmtReplayGraph.source option) (state : state) target =
    let
      val (source, destination) = boolSyntax.dest_eq target
      val equal = SmtReplayTermBridge.nodewise_equality
      fun otherwise attempt fallback =
        attempt () handle Feedback.HOL_ERR error =>
          if SmtResource.is_limit error then raise Feedback.HOL_ERR error
          else fallback ()
      fun decline () = raise ERR "source_definition_rewrite"
        "source endpoints do not match checked definitions"

      fun definition variable value =
        let
          fun prove equation =
            let
              val theorem = Thm.ASSUME equation
              val oriented =
                if Term.term_eq variable (boolSyntax.lhs equation) then theorem
                else Thm.SYM theorem
              val (_, rhs) = boolSyntax.dest_eq (Thm.concl oriented)
            in Thm.TRANS oriented (equal rhs value) end
          fun choose [] = decline ()
            | choose (equation :: rest) =
                otherwise (fn () => prove equation) (fn () => choose rest)
        in
          case Redblackmap.peek (#definitions_by_lhs state, variable) of
            SOME equations => choose (HOLset.listItems equations)
          | NONE => decline ()
        end

      fun pair_code depth (left, right) =
        0w97 * SmtReplayImport.pointer_code depth left +
        SmtReplayImport.pointer_code depth right
      fun same ((left, right), (saved_left, saved_right)) =
        Portable.pointer_eq (left, saved_left) andalso
        Portable.pointer_eq (right, saved_right)
      val memo = SmtPointerTable.memo_deepening
        {hint = pair_code, same = same, depth = 3, initial = 31,
         plateau = 4093}

      fun unchanged proof = (false, Susp.delay proof)
      fun checked used_definition theorem =
        (used_definition, Susp.delay (fn () => theorem))
      fun imported_equality (left, right) =
        case (lookup left, lookup right) of
          (SOME lhs, SOME rhs) =>
            if #node lhs = #node rhs then
              SOME (unchanged (fn () =>
                Thm.TRANS (#bridge lhs) (Thm.SYM (#bridge rhs))))
            else NONE
        | _ => NONE

      (* An import hit can skip an entire unchanged prefix, including
         independently allocated occurrences. Delay congruence until both
         children are applicable and a checked definition was used. *)
      fun visit (pair as (left, right)) =
        if Portable.pointer_eq (left, right) then
          unchanged (fn () => Thm.REFL left)
        else case imported_equality pair of
          SOME plan => plan
        | NONE => memo pair (fn () =>
            if Term.is_comb left andalso Term.is_comb right then
              let
                val (changed_op, proved_op) =
                  visit (Term.rator left, Term.rator right)
                val (changed_arg, proved_arg) =
                  visit (Term.rand left, Term.rand right)
              in
                (changed_op orelse changed_arg, Susp.delay (fn () =>
                  SmtReplayTermBridge.application_bridge left right
                    (Susp.force proved_op) (Susp.force proved_arg)))
              end
            else if Term.is_var left andalso Term.is_var right then
              otherwise (fn () => checked false (equal left right)) (fn () =>
                checked true (otherwise (fn () => definition left right)
                  (fn () => Thm.SYM (definition right left))))
            else if Term.is_var left then checked true (definition left right)
            else if Term.is_var right then
              checked true (Thm.SYM (definition right left))
            else if Term.is_abs left orelse Term.is_abs right then decline ()
            else checked false (equal left right))
      val (used_definition, proof) = visit (source, destination)
    in if used_definition then Susp.force proof else decline () end

  fun z3_rewrite_entry prove_closed refutation (state, target) =
  if SmtRegLanProve.is_equiv target then
    (state, SmtRegLanProve.rewrite target)
  else
  case Lib.total rewrite_boolean_constant_schema target of
    SOME theorem => (state, theorem)
  | NONE =>
  (case Lib.total SmtStringProve.member_rewrite target of
     SOME theorem => (state, theorem)
   | NONE =>
  (case SOME (rewrite_fp_packed_atom target)
      handle Feedback.HOL_ERR _ => NONE
           | SmtFpGraph.Declined _ => NONE of
     SOME theorem => (state, theorem)
   | NONE =>
  (case SmtResource.or_else
     (fn () => SOME (rewrite_fp_sub_boolean_normal_form target))
     (fn () => NONE) of
     SOME theorem => (state, theorem)
   | NONE =>
  (case rewrite_pure_boolean_schema state target of
     SOME theorem => (state,theorem)
   | NONE => let
    val trace = !(replay_completed_steps ()) < 100 andalso
      OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1"
    val _ = if trace then
      (Feedback.HOL_MESG "Z3 rewrite: begin";
       TextIO.flushOut TextIO.stdOut) else ()
    fun orient input =
      if HOLset.isEmpty (#definition_hyps state) then
        (SmtReplayCanon.z3_rewrite_canon_conv input, NONE)
      else
        let
          val (theorem, lookup) = SmtReplayCanon.z3_rewrite_canon_with_source
            input
          val canonical = boolSyntax.rhs (Thm.concl theorem)
        in
          if Portable.pointer_eq (input, canonical) then (theorem, NONE)
          else (theorem, SOME (ref (SOME lookup)))
        end
    (* Only the releasable holder leaves the profiled function. *)
    val (orientation, imported) =
      profile "rewrite(entry)(canonical-orientation)" orient target
      handle Conv.UNCHANGED => (Thm.REFL target, NONE)
    val _ = if trace then
      (Feedback.HOL_MESG "Z3 rewrite: canonicalized";
       TextIO.flushOut TextIO.stdOut) else ()
    val canonical = boolSyntax.rhs (Thm.concl orientation)
    fun source_match holder () =
      case !holder before holder := NONE of
        NONE => raise ERR "z3_rewrite_entry" "source lookup already used"
      | SOME lookup =>
          let
            val theorem = profile "rewrite(entry)(source-definitions)"
              (source_definition_rewrite lookup state) target
          in (state_cache_thm state theorem, Thm.EQ_MP orientation theorem) end
    val (state, theorem) = SmtResource.or_else
      (fn () =>
        let val theorem = profile "rewrite(entry)(word-conversion)"
          SmtWordProve.prove_conversion_rewrite canonical
        in (state_cache_thm state theorem, theorem) end)
      (fn () => z3_rewrite prove_closed (Option.map source_match imported)
        refutation (state, canonical))
    val () = Option.app (fn holder => holder := NONE) imported
    val result = (state, Thm.EQ_MP (Thm.SYM orientation)
      (SmtSkeletonProve.exact_conclusion canonical theorem))
    val _ = if trace then
      (Feedback.HOL_MESG "Z3 rewrite: proved";
       TextIO.flushOut TextIO.stdOut) else ()
  in result end))))

  (* |- ~(!x. P x y) <=> ~(P (sk y) y)
     |- (?x. P x y) <=> P (sk y) y *)
  fun z3_skolem (state, t) =
  let
    val lhs = Lib.fst (boolSyntax.dest_eq t)
    fun skolem_theorem term =
      if boolSyntax.is_exists term then
        HolSmtTheory.SKOLEM_EXISTS
      else
        case Lib.total boolSyntax.dest_neg term of
          SOME body =>
            if boolSyntax.is_forall body then
              HolSmtTheory.SKOLEM_FORALL
            else
              raise ERR "z3_skolem" "expected a quantified formula"
        | NONE => raise ERR "z3_skolem" "expected a quantified formula"
    fun definition {redex, residue} =
      if HOLset.member (#var_set state, redex) then
        redex |-> Thm.ASSUME (boolSyntax.mk_eq (redex, residue))
      else
        raise ERR "z3_skolem"
          "match produced a definition for a non-Z3 variable"
    (* |- t = t[residue/redex], both sides copies of [t] made by SUBST. *)
    fun substituted substs = Drule.SUBST_CONV (List.map definition substs) t t
    fun instantiate accumulated substs =
      Thm.EQ_MP (Thm.SYM (substituted substs)) accumulated
    fun higher_order accumulated =
      let
        val rigid = HOLset.difference
          (Term.FVL [t] Term.empty_tmset, #var_set state)
        val (substs, tyins) =
          HolKernel.ho_match_term [] rigid t (Thm.concl accumulated)
        val _ = List.null tyins orelse
          raise ERR "z3_skolem" "match instantiated a fixed type variable"
        (* Applied witnesses need lambda definitions.  Check their beta
           instance against the SELECT theorem before recording them. *)
        val conversion = Conv.CONV_RULE
          (Conv.RAND_CONV (Conv.TOP_DEPTH_CONV Thm.BETA_CONV))
          (substituted substs)
        val accumulated = Conv.CONV_RULE
          (Conv.TOP_DEPTH_CONV Thm.BETA_CONV) accumulated
      in
        Thm.EQ_MP (Thm.SYM conversion) accumulated
      end
    (* Z3 may skolemize all or only a prefix of a binder block.  Peel at
       least one binder (this is the [sk] rule), then stop at the first
       prefix whose conclusion matches the recorded result. *)
    fun peel current accumulated =
      let
        val step = Conv.HO_REWR_CONV
          (Drule.SELECT_RULE (skolem_theorem current)) current
        val accumulated = Thm.TRANS accumulated step
        fun matched theorem =
          case Lib.total (Term.match_term t) (Thm.concl theorem) of
            SOME (substs, _) => SOME (instantiate theorem substs)
          | NONE => Lib.total higher_order theorem
      in
        case matched accumulated of
          SOME theorem => theorem
        | NONE =>
            let
              (* Simplify only the skolemized side, and only after the exact
                 prefix misses.  Simplifying the whole equivalence would also
                 turn [~(!x. ~P x)] into an existential, losing Z3's left
                 side; doing it eagerly penalizes every ordinary skolem. *)
              val normalized = Conv.CONV_RULE
                (Conv.RAND_CONV
                  (simpLib.SIMP_CONV boolSimps.bool_ss [])) accumulated
            in
              case matched normalized of
                SOME theorem => theorem
              | NONE => peel (boolSyntax.rhs (Thm.concl step)) accumulated
            end
      end
    val thm = peel lhs (Thm.REFL lhs)
    (* Restated on [t]: later steps compare [t]'s objects, not a copy. *)
    val thm = Thm.EQ_MP (Thm.ALPHA (Thm.concl thm) t) thm
    val asl = Thm.hyp thm
  in
    (state_define state asl, thm)
  end

  fun z3_symm (state, thm, t) =
    (state, if SmtRegLanProve.is_equiv (Thm.concl thm) then
       SmtReplayTermBridge.align_conclusion t (SmtRegLanProve.sym thm)
     else Thm.SYM thm)

  datatype th_lemma_cache_policy =
      D1PerformanceCache
    | SemanticProofLocalLookup

  (* Past its DAG limit the skeleton declines, and the caller's legacy
     procedure runs. *)
  fun skeleton_general_attempt state target =
    let
      val budget = SmtResource.max_skeleton_replay_dag_nodes
      val maximum = SmtResource.scaled budget
    in
      if SmtResource.exceeds budget
          (SmtResource.dag_nodes_up_to maximum target) then
        SmtSkeletonDispatch.Declined
      else SmtSkeletonDispatch.attempt (#skeleton_context state) target
    end

  fun skeleton_general_success result =
    profile "th_lemma[general](success)"
      (fn () => #theorem result) ()

  (* Equality propagation through small word slices does not need to replay
     the program producing the word.  The only learned laws below are closed
     wire identities; the caller's operands enter by checked INST afterwards. *)
  fun bv_literal_projection_in (context : fp_context) premises goal =
    let
      fun decline () = raise ERR "bv_literal_projection" "not a literal slice"
      (* Size steers large contexts to the checked word proof ladder. *)
      val projection_premise_limit = 64
      val _ = List.length premises <= projection_premise_limit orelse
        (decline (); false)
      val _ = #refresh context ()
      val admission=SmtWordGraph.new_type_admission ()
      fun small_type ty =
        let val left=ref 64
            fun visit ty = if !left=0 then false else
              (left:= !left-1;
               Type.is_vartype ty orelse
                 List.all visit (#Args (Type.dest_thy_type ty)))
        in visit ty end
      fun width term =
        let val ty=Term.type_of term
            val _=small_type ty orelse (decline (); false)
            val w=SmtWordGraph.word_width admission ty
        in if Arbnum.< (Arbnum.zero,w) andalso
              Arbnum.<= (w,Arbnum.fromInt 32) then Arbnum.toInt w
           else (decline (); 0) end
      fun number term =
        let val n=numSyntax.dest_numeral term
        in if Arbnum.<= (n,Arbnum.fromInt 32) then Arbnum.toInt n
           else (decline (); 0) end
      fun slice term =
        let val w=width term
        in if wordsSyntax.is_word_extract term then
          let val (high,low,source,_)=wordsSyntax.dest_word_extract term
              val hi=number high and lo=number low
              val source_width=width source
              val _=lo<=hi andalso hi<source_width andalso w=hi-lo+1
                orelse (decline (); false)
              val (base,offset,_)=slice source
          in (base,offset+lo,w) end
        else (term,0,w) end
      fun same (left,right) = Portable.pointer_eq (left,right) orelse
        (case (#node_id context left,#node_id context right) of
           (SOME a,SOME b)=>a=b | _=>false)
      val negative=boolSyntax.is_neg goal
      val atom=if negative then boolSyntax.dest_neg goal else goal
      val (left,right)=boolSyntax.dest_eq atom
      val (observed,literal,on_left)=
        if wordsSyntax.is_word_literal right then (left,right,true)
        else if wordsSyntax.is_word_literal left then (right,left,false)
        else (decline (); (left,right,true))
      val _=width observed=1 andalso width literal=1
        orelse (decline (); false)
      val _=wordsSyntax.is_word_extract observed orelse (decline (); false)
      val (_,_,_,one)=wordsSyntax.dest_word_extract observed
      val (observed_base,position,_)=slice observed
      fun abstract base variable term =
        let val left=ref 128
            fun visit term =
              if Portable.pointer_eq (term,base) then variable
              else if !left=0 then (decline (); term)
              else (left:= !left-1;
                if Term.is_comb term then
                  let val (f,x)=Term.dest_comb term
                  in Term.mk_comb (visit f,visit x) end
                else if Term.is_abs term then (decline (); term)
                else term)
        in visit term end
      fun candidate (selected,premise) =
        let
          val (l,r)=boolSyntax.dest_eq premise
          val (field,value,reverse)=
            if wordsSyntax.is_word_literal r then (l,r,false)
            else if wordsSyntax.is_word_literal l then (r,l,true)
            else (decline (); (l,r,false))
          val _=width field=width value orelse (decline (); false)
          val (base,offset,count)=slice field
          val _=same (base,observed_base) andalso
            offset<=position andalso position<offset+count
            orelse (decline (); false)
          val index=numSyntax.mk_numeral (Arbnum.fromInt (position-offset))
          fun extract term=wordsSyntax.mk_word_extract (index,index,term,one)
          val variable= #hole context 0 (Term.type_of base)
          val generic_field=abstract base variable field
          val generic_observed=abstract observed_base variable observed
          val wire=boolSyntax.mk_eq (generic_observed,extract generic_field)
          val _=Option.isSome (SmtReplayImport.bounded_raw_size 512 wire)
            orelse (decline (); false)
          val wire_law= #word_law context wire (fn () =>
            if Term.aconv generic_observed (extract generic_field) then
              SmtSkeletonProve.exact_conclusion wire
                (Thm.REFL generic_observed)
            else Library.replay_BBLAST_PROVE wire)
          val wire_actual=SmtSkeletonProve.exact_conclusion
            (boolSyntax.mk_eq (observed,extract field))
            (Thm.INST [variable |-> base] wire_law)
          val assumed=Thm.ASSUME premise
          val equality=if reverse then Thm.SYM assumed else assumed
          val transported=Thm.AP_TERM (Term.rator (extract field)) equality
          val observed_value=Thm.TRANS wire_actual transported
          val head=Term.rator (Term.rator atom)
          val atom_conversion=Thm.MK_COMB
            (Thm.MK_COMB (Thm.REFL head,
              if on_left then observed_value else Thm.REFL literal),
             if on_left then Thm.REFL literal else observed_value)
          val conversion=if negative then
            Thm.AP_TERM (Term.rator goal) atom_conversion else atom_conversion
          val residue=boolSyntax.rhs (Thm.concl conversion)
          val _=Option.isSome (SmtReplayImport.bounded_raw_size 8192 residue)
            orelse (decline (); false)
          val evaluation=wordsLib.WORD_EVAL_CONV residue
          val proved=SmtSkeletonProve.exact_conclusion goal
            (Drule.EQT_ELIM (Thm.TRANS conversion evaluation))
          val implication=Thm.DISCH premise proved
          val _=List.null (Thm.hyp implication) orelse (decline (); false)
        in
          if List.length premises=1 then implication else
            let
              val variables=List.tabulate (List.length premises,
                fn i=> #hole context i Type.bool)
              val result= #hole context (List.length premises) Type.bool
              val given=boolSyntax.mk_imp (List.nth (variables,selected),result)
              val schema=boolSyntax.mk_imp
                (given,boolSyntax.list_mk_imp (variables,result))
              val law= #word_law context schema (fn () =>
                Thm.DISCH given (List.foldr
                  (fn (premise,proof)=>Thm.DISCH premise proof)
                  (Thm.MP (Thm.ASSUME given)
                    (Thm.ASSUME (List.nth (variables,selected)))) variables))
              val actual=Thm.INST
                ((result |-> goal)::ListPair.map
                  (fn (variable,premise)=>variable |-> premise)
                  (variables,premises)) law
            in Thm.MP actual implication end
        end
      fun choose []=decline ()
        | choose (item::rest)=candidate item
            handle Feedback.HOL_ERR _=>choose rest
                 | Conv.UNCHANGED=>choose rest
      val theorem=choose (ListPair.zip
        (List.tabulate (List.length premises,fn i=>i),premises))
    in SmtSkeletonProve.exact_conclusion
      (boolSyntax.list_mk_imp (premises,goal)) theorem end

  fun th_lemma_wrapper cache_policy (name : string)
    (th_lemma_implementation : state * Term.term -> state * Thm.thm)
    (state, thms, t) : state * Thm.thm =
  let
    val t' = boolSyntax.list_mk_imp (List.map Thm.concl thms, t)
    val has_proforma = name = "arith" orelse name = "array"
    val cache_rung = if has_proforma then "2" else "1"
    fun cached target =
      case cache_policy of
        D1PerformanceCache =>
          (* E1(c): fallback re-proves this redundant cache's family. *)
          Library.require_fastpath "Z3 th-lemma theorem cache" target
            (state_inst_cached_thm state) target
      | SemanticProofLocalLookup =>
          (* E1(a): finite checked-state lookup and instantiation is complete. *)
          state_inst_cached_thm state target
    fun cached_or derive target =
      (state, profile ("th_lemma[" ^ name ^ "](" ^ cache_rung ^ ")(cache)")
         cached target)
      handle Feedback.HOL_ERR _ => derive target
    fun checked_general target =
      let
        fun word_data term =
          wordsSyntax.is_word_type (Term.type_of term) andalso
          (boolSyntax.is_cond term orelse
           (let val (head,_) = boolSyntax.strip_comb term
                val {Thy,Name,...} = Term.dest_thy_const head
            in Thy="smtfloat" andalso Name="smtfp_pack_bv" end
            handle Feedback.HOL_ERR _ => false))
        fun retained target =
          let
            fun phase name action = profile
              ("th_lemma[bv](retained-" ^ name ^ ")") action
            val sources=ref []
            fun children term = if word_data term then
                (sources:=term :: !sources; [])
              else if Term.is_comb term then
                [Term.rator term,Term.rand term] else []
            val {complete,...} = phase "scan" (fn () =>
              SmtResource.bounded_structure_with_children children (fn _=>())
                SmtResource.max_bv_replay_term_nodes target) ()
            val _ = complete andalso not (List.null (!sources)) orelse
              raise ERR "bv_retained_data" "no bounded retained frontier"
            val graph=SmtReplayGraph.new ()
            val scope=SmtReplayGraph.root_scope graph
            val _ = phase "sources" (fn () =>
              List.app (fn source => ignore
                (SmtReplayGraph.retain_source graph scope source)) (!sources)) ()
            val source= #node (phase "import"
              (SmtReplayGraph.import graph scope
                SmtResource.max_skeleton_replay_dag_nodes) target)
            val plan = phase "discover"
              (SmtWordGraph.graph_normalize_in (#word_context state)
                graph scope) source
            val theorem=phase "prove"
              (SmtWordGraph.prove_discovered_in (#word_context state)
                graph scope) plan
          in phase "anchor" (SmtSkeletonProve.exact_conclusion target)
            theorem end
        (* Both word proofs abstract a shared DAG over typed variables.
           Assign each hole once, in traversal order. The program proof
           exposes conditionals and first collects Boolean arguments.
           The ordinary proof can often skip that extra traversal. *)
        fun abstract_schema {program, keep_boolean} target =
          let
            val context = #fp_context state
            val id = SmtReplaySchemaBuilder.node_ids_for_call
              (fn term => case #node_id context term of SOME key => key
                | NONE => raise ERR "bv_word_schema"
                  "unindexed template input")
            val memo = ref (Redblackmap.mkDict Int.compare)
            val substitutions = ref []
            val count = ref 0
            fun conditional term = wordsSyntax.is_word_type (Term.type_of term)
              andalso boolSyntax.is_cond term
            fun opaque_bool term = Term.type_of term = Type.bool andalso
              not (Term.is_var term) andalso
              not (Option.isSome (SmtSkeletonProve.skeleton_children term))
              andalso not (case Lib.total boolSyntax.dest_eq term of
                SOME (left,_) => wordsSyntax.is_word_type (Term.type_of left)
              | NONE => let val (head,_) = boolSyntax.strip_comb term
                            val {Thy,...} = Term.dest_thy_const head
                        in Thy = "words" orelse Thy = "fcp" end)
            fun data term =
              if Term.is_var term then
                wordsSyntax.is_word_type (Term.type_of term)
              else if program then
                (word_data term andalso not (conditional term)) orelse
                opaque_bool term
              else word_data term
            fun remember key result =
              (memo := Redblackmap.insert (!memo,key,result); result)
            fun hole term =
              let val variable = #hole context (!count) (Term.type_of term) in
                count := !count + 1;
                substitutions := (variable |-> term) :: !substitutions;
                variable
              end
            fun boolean_argument term =
              Term.type_of term = Type.bool andalso
              not (Term.aconv term boolSyntax.T orelse
                   Term.aconv term boolSyntax.F)
            fun retain term =
              if boolean_argument term then
                let val key = id term in
                  case Redblackmap.peek (!memo,key) of
                    SOME _ => ()
                  | NONE => ignore (remember key (hole term))
                end
              else ()
            val seen = ref (HOLset.empty Int.compare)
            fun collect term =
              let val key = id term in
                if HOLset.member (!seen,key) then ()
                else (seen := HOLset.add (!seen,key);
                  if data term then ()
                  else if program andalso conditional term then
                    let val (guard,yes,no) = boolSyntax.dest_cond term
                    in collect yes; collect no; collect guard end
                  else if Term.is_comb term then
                    let
                      val ty = Term.type_of term
                      val _ = if ty <> Type.bool andalso
                          not (Lib.can Type.dom_rng ty) then
                        List.app retain (#2 (boolSyntax.strip_comb term))
                      else ()
                    in collect (Term.rator term); collect (Term.rand term) end
                  else ())
              end
            exception NeedsBoolean
            fun returns_boolean ty =
              case Lib.total Type.dom_rng ty of NONE => ty = Type.bool
              | SOME (_,range) => returns_boolean range
            fun abstract fast term =
              let val key = id term in
                case Redblackmap.peek (!memo,key) of
                  SOME result => result
                | NONE => remember key
                    (if data term then hole term
                     else if Term.is_comb term then
                       let
                         val (operator,operand) = Term.dest_comb term
                         val _ = if fast andalso boolean_argument operand
                             andalso not (returns_boolean
                               (Term.type_of operator))
                           then raise NeedsBoolean else ()
                         val left = abstract fast operator
                         val right = abstract fast operand
                       in
                         if Portable.pointer_eq (operator,left) andalso
                            Portable.pointer_eq (operand,right) then term
                         else SmtReplaySchemaBuilder.application
                           (#schema_builder context) (left,right)
                       end
                     else term)
              end
            val _ = if program then collect target else ()
            val label = if program then "program-abstract" else "abstract"
            val schema = profile ("th_lemma[bv](schema-" ^ label ^ ")")
              (fn () => abstract keep_boolean target handle NeedsBoolean =>
                (memo := Redblackmap.mkDict Int.compare;
                 substitutions := []; count := 0;
                 collect target; abstract false target)) ()
          in (schema,!substitutions) end
        fun schematic keep_boolean target =
          let
            fun phase name action = profile
              ("th_lemma[bv](schema-" ^ name ^ ")") action
            val context = #fp_context state
            val (schema,substitutions) = abstract_schema
              {program=false, keep_boolean=keep_boolean} target
            val _ = not (List.null substitutions) orelse
              raise ERR "bv_word_schema" "no retained word data"
            fun binder_free term=not (Term.is_abs term) andalso
              List.all binder_free (SmtResource.term_children term)
            fun owned () =
              if Option.isSome (SmtReplayImport.bounded_raw_size
                  SmtResource.max_bv_replay_term_nodes schema) andalso
                  binder_free schema then
                SmtWordGraph.prove_in (#word_context state) schema
              else raise ERR "bv_word_schema" "needs retained graph replay"
            fun fallback () = if keep_boolean then
                raise ERR "bv_word_schema" "compact Boolean frontier declined"
              else owned ()
            exception CompactDecline of string
            fun compact () =
              let
                val _ = Option.isSome (SmtReplayImport.bounded_raw_size
                  SmtResource.max_skeleton_replay_dag_nodes schema) orelse
                  raise CompactDecline "size"
                val admission = SmtWordGraph.new_type_admission ()
                fun inspect term =
                  let
                    val ty=Term.type_of term
                    val _ = SmtWordGraph.admit_primitive_type admission ty
                    val remaining=ref 64
                    fun small ty=if !remaining=0 then false else
                      (remaining:= !remaining-1;
                       Type.is_vartype ty orelse
                         List.all small (#Args (Type.dest_thy_type ty)))
                    val _=small ty orelse raise CompactDecline "types"
                    val _=not (Term.is_abs term)
                      orelse raise CompactDecline "binder"
                    val _ = if wordsSyntax.is_word_type ty andalso
                        Arbnum.compare (SmtWordGraph.word_width admission ty,
                          Arbnum.fromInt 32)=GREATER then
                      raise CompactDecline "width" else ()
                  in List.app inspect (SmtResource.term_children term) end
                val _ = phase "admit" inspect schema
              in phase "law" (fn () => #word_law (#fp_context state) schema
                (fn () =>
                  (profile "th_lemma[bv](compact-word-template)"
                    (fn source=>let
                      fun native ()=let
                        val normalized=Library.replay_word_normalize_conv source
                        val theorem=SmtBitBlastProve.prove
                          (#bitblast (#fp_context state))
                          (boolSyntax.rhs (Thm.concl normalized))
                       in Thm.EQ_MP (Thm.SYM normalized) theorem end
                    in if SmtReplayCompactWord.eligible source then
                      (SmtReplayCompactWord.prove_schema
                        (#bitblast context) (#atomic_law context)
                        (#word_law context) source
                       handle SmtReplayCompactWord.Declined=>native ())
                     else native () end) schema
                   handle Feedback.HOL_ERR _ =>
                     profile "th_lemma[bv](compact-owned-template)" owned ()))) () end
            val law = compact ()
              handle CompactDecline reason =>
                       profile ("th_lemma[bv](owned-" ^ reason ^ ")")
                         fallback ()
                   | Feedback.HOL_ERR _ => fallback ()
                   | Conv.UNCHANGED => fallback ()
            val _ = phase "output-admit" (fn () =>
              Option.isSome (SmtReplayImport.bounded_raw_size
                SmtResource.max_bv_replay_term_nodes (Thm.concl law)) andalso
                binder_free (Thm.concl law) orelse
              raise ERR "bv_word_schema" "template needs graph realization") ()
            val theorem = phase "inst" (Thm.INST substitutions) law
          in phase "anchor" (SmtSkeletonProve.exact_conclusion target)
            theorem end
        fun conditional_schematic target =
          let
            val context = #fp_context state
            val (schema,substitutions) = abstract_schema
              {program=true, keep_boolean=false} target
          in SmtReplayCompactWord.prove_in (#sat context)
            (SmtReplayCompactWord.prove_schema (#bitblast context)
               (#atomic_law context) (#word_law context))
            (#hole context) target substitutions schema end
        (* This rung bit-blasts words over 32 bits whole, where the
           skeleton route is cheaper, so there that route goes first. *)
        val wide_word = SmtResource.contains (fn t =>
            wordsSyntax.is_word_type (Term.type_of t) andalso
            (Arbnum.> (wordsSyntax.size_of t, Arbnum.fromInt 32)
             handle Feedback.HOL_ERR _ => false))
        fun old_word_schema target =
          let fun schema () =
                profile "th_lemma[bv](word-schema)" (schematic false) target
          in if not (wide_word target) then schema () else
            (* Past a limit the skeleton declines to the word schema. *)
            case profile "th_lemma[bv](wide-skeleton)"
                    (skeleton_general_attempt state) target of
              SmtSkeletonDispatch.Proved result =>
                skeleton_general_success result
            | SmtSkeletonDispatch.Declined => schema () end
        fun word_schema target =
          (profile "th_lemma[bv](compact-program-law)"
             conditional_schematic target
           handle Feedback.HOL_ERR _=>
               profile "th_lemma[bv](retained-word-data)" retained target
            | SmtReplayCompactWord.Declined=>
                profile "th_lemma[bv](retained-word-data)" retained target
            | Conv.UNCHANGED=>
                profile "th_lemma[bv](retained-word-data)" retained target)
          handle Feedback.HOL_ERR _ => old_word_schema target
               | Conv.UNCHANGED => old_word_schema target
        fun old_shared target =
          (profile "th_lemma[bv](Boolean-word-schema)"
             (schematic true) target
           handle Feedback.HOL_ERR _ => word_schema target)
          handle Feedback.HOL_ERR _ =>
                   SmtWordGraph.prove_in (#word_context state) target
        fun shared target =
          (profile "th_lemma[bv](literal-projection)"
             (fn () => bv_literal_projection_in (#fp_context state)
               (List.map Thm.concl thms) t) ()
           handle Feedback.HOL_ERR _ => old_shared target
                | Conv.UNCHANGED => old_shared target)
        fun derive target =
          (* The arithmetic dispatcher has already tried the skeleton
             prover on this implication before entering the wrapper.
             Neither proforma nor cache lookup changes the target. *)
          if name = "arith" then th_lemma_implementation (state, target)
          else case skeleton_general_attempt state target of
            SmtSkeletonDispatch.Proved result =>
              (state, skeleton_general_success result)
          | SmtSkeletonDispatch.Declined =>
              th_lemma_implementation (state, target)
        (* Shared-word replay owns its schema caches. Only the general
           prover populates the theorem net, whose lookup needs a separate
           unfolded-tree admission. Consult it when entering that prover. *)
        fun general () = cached_or derive target
      in
        if name <> "bv" then general ()
        else
          let
            fun binder_limit error =
              SmtResource.is_limit error andalso
              Feedback.top_function_of error = "term_children"
            datatype admission = Fits | Oversized | BinderLimit | Unknown
            val admitted =
              (if #fits_word_dag (#fp_context state) target
               then Fits else Oversized)
              handle Feedback.HOL_ERR error =>
                if binder_limit error then BinderLimit else Unknown
            fun recover_binders () =
              profile "th_lemma[bv](retained-word-binders)"
                (SmtResource.with_resource_step_time "BitVector"
                  "z3-bv-retained-word-binders"
                  (SmtWordGraph.prove_retained_binders_in
                    (#word_context state))) target
            fun accept theorem = (state_cache_thm state theorem,theorem)
            fun retry error =
              if SmtResource.is_limit error andalso
                 Feedback.top_function_of error = "bv-th-lemma" then
                (accept
                  (profile "th_lemma[bv](retained-circuit)"
                    (SmtWordGraph.prove_retained_in (#word_context state))
                    target
                    handle Feedback.HOL_ERR refusal =>
                      if binder_limit refusal then recover_binders ()
                      else raise Feedback.HOL_ERR refusal)
                 handle Feedback.HOL_ERR _ => raise Feedback.HOL_ERR error)
              else raise Feedback.HOL_ERR error
          in
            case admitted of
              Fits =>
                ((state, profile "th_lemma[bv](shared-word)"
                   (SmtResource.with_resource_step_time
                     "BitVector" "z3-bv-shared-word" shared) target)
                 handle Feedback.HOL_ERR _ => general ())
            | Oversized =>
                (general () handle Feedback.HOL_ERR error => retry error)
            | BinderLimit =>
                (* General replay starts with its own admission. Recover
                   only if that original attempt also ends at this fence. *)
                (general () handle Feedback.HOL_ERR error =>
                  if binder_limit error then
                    (accept (recover_binders ())
                     handle Feedback.HOL_ERR _ => raise Feedback.HOL_ERR error)
                  else retry error)
            | Unknown => general ()
          end
      end
    fun general () = checked_general t'
    val (state, thm) =
      if has_proforma then
        let
          fun proforma () =
            profile ("th_lemma[" ^ name ^ "](1)(proforma)")
              (Library.require_fastpath "Z3 th-lemma proforma" t'
                (Z3_ProformaThms.prove Z3_ProformaThms.th_lemma_thms)) t'
        in
          (* The general rung's diagnostic wins if the retry declines. *)
          SmtResource.budget_ladder
            (SmtResource.budget_rung (fn () => (state, proforma ())))
            [fn _ => SOME (general ())]
        end
      else general ()
  in
    (state, Drule.LIST_MP thms thm)
  end

  (* Bags have no Z3 proof-theory tag: their encoded count arrays arrive at
     the arith or array registry entries below.  Retain a dedicated wrapper
     nevertheless so the bag route has the same cache/proforma discipline and
     profile identity as every other checked theory re-prover. *)
  val z3_th_lemma_bag =
    th_lemma_wrapper D1PerformanceCache "bag" (fn (state, t) =>
    let
      (* E1(b): the general Bag prover fails loudly outside its family. *)
      val thm = profile "th_lemma[bag](2)(bag_prove)"
        (SmtBagProve.prove SmtStepProve.prove_multiplicities) t
    in
      (state_cache_thm state thm, thm)
    end)

  fun bv_th_lemma_basic_branch prove decline fallback target =
    if SmtWordProve.has_word_atom target then
      bv_next_rung prove fallback target
    else
      decline target

  fun arith_bv_fallback t fallback holerr =
    if SmtWordProve.has_word_atom t then fallback t
    else raise Feedback.HOL_ERR holerr

  (* The single production entry for TASK_19's propositionally-valid modulo
     atom-expansion class.  Admission is a code-level precondition in the
     dispatcher; a decline or failure lets the owning legacy theory rung
     run. *)
  val z3_th_lemma_arith_generic =
    th_lemma_wrapper D1PerformanceCache "arith" (fn (state, t) =>
    let
      (* Arithmetic certificates for Char comparisons contain the same
         let-expanded bit sums as Char certificates.  Compact and normalize
         those sums before invoking linear arithmetic; EQ_MP below transports
         the checked result back to Z3's exact declared clause. *)
      val is_character_arithmetic =
        SmtStringProve.char_word_expansion_domain t
      val normalization =
        if is_character_arithmetic then
          SmtResource.or_else
            (fn () => SmtStringProve.compact_char_word_core t)
            (fn () => Thm.REFL t)
        else Thm.REFL t
      val normalized = boolSyntax.rhs (Thm.concl normalization)
        handle Feedback.HOL_ERR _ => raise ERR "z3_th_lemma_arith"
          ("normalizer did not return an equality: " ^
           Library.thm_to_string normalization)
      (* Z3's mixed Char/arithmetic clauses expose Boolean guards as
         conditional integer weights.  Prove the admitted additive bound
         directly from general endpoint lemmas, avoiding an exponential
         conditional split. *)
      fun weighted_sum_arith_prove target =
        let
          fun strip_clause term antecedents =
            if boolSyntax.is_neg term then
              (List.rev antecedents, term)
            else
              case Lib.total boolSyntax.dest_imp term of
                SOME (antecedent, consequent) =>
                  strip_clause consequent (antecedent :: antecedents)
              | NONE => (List.rev antecedents, term)
          val (antecedents, conclusion) = strip_clause target []
          fun endpoint_bound lower conditional =
            let
              val (guard, upper, lower_endpoint) =
                boolSyntax.dest_cond conditional
              val _ = Term.aconv lower_endpoint intSyntax.zero_tm orelse
                raise ERR "endpoint_bound" "nonzero lower endpoint"
              val assumed_guard =
                if lower then guard else boolSyntax.mk_neg guard
              val bound = if lower then
                  intSyntax.mk_leq (upper, conditional)
                else intSyntax.mk_leq (conditional, lower_endpoint)
              fun prove_from premise =
                let
                  val implication = boolSyntax.mk_imp (premise, bound)
                  val theorem = simpLib.SIMP_PROVE
                    (simpLib.++
                      (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                    [integerTheory.int_ge,
                     smtstringz3Theory.char_bit_word18,
                     smtstringz3Theory.int_cond_weight_nonpositive,
                     smtstringz3Theory.int_cond_weight_nonnegative,
                     smtstringz3Theory.int_cond_weight_at_least]
                    implication
                in
                  Thm.MP theorem (Thm.ASSUME premise)
                end
              fun normalize_guard term =
                boolSyntax.rhs (Thm.concl
                  (simpLib.SIMP_CONV
                    (simpLib.++
                      (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                    [smtstringz3Theory.char_bit_word18] term))
                handle Conv.UNCHANGED => term
              val expected_guard = normalize_guard assumed_guard
              val theorem =
                case List.find
                    (fn premise => Term.aconv
                      (normalize_guard premise) expected_guard)
                    antecedents of
                  SOME premise => prove_from premise
                | NONE => raise ERR "endpoint_bound"
                    "normalized endpoint guard is not an antecedent"
            in
              (if lower then upper else lower_endpoint, theorem)
            end
          fun nonnegative_fact conditional =
            let
              val theorem = Drule.SPEC_ALL
                smtstringz3Theory.int_cond_weight_nonnegative
              val proposition = intSyntax.mk_leq
                (intSyntax.zero_tm, conditional)
              val substitution =
                Term.match_term (Thm.concl theorem) proposition
            in
              Drule.INST_TY_TERM substitution theorem
            end
          fun lower_bound_term term =
            if intSyntax.is_plus term then
              let
                val (left, right) = intSyntax.dest_plus term
                val (left_bound, left_theorem) = lower_bound_term left
                val (right_bound, right_theorem) = lower_bound_term right
                val combined = Drule.MATCH_MP integerTheory.INT_LE_ADD2
                  (Thm.CONJ left_theorem right_theorem)
              in
                (intSyntax.mk_plus (left_bound, right_bound), combined)
              end
            else
              case Lib.total (endpoint_bound true) term of
                SOME result => result
              | NONE =>
                  case Lib.total nonnegative_fact term of
                    SOME theorem => (intSyntax.zero_tm, theorem)
                  | NONE => if List.null (Term.free_vars term) then
                      (term, Thm.SPEC term integerTheory.INT_LE_REFL)
                    else raise ERR "lower_bound_term"
                      "non-literal additive leaf"
          fun upper_bound_fact conditional =
            let
              val theorem = Drule.SPEC_ALL
                smtstringz3Theory.int_cond_weight_upper_bound
              val (_, upper, _) = boolSyntax.dest_cond conditional
              val proposition = intSyntax.mk_leq (conditional, upper)
              val substitution =
                Term.match_term (Thm.concl theorem) proposition
            in
              Drule.INST_TY_TERM substitution theorem
            end
          fun upper_bound_term term =
            if intSyntax.is_plus term then
              let
                val (left, right) = intSyntax.dest_plus term
                val (left_bound, left_theorem) = upper_bound_term left
                val (right_bound, right_theorem) = upper_bound_term right
                val combined = Drule.MATCH_MP integerTheory.INT_LE_ADD2
                  (Thm.CONJ left_theorem right_theorem)
              in
                (intSyntax.mk_plus (left_bound, right_bound), combined)
              end
            else
              case Lib.total (endpoint_bound false) term of
                SOME result => result
              | NONE =>
                  case Lib.total upper_bound_fact term of
                    SOME theorem =>
                      let val (_, upper, _) = boolSyntax.dest_cond term
                      in (upper, theorem) end
                  | NONE => if List.null (Term.free_vars term) then
                      (term, Thm.SPEC term integerTheory.INT_LE_REFL)
                    else raise ERR "upper_bound_term"
                      "non-literal additive leaf"
          val conclusion_body = Lib.total boolSyntax.dest_neg conclusion
          val logical_inputs = antecedents @
            (case conclusion_body of SOME body => [body] | NONE => [])
          fun denied_threshold antecedent =
            let
              val inequality = boolSyntax.dest_neg antecedent
              val (left, right) = intSyntax.dest_leq inequality
            in
              if List.null (Term.free_vars left) then
                SOME (antecedent, true, left, right)
              else if List.null (Term.free_vars right) then
                SOME (antecedent, false, right, left)
              else NONE
            end
            handle Feedback.HOL_ERR _ => NONE
          val (denied, is_lower, threshold, code) =
            case List.mapPartial denied_threshold antecedents of
              quadruple :: _ => quadruple
            | [] => raise ERR "weighted_sum_arith_prove"
                "no denied threshold"
          fun contains needle haystack = not (List.null
            (HolKernel.find_terms (Term.aconv needle) haystack))
          val difference_antecedent =
            case List.find (fn antecedent =>
              contains code antecedent andalso not (List.null
                (HolKernel.find_terms boolSyntax.is_cond antecedent)))
              logical_inputs of
              SOME antecedent => antecedent
            | NONE => raise ERR "weighted_sum_arith_prove"
                "no difference antecedent"
          fun code_difference term =
            let
              val (left, right) = intSyntax.dest_plus term
            in
              if Term.aconv left code then SOME right
              else if Term.aconv right code then SOME left
              else NONE
            end
            handle Feedback.HOL_ERR _ => NONE
          val negative_sum =
            case List.mapPartial code_difference
              (HolKernel.find_terms intSyntax.is_plus
                difference_antecedent) of
              term :: _ => term
            | [] => raise ERR "weighted_sum_arith_prove"
                "no code difference"
          val (factor_left, factor_right) =
            intSyntax.dest_mult negative_sum
          val sum =
            if List.null (HolKernel.find_terms boolSyntax.is_cond factor_left)
            then factor_right else factor_left
          val contradiction =
            if is_lower then
              let
                val (_, raw_bound) = lower_bound_term sum
                val bound = simpLib.SIMP_RULE
                  (simpLib.++ (boolSimps.bool_ss,
                    intSimps.INT_REDUCE_ss)) [] raw_bound
                val (derived_threshold, _) =
                  intSyntax.dest_leq (Thm.concl bound)
                val threshold_to_derived = intLib.ARITH_PROVE
                  (intSyntax.mk_leq (threshold, derived_threshold))
                  handle Feedback.HOL_ERR _ =>
                    raise ERR "weighted_sum_arith_prove"
                      ("lower threshold comparison failed: " ^
                       Library.term_to_string threshold ^ " <= " ^
                       Library.term_to_string derived_threshold)
                val threshold_at_most_sum = Drule.MATCH_MP
                  integerTheory.INT_LE_TRANS
                  (Thm.CONJ threshold_to_derived bound)
                val sum_at_most_code = intSyntax.mk_leq (sum, code)
                val equivalence = boolSyntax.mk_eq
                  (difference_antecedent, sum_at_most_code)
                val substitution = Term.match_term
                  (Thm.concl
                    smtstringz3Theory.int_nonnegative_add_neg_mul)
                  equivalence
                val bridge = Drule.INST_TY_TERM substitution
                  smtstringz3Theory.int_nonnegative_add_neg_mul
                val difference = Thm.EQ_MP bridge
                  (Thm.ASSUME difference_antecedent)
                val threshold_at_most_code = Drule.MATCH_MP
                  integerTheory.INT_LE_TRANS
                  (Thm.CONJ threshold_at_most_sum difference)
              in
                Thm.MP (Thm.NOT_ELIM (Thm.ASSUME denied))
                  threshold_at_most_code
              end
            else
              let
                val (_, raw_bound) = upper_bound_term sum
                val bound = simpLib.SIMP_RULE
                  (simpLib.++ (boolSimps.bool_ss,
                    intSimps.INT_REDUCE_ss)) [] raw_bound
                val (_, derived_threshold) =
                  intSyntax.dest_leq (Thm.concl bound)
                val derived_to_threshold = intLib.ARITH_PROVE
                  (intSyntax.mk_leq (derived_threshold, threshold))
                  handle Feedback.HOL_ERR _ =>
                    raise ERR "weighted_sum_arith_prove"
                      ("upper threshold comparison failed: " ^
                       Library.term_to_string derived_threshold ^ " <= " ^
                       Library.term_to_string threshold)
                val sum_at_most_threshold = Drule.MATCH_MP
                  integerTheory.INT_LE_TRANS
                  (Thm.CONJ bound derived_to_threshold)
                val code_at_most_sum = intSyntax.mk_leq (code, sum)
                val equivalence = boolSyntax.mk_eq
                  (difference_antecedent, code_at_most_sum)
                val substitution = Term.match_term
                  (Thm.concl
                    smtstringz3Theory.int_nonpositive_add_neg_mul)
                  equivalence
                val bridge = Drule.INST_TY_TERM substitution
                  smtstringz3Theory.int_nonpositive_add_neg_mul
                val difference = Thm.EQ_MP bridge
                  (Thm.ASSUME difference_antecedent)
                val code_at_most_threshold = Drule.MATCH_MP
                  integerTheory.INT_LE_TRANS
                  (Thm.CONJ difference sum_at_most_threshold)
              in
                Thm.MP (Thm.NOT_ELIM (Thm.ASSUME denied))
                  code_at_most_threshold
              end
          val proved_conclusion =
            case conclusion_body of
              SOME body => Thm.MP (Thm.SPEC body boolTheory.IMP_F)
                (Thm.DISCH body contradiction)
            | NONE => Thm.MP
                (Thm.SPEC conclusion boolTheory.FALSITY) contradiction
          val exact = List.foldr
            (fn (antecedent, theorem) => Thm.DISCH antecedent theorem)
            proved_conclusion antecedents
          val _ = Term.aconv (Thm.concl exact) target orelse
            raise ERR "weighted_sum_arith_prove"
              ("target mismatch; actual=" ^
               Library.term_to_string (Thm.concl exact) ^
               "; expected=" ^ Library.term_to_string target)
        in
          exact
        end
      fun contextual_arith_prove target =
        Tactical.default_prover (target,
          Tactical.THEN
            (Tactical.REPEAT Tactic.STRIP_TAC,
             Tactical.THEN
               (bossLib.FULL_SIMP_TAC
                  (simpLib.++ (bossLib.srw_ss(),
                    intSimps.INT_REDUCE_ss)) [],
                intLib.ARITH_TAC)))
      (* Past its budget a character rung fails, and the next one runs. *)
      fun bounded_char_arith case_id prove target =
        SmtResource.with_resource_step_time "String" case_id prove target
      fun conditional_endpoint_prove target =
        let
          val guards = HOLset.listItems (HOLset.fromList Term.compare
            (List.map (fn conditional =>
               let val (guard, _, _) = boolSyntax.dest_cond conditional
               in guard end)
             (HolKernel.find_terms boolSyntax.is_cond target)))
          val guard =
            case guards of
              [guard] => guard
            | _ => raise ERR "conditional_endpoint_prove"
                "not a one-guard endpoint clause"
        in
          Tactical.default_prover (target,
            Tactical.THEN
              (Tactical.REPEAT Tactic.STRIP_TAC,
               Tactical.THEN
                 (Tactic.ASM_CASES_TAC guard,
                  bossLib.FULL_SIMP_TAC
                    (simpLib.++
                      (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                    [integerTheory.int_ge])))
        end
      fun ordinary_arithmetic () =
        profile "th_lemma[arith](3)" SmtArithProve.prove normalized
        handle Feedback.HOL_ERR holerr =>
          (* E1(a): legacy arith-tagged BV failures end in complete
             BBLAST. *)
          arith_bv_fallback normalized
            (profile "th_lemma[arith](4)(bv)" SmtWordProve.prove) holerr
      fun generic_normalized () =
        if not (SmtResource.exists_dag (Term.same_const SmtReplayCanon.emod_tm)
              normalized) then ordinary_arithmetic ()
        else case SmtArithProve.remainder_bounds normalized of
          NONE => ordinary_arithmetic ()
        | SOME {mixed, prove} =>
            let
              val prove = profile "th_lemma[arith](remainder-bounds)" prove
              fun bounds SmtResource.Budgeted =
                    SmtResource.try_resource_step_time "Arithmetic"
                      "z3-remainder-bounds" prove ()
                | bounds SmtResource.Unbudgeted = SOME (prove ())
              fun ordinary _ = SOME (ordinary_arithmetic ())
            in
              if mixed then SmtResource.budget_ladder ordinary [bounds]
              else SmtResource.budget_ladder bounds [ordinary]
            end
      fun denied_closed_threshold antecedent =
        let
          val inequality = boolSyntax.dest_neg antecedent
          val (left, right) = intSyntax.dest_leq inequality
        in
          List.null (Term.free_vars left) orelse
          List.null (Term.free_vars right)
        end
        handle Feedback.HOL_ERR _ => false
      val (normalized_antecedents, _) = boolSyntax.strip_imp normalized
      val is_weighted_clause =
        List.exists denied_closed_threshold normalized_antecedents
      val normalized_thm =
        if Term.aconv normalized boolSyntax.T then boolTheory.TRUTH
        else if not is_character_arithmetic then generic_normalized ()
        else if List.null
          (HolKernel.find_terms boolSyntax.is_cond normalized)
        then
          (SmtResource.or_else
             (fn () =>
               profile "th_lemma[arith](contextual-char)"
                 (bounded_char_arith "z3-contextual-char"
                   contextual_arith_prove) normalized)
             generic_normalized)
        else
          (SmtResource.or_else
             (fn () =>
               profile "th_lemma[arith](conditional-endpoint)"
                 (bounded_char_arith "z3-char-conditional-endpoint"
                   conditional_endpoint_prove) normalized)
             (fn () =>
               if is_weighted_clause then
                 (profile "th_lemma[arith](char-conditionals)"
                    weighted_sum_arith_prove normalized
                  handle failure as Feedback.HOL_ERR _ =>
                    (generic_normalized ()
                     handle Feedback.HOL_ERR _ => raise failure))
               else generic_normalized ()))
      val thm = Thm.EQ_MP (Thm.SYM normalization) normalized_thm
        handle Feedback.HOL_ERR _ => raise ERR "z3_th_lemma_arith"
          ("failed to transport normalized theorem: normalization=" ^
           Library.thm_to_string normalization ^ "; theorem=" ^
           Library.thm_to_string normalized_thm)
    in
      (* cache 'thm' *)
      (state_cache_thm state thm, thm)
    end)

  val z3_th_lemma_array_generic =
    th_lemma_wrapper D1PerformanceCache "array" (fn (state, t) =>
    (SmtResource.or_else
       (fn () =>
         let
           (* E1(b): the budgeted array procedure covers selected beta, update,
              symbolic-index and extensional shapes and fails loudly outside
              them or at its D4 boundary. *)
           val thm = profile "th_lemma[array](3)(array_prove)"
             SmtArrayProve.array_steered t
         in
           (* cache 'thm' *)
           (state_cache_thm state thm, thm)
         end)
       (fn () =>
         raise ERR "z3_th_lemma_array"
           ("unsupported th-lemma shape: theory=array; checked replay is " ^
            "only implemented for function-update " ^
            "select/store/extensionality " ^
            "lemmas; conclusion=" ^ Library.term_to_string t))))

  fun th_lemma_target (_, thms, t) =
    boolSyntax.list_mk_imp (List.map Thm.concl thms, t)

  fun z3_th_lemma_arith (args as (state, thms, _)) =
    let
      val target = th_lemma_target args
      fun legacy () =
        if SmtBagProve.has_native_bag_encoding target then
          z3_th_lemma_bag args
        else
          z3_th_lemma_arith_generic args
      fun bounded_propositional () =
        SmtResource.or_else
          (fn () =>
            let
              val theorem = profile "th_lemma[arith](outer-taut)"
                (bounded_taut_prove "z3-arith-outer-taut") target
            in
              (state, Drule.LIST_MP thms theorem)
            end)
          legacy
    in
      case skeleton_general_attempt state target of
        SmtSkeletonDispatch.Proved result =>
          (state, Drule.LIST_MP thms (skeleton_general_success result))
      | SmtSkeletonDispatch.Declined => bounded_propositional ()
    end

  fun z3_th_lemma_array args =
    if SmtBagProve.has_native_bag_encoding (th_lemma_target args) then
      z3_th_lemma_bag args
    else
      z3_th_lemma_array_generic args

  val z3_th_lemma_basic =
    th_lemma_wrapper D1PerformanceCache "basic" (fn (state, t) =>
    let
      fun unsupported attempts =
        raise ERR "z3_th_lemma_basic"
          ("unsupported th-lemma shape: theory=basic; " ^
           "attempted fragment classes=[" ^
           String.concatWith ", " (List.rev attempts) ^
           "]; checked replay is implemented for Boolean, arithmetic, " ^
           "bit-vector and array equality simplification lemmas; " ^
           "conclusion=" ^ Library.term_to_string t)

      fun metis attempts =
        (* E1(b): METIS is general proof search with a loud boundary. *)
        profile "th_lemma[basic](6)(METIS)" metis_prove ([], t)
        handle Feedback.HOL_ERR _ => unsupported
          ("first-order-proof-search" :: attempts)

      fun array attempts =
        if has_array_atom t then
          ((* E1(b): the budgeted selected array/set procedure has a loud
               unsupported boundary. *)
           SmtResource.or_else
             (fn () =>
               profile "th_lemma[basic](5)(array)" SmtArrayProve.array_prove t)
             (fn () => metis ("array" :: attempts)))
        else metis attempts

      fun bv attempts =
        bv_th_lemma_basic_branch
          (* E1(a): the terminal BBLAST route decides bit-vectors. *)
          (profile "th_lemma[basic](4)(bv)" SmtWordProve.prove)
          (fn _ => array attempts)
          (fn _ => array ("bv" :: attempts)) t

      fun arith attempts =
        if has_arith_atom t then
          ((* E1(b): arithmetic has complete linear and loud NLA routes. *)
           profile "th_lemma[basic](3)(arith)" SmtArithProve.prove t
           handle Feedback.HOL_ERR _ => bv ("arith" :: attempts))
        else bv attempts

      (* E1(a): TAUT_PROVE decides the propositional fragment. *)
      val thm = SmtResource.or_else
        (fn () =>
          profile "th_lemma[basic](2)(TAUT_PROVE)"
            (bounded_taut_prove "z3-basic-taut") t)
        (fn () => arith ["boolean"])
    in
      (* cache 'thm' *)
      (state_cache_thm state thm, thm)
    end)

  val z3_th_lemma_bv =
    th_lemma_wrapper D1PerformanceCache "bv" (fn (state, t) =>
      let
        (* A retained divider lemma uses the same proof-local equations as
           a rewrite. Final replay closes the equations the theorem used. *)
        val thm = SmtResource.or_else
          (fn () => division_prove_with (divider_word_prove state false) t)
          (fn () => SmtWordProve.prove t)
      in
        (state_cache_thm state thm, thm)
      end)

  fun z3_th_lemma_datatype remember (args as (_,premises,_)) =
    let
      fun prove (state, target) =
        let
          fun defer retry = remember (fn () => Option.map (fn theorem =>
            (state_cache_thm state theorem, Drule.LIST_MP premises theorem))
            (retry ()))
          val theorem = profile "th_lemma[datatype](2)"
            (#prove (#datatype_services state) defer) target
        in (state_cache_thm state theorem,theorem) end
    in th_lemma_wrapper D1PerformanceCache "datatype" prove args end

  fun advanced_th_lemma_obligation_theory ({theory, ...}
      : th_lemma_metadata) =
    case theory of
      "floating-point" => "fp"
    | "fpa" => "fp"
    | "sequence" => "seq"
    | "sequences" => "seq"
    | "strings" => "string"
    | "str" => "string"
    | "regex" => "regexp"
    | "re" => "regexp"
    | other => other

  fun advanced_th_lemma_obligation metadata =
  let
    val theory = advanced_th_lemma_obligation_theory metadata
    val feature_suffix =
      if theory = "nonlinear-arith" then "nonlinear-arith" else theory
    val feature = "proof-rule:th-lemma-" ^ feature_suffix
  in
    {missing_feature = feature, failing_case_ids = [feature]}
  end

  fun unsupported_advanced_th_lemma_message (state : state)
      (metadata : th_lemma_metadata) t =
  let
    val {missing_feature, failing_case_ids} =
      advanced_th_lemma_obligation metadata
  in
    "unsupported th-lemma shape: " ^
    th_lemma_metadata_to_string metadata ^
    "; z3_version=" ^ #supplied_version state ^
    "; missing feature: " ^ missing_feature ^
    "; failing case IDs: " ^ String.concatWith ", " failing_case_ids ^
    "; proof-format limitation=Z3 does not emit a checked certificate " ^
    "for HolSmt replay of this advanced theory family; conclusion=" ^
    Library.term_to_string t
  end

  fun z3_th_lemma_advanced_unsupported metadata =
    th_lemma_wrapper SemanticProofLocalLookup
      ("advanced:" ^ #theory metadata) (fn (state, t) =>
      (* E1(b): an uncached advanced family reaches this loud boundary. *)
      profile ("th_lemma[advanced:" ^ #theory metadata ^
        "](2)(unsupported)")
        (fn target =>
          raise ERR "z3_th_lemma_advanced_unsupported"
            (unsupported_advanced_th_lemma_message state metadata target)) t)

  (* Defensive only: no th-lemma-fp occurrence was observed in any of the
     TASK_02 proofs from supported Z3 4.11.2--4.15.3.  Keep the route checked
     nonetheless, with the FP shape gate ahead of every prover rung. *)
  fun z3_th_lemma_fp _ (state, thms, t) =
  let
    val t' = boolSyntax.list_mk_imp (List.map Thm.concl thms, t)
    fun traced_head term =
      let val (head, _) = boolSyntax.strip_comb term in
        if Term.is_const head then
          let val {Thy, Name, ...} = Term.dest_thy_const head
          in Thy ^ "$" ^ Name end
        else if Term.is_var head then "variable"
        else "compound"
      end
    fun trace_fp stage =
      let
        val mode = OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE"
      in
        if mode = SOME "full" orelse mode = SOME "1" andalso
            !(replay_completed_steps ()) < 700 then
          (Feedback.HOL_MESG
            ("Z3 FP lemma: " ^ stage ^ " nodes=" ^
             Int.toString (SmtResource.dag_nodes_up_to 1025 t') ^
             " completed=" ^ Int.toString (!(replay_completed_steps ())) ^
             (case Lib.total boolSyntax.dest_eq t of
                SOME (left, right) =>
                  " heads=" ^ traced_head left ^ "," ^ traced_head right
              | NONE => " head=" ^ traced_head t) ^
             (if stage = "begin" andalso mode = SOME "full" andalso
                 Option.isSome (SmtReplayImport.bounded_raw_size 3000 t') then
                " target=" ^ SmtResource.bounded_text 2500
                  (Library.term_to_string t')
              else ""));
           TextIO.flushOut TextIO.stdOut)
        else ()
      end
    fun symbolic_fp target =
      SmtFpProve.fp_prove_with_decompositions_and_arith
        SmtArithProve.prove [] target
    fun shared_fp_circuit target =
      let
        val seen = ref (HOLset.empty Term.compare)
        val fp_sources = ref ([] : Term.term list)
        val rounding_sources = ref ([] : Term.term list)
        val (rounding_var, _) = boolSyntax.dest_forall
          (Thm.concl smtfloatReplayRoundingTheory.smtfp_rounding_onehot)
        val rounding_type = Term.type_of rounding_var
        fun is_fp_source term =
          (let val {Thy, Tyop, ...} =
                 Type.dest_thy_type (Term.type_of term)
           in Thy = "smtfloat" andalso Tyop = "smtfp" andalso
              (Term.is_var term orelse boolSyntax.is_select term) end)
          handle Feedback.HOL_ERR _ => false
        fun collect term =
          if HOLset.member (!seen, term) then ()
          else
            (seen := HOLset.add (!seen, term);
             if is_fp_source term then
               fp_sources := term :: !fp_sources else ();
             if Term.type_of term = rounding_type andalso
                (Term.is_var term orelse boolSyntax.is_select term) then
               rounding_sources := term :: !rounding_sources
             else ();
             List.app collect (SmtResource.term_children term))
        val _ = collect target
        val facts = List.map SmtFpProve.canonical_fields (!fp_sources) @
          List.map (fn mode => Thm.SPEC mode
            smtfloatReplayRoundingTheory.smtfp_rounding_onehot)
            (!rounding_sources)
        val implication = List.foldr boolSyntax.mk_imp target
          (List.map Thm.concl facts)
        val normalized =
          SmtResource.with_resource_step_time "BitVector"
            "z3-fp-shared-word-normalize"
            SmtWordGraph.normalize implication
          handle Conv.UNCHANGED => Thm.REFL implication
        val residue = boolSyntax.rhs (Thm.concl normalized)
        val circuit =
          CPC_ProofReplay.prove_boolean_circuit residue
        val proved = Thm.EQ_MP (Thm.SYM normalized) circuit
        val proof = List.foldl
          (fn (fact, theorem) => Thm.MP theorem fact) proved facts
        val _ = List.null (Thm.hyp proof) andalso
          Term.aconv (Thm.concl proof) target orelse
          raise ERR "z3_th_lemma_fp"
            "shared circuit proof did not close the exact target"
      in proof end
    (* Size steers the order of symbolic and circuit FP proof. *)
    val symbolic_fp_dag_threshold = 256
    fun circuit_or_symbolic target =
      if SmtResource.dag_nodes_up_to symbolic_fp_dag_threshold target <=
         symbolic_fp_dag_threshold then
        (symbolic_fp target
         handle (original as Feedback.HOL_ERR _) =>
           (trace_fp "symbolic declined; shared circuit begin";
            shared_fp_circuit target
            handle Feedback.HOL_ERR _ => raise original))
      else
        (trace_fp "shared circuit begin";
         shared_fp_circuit target
         handle Feedback.HOL_ERR holerr =>
             (trace_fp ("shared circuit declined: " ^
               SmtResource.bounded_text 160
                 (Feedback.message_of holerr));
              symbolic_fp target))
    val () =
      if SmtFpProve.has_fp_theory_term t' then ()
      else SmtFpProve.unsupported t'
    val _ = trace_fp "begin"
    val (general, thm) =
      case Lib.total (state_inst_cached_thm state) t' of
        SOME cached => (true, cached)
      | NONE =>
        let
          fun general () =
            case skeleton_general_attempt state t' of
              SmtSkeletonDispatch.Proved result =>
                (true, skeleton_general_success result)
            | SmtSkeletonDispatch.Declined =>
                (false, profile "th_lemma[fp](1)" circuit_or_symbolic t')
          fun packed () =
            (false, profile "th_lemma[fp](packed-atom)"
              (rewrite_fp_packed_atom_in (#fp_context state)) t')
            handle Feedback.HOL_ERR _ => general ()
                 | SmtFpGraph.Declined _ => general ()
        in
          (false, profile "th_lemma[fp](pack-roundtrip)"
             rewrite_fp_pack_roundtrip t')
          handle Feedback.HOL_ERR _ => packed ()
               | SmtFpGraph.Declined _ => packed ()
        end
    val _ = trace_fp "proved"
    val state' =
      if general then state
      else
        (trace_fp "cache begin";
         let val cached = state_cache_thm state thm
         in trace_fp "cache end"; cached end)
    val _ = trace_fp "apply begin"
    val applied = Drule.LIST_MP thms thm
    val _ = trace_fp "apply end"
  in
    (state', applied)
  end

  fun z3_th_lemma_advanced metadata =
    if advanced_th_lemma_obligation_theory metadata = "fp" then
      z3_th_lemma_fp metadata
    else
      z3_th_lemma_advanced_unsupported metadata

  fun unsupported_string_th_lemma_message dispatch_theory
      (state : state) (metadata : th_lemma_metadata) t =
  let
    val {missing_feature, failing_case_ids} =
      advanced_th_lemma_obligation metadata
  in
    "unsupported th-lemma shape: theory=" ^ dispatch_theory ^ "; " ^
    th_lemma_metadata_to_string metadata ^
    "; z3_version=" ^ #supplied_version state ^
    "; missing feature: " ^ missing_feature ^
    "; failing case IDs: " ^ String.concatWith ", " failing_case_ids ^
    "; proof-format limitation=the checked string prover has no rung for " ^
    "this clause shape; conclusion=" ^ Library.term_to_string t
  end

  (* `gate` runs the theory preconditions that must surface their own
     enumerated diagnostic.  Deciding this before the prover keeps the gate
     distinguishable from an ordinary prover failure — the contextual rung
     below would otherwise mask a gated clause behind the generic unsupported
     message. *)
  fun string_th_lemma_wrapper dispatch_theory gate metadata make_theory_rung
      (state, thms, t) =
  let
    val t' = boolSyntax.list_mk_imp (List.map Thm.concl thms, t)
    val context = HOLset.listItems (#asserted_hyps state)
    val () = gate t'
    fun theory make =
      (* E1(b): the general String/regex procedure gates its family. *)
      make (profile ("th_lemma[" ^ dispatch_theory ^ "](1)(theory)")) t'
    fun contextual () =
      (* E1(b): contextual String/regex replay fails loudly at exit. *)
      SmtStringProve.string_contextual_rung_cached
        (profile ("th_lemma[" ^ dispatch_theory ^ "](2)(contextual)"))
        (#string_index_cache state) context t'
    fun unsupported () =
      raise ERR ("z3_th_lemma_" ^ dispatch_theory)
        (unsupported_string_th_lemma_message dispatch_theory
          state metadata t')
    (* Without a theory rung, only the hypotheses in scope give this handler
       something that the general step prover, tried after it, lacks. *)
    fun legacy () =
      case make_theory_rung of
        NONE =>
          if List.null context then unsupported ()
          else
            (* The second rung only declines: a sole rung would run without
               its budget. *)
            (SmtResource.budget_ladder (contextual ())
               [fn _ => raise ERR "string_th_lemma_wrapper" "declined"]
             handle Feedback.HOL_ERR _ => unsupported ())
      | SOME make =>
          let
            val theory_rung = theory make
            val contextual_rung = contextual ()
          in
            if not (List.null context) andalso
               SmtStringProve.has_contextual_index_target t'
            then SmtResource.budget_ladder contextual_rung [theory_rung]
            else SmtResource.budget_ladder theory_rung [contextual_rung]
          end handle Feedback.HOL_ERR _ => unsupported ()
    val (general, thm) =
      case skeleton_general_attempt state t' of
        SmtSkeletonDispatch.Proved result =>
          (true, skeleton_general_success result)
      | SmtSkeletonDispatch.Declined => (false, legacy ())
  in
    (if general orelse dispatch_theory = "char" then state
     else state_cache_thm state thm,
     Drule.LIST_MP thms thm)
  end

  val z3_th_lemma_native_seq =
    th_lemma_wrapper D1PerformanceCache "seq" (fn (state, t) =>
    let
      val thm =
        (* E1(b): the general Seq procedure gates its supported family. *)
        SmtResource.budget_ladder
          (fn budget =>
            profile "th_lemma[seq](2)(seq_prove)"
              (SmtSeqProve.seq_rung (datatype_admit state) budget) t)
          [profile "th_lemma[seq](acyclicity)"
             (SmtResource.budget_rung (fn () =>
                SmtDatatypeProve.acyclicity_prove_with_admission
                  (datatype_admit state) t)),
           fn budget =>
            (* E1(b): contextual Seq replay fails loudly at its boundary. *)
            profile "th_lemma[seq](3)(contextual)"
              (SmtSeqProve.contextual_rung (datatype_admit state) budget
                (HOLset.listItems (#asserted_hyps state))) t]
    in
      (state_cache_thm state thm, thm)
    end)

  val witness_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites
      [smtstringz3Theory.seq_eq_def,
       smtstringz3Theory.seq_witness_suffix_characteristic,
       smtstringz3Theory.seq_witness_suffix_length,
       smtstringz3Theory.smtstr_witness_suffix_characteristic,
       smtstringz3Theory.smtstr_witness_suffix_length_characteristic,
       smtstringz3Theory.seq_witness_head_tail_characteristic,
       smtstringz3Theory.smtstr_witness_head_tail_characteristic,
       smtstringz3Theory.smtstr_witness_prefix_mismatch_lengths,
       smtstringz3Theory.smtstr_witness_mismatch,
       smtstringz3Theory.smtstr_witness_char_bound]))

  fun guarded_witness_prove facts target =
    let
      val assumed = Thm.ASSUME (boolSyntax.mk_neg target)
      val branch = SmtSeqEquations.conjunctive_facts assumed
      val available = branch @ facts
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      fun body th = boolSyntax.dest_neg (Thm.concl th)
      fun apply rule theorem =
        Thm.MP (Drule.PART_MATCH (#1 o boolSyntax.dest_imp) rule
          (Thm.concl theorem)) theorem
      fun strip_seq_eq th =
        case Lib.total (Conv.CONV_RULE (Conv.RAND_CONV
            (Conv.REWR_CONV smtstringz3Theory.seq_eq_def))) th of
          SOME fact => fact
        | NONE => th
      val denied = Susp.delay (fn () => List.map strip_seq_eq branch)
      fun same a b =
        if Susp.force order (a, b) = EQUAL then
          SOME (SmtReplayTermBridge.nodewise_equality a b)
        else NONE
      fun cancel a b =
        let
          val left = SmtSeqEquations.normal_conv a
          val right = SmtSeqEquations.normal_conv b
          val middle = same (boolSyntax.rhs (Thm.concl left))
                            (boolSyntax.rhs (Thm.concl right))
        in Option.map (fn middle =>
          Thm.TRANS left (Thm.TRANS middle (Thm.SYM right))) middle end
      fun contradict compare denied theorem =
        Option.map (fn equality => Thm.MP denied (Thm.EQ_MP equality theorem))
          (compare (Thm.concl theorem) (body denied))
      fun align a b =
        case same a b of
          SOME equality => SOME equality
        | NONE => if boolSyntax.is_eq b then
            SmtResource.or_else (fn () => cancel a b) (fn () => NONE)
          else NONE
      fun close theorem =
        if boolSyntax.is_neg (Thm.concl theorem) then
          Lib.get_first (contradict same theorem) (Susp.force denied)
        else Lib.get_first (fn fact =>
          if boolSyntax.is_neg (Thm.concl fact) then
            case contradict align fact theorem of
              SOME proof => SOME proof
            | NONE => contradict align fact (Thm.SYM theorem)
          else NONE) (Susp.force denied)
      fun split bounds =
        let
          val guards = Drule.CONJUNCTS bounds
          val rules = List.concat (List.map Drule.CONJUNCTS
            [smtstringz3Theory.seq_witness_head_tail_characteristic,
             smtstringz3Theory.smtstr_witness_head_tail_characteristic])
          fun decompose guard =
            Lib.get_first (fn rule =>
              case Lib.total (apply rule) guard of
                SOME theorem => close (Drule.EQT_ELIM theorem)
              | NONE => NONE) rules
          fun mismatch rule =
            case Lib.total (apply rule) bounds of
              SOME theorem =>
                (case close theorem of
                   SOME result => SOME result
                 | NONE =>
                     let val reversed = Conv.CONV_RULE
                       (Conv.RAND_CONV Conv.SYM_CONV) theorem
                     in close reversed end)
            | NONE => NONE
        in
          case Lib.get_first decompose guards of
            SOME result => SOME result
          | NONE => Lib.get_first mismatch
              [smtstringz3Theory.seq_witness_mismatch,
               smtstringz3Theory.smtstr_witness_mismatch]
        end
      fun order_bounds prefix =
        Lib.get_first (fn other =>
          if boolSyntax.is_neg (Thm.concl other) then
            Lib.get_first (fn rule =>
              Option.mapPartial split
                (Lib.total (apply rule) (Thm.CONJ prefix other)))
              [smtstringz3Theory.smtstr_witness_mismatch_order,
               smtstringz3Theory.seq_witness_mismatch_order]
          else NONE) available
      val length_head = Term.prim_mk_const
        {Thy = "smtstring", Name = "smtstr_len"}
      val numeric = Susp.delay (fn () => List.filter (fn th =>
        SmtResource.exists_dag (fn t => listSyntax.is_length t orelse
          Term.same_const t length_head) (Thm.concl th)) available)
      fun length_bounds prefix =
        let
          fun use rule =
            let
              val rule = Drule.SPEC_ALL rule
              val (tests, _) = boolSyntax.dest_imp (Thm.concl rule)
              val (negative, bound) = boolSyntax.dest_conj tests
              val rule = Thm.DISCH negative (Thm.DISCH bound
                (Thm.MP rule (Thm.CONJ (Thm.ASSUME negative)
                                      (Thm.ASSUME bound))))
            in
              case Lib.total (apply rule) prefix of
                NONE => NONE
              | SOME remainder =>
                  let
                    val (goal, _) = boolSyntax.dest_imp (Thm.concl remainder)
                    val bound = SmtResource.or_else
                      (fn () => SOME (SmtSeqEquations.prove_length_bound
                        (Susp.force numeric) goal))
                      (fn () => NONE)
                  in Option.mapPartial (split o Thm.MP remainder) bound end
            end
        in Lib.get_first use
          [smtstringz3Theory.smtstr_witness_prefix_mismatch_lengths,
           smtstringz3Theory.seq_witness_mismatch_lengths]
        end
      val prefix_heads = [
        Term.prim_mk_const {Thy = "list", Name = "isPREFIX"},
        Term.prim_mk_const {Thy = "smtstring", Name = "smtstr_prefixof"}]
      fun negative_prefix fact =
        case Lib.total body fact of
          SOME atom =>
            let val (head, args) = boolSyntax.strip_comb atom in
              length args = 2 andalso List.exists (Term.same_const head)
                prefix_heads
            end
        | NONE => false
      fun from_prefix fact =
        if negative_prefix fact then
          case order_bounds fact of
            SOME result => SOME result
          | NONE => length_bounds fact
        else NONE
    in
      case Lib.get_first from_prefix available of
        SOME contradiction => Thm.CCONTR target contradiction
      | NONE => raise ERR "guarded_witness_prove" "no proved witness guard"
    end

  (* Use the definitions of the typed sequence witnesses in the step.
     Any definition used in its proof is discharged at finalization. *)
  fun z3_seq_witnesses candidates (state : state, premises, goal) =
    let
      fun decline () =
        raise ERR "z3_seq_witnesses" "no sequence witness occurs"
      val variables = replay_free_variables goal
      val definitions = List.filter (fn equation =>
        HOLset.member (variables, boolSyntax.lhs equation)) candidates
      val () = if null definitions then decline () else ()
      val (unfold, term) =
        checked_definition_normalization (#var_set state) definitions goal
      fun simplify facts =
        let
          val implication =
            boolSyntax.list_mk_imp (List.map Thm.concl facts, term)
          val rewrite = Option.getOpt
            (SmtSharedSimp.normal_form witness_rules [] implication,
             Thm.REFL implication)
          val reduced = boolSyntax.rhs (Thm.concl rewrite)
          val theorem =
            if Term.aconv reduced boolSyntax.T then boolTheory.TRUTH
            else SmtSeqEquations.cancel_prove reduced
        in Drule.LIST_MP facts (Thm.EQ_MP (Thm.SYM rewrite) theorem) end
      fun prove facts = SmtResource.or_else
        (fn () => guarded_witness_prove facts term)
        (fn () => simplify facts)
      fun contextual () =
        let
          val assertions = HOLset.union (#asserted_hyps state,
                                        #allowed_asserted_hyps state)
          val facts = List.concat (List.map
            (SmtSeqEquations.conjunctive_facts o Thm.ASSUME)
            (HOLset.listItems assertions))
        in prove facts end
      val theorem = SmtResource.or_else (fn () => prove []) contextual
    in
      (state, Drule.LIST_MP premises (Thm.EQ_MP (Thm.SYM unfold) theorem))
    end

  (* Z3's `seq` tag covers both Phase-4 Strings and polymorphic sequences.
     The latter are native HOL lists, while String remains on its dedicated
     carrier.  Keep the existing string wrapper intact for the former and
     select the native re-prover before any string-specific fallback. *)
  fun z3_th_lemma_seq metadata (args as (state, thms, t)) =
    let
      val target = boolSyntax.list_mk_imp (List.map Thm.concl thms, t)
      fun string_route () =
        string_th_lemma_wrapper "seq" SmtStringProve.check_seq_type
          metadata NONE args
      fun direct_head_tail theorem =
        let
          fun attempt theorem =
            let
              val substitution = Term.match_term (Thm.concl theorem) t
              val instance = Drule.INST_TY_TERM substitution theorem
              val _ = Term.aconv (Thm.concl instance) t orelse
                raise ERR "z3_th_lemma_seq" "direct instance mismatch"
            in
              instance
            end
          val theorem = Drule.SPEC_ALL theorem
          val instance = attempt theorem
            handle Feedback.HOL_ERR _ => attempt (Thm.SYM theorem)
        in
          (state, instance)
        end
      val direct = Lib.total (Lib.tryfind direct_head_tail)
        [smtstringz3Theory.seq_head_tail_word18,
         smtstringz3Theory.seq_head_tail_word18_z3_index,
         smtstringz3Theory.seq_head_tail_word18_eq,
         smtstringz3Theory.smtstr_from_code_length_valid_clause,
         smtstringz3Theory.smtstr_to_code_length_one_lower_clause,
         smtstringz3Theory.smtstr_to_code_length_one_upper_clause,
         smtstringz3Theory.char_seq_unit_inv,
         smtstringz3Theory.seq_head_tail_word18_z3_index]
      fun ordinary () =
        if SmtSeqProve.has_seq_type target then z3_th_lemma_native_seq args
        else
          case (SmtResource.or_else
            (fn () => SOME (profile "th_lemma_seq(word-equations)"
               SmtSeqEquations.cancel_prove target))
            (fn () => SmtResource.or_else
               (fn () =>
                  SOME (SmtStringProve.replay_parametric_seq_prove target))
               (fn () => NONE))) of
            SOME theorem => (state, Drule.LIST_MP thms theorem)
          | NONE => string_route ()
    in
      case direct of
        SOME result => result
      | NONE =>
          case Z3_FreshDefinitions.sequence_definitions (#fresh_data state) of
            [] => ordinary ()
          | definitions =>
              SmtResource.or_else
                (fn () => z3_seq_witnesses definitions (state, thms, target))
                ordinary
    end

  fun z3_th_lemma_char metadata =
    string_th_lemma_wrapper "char" (fn _ => ()) metadata
      (SOME SmtStringProve.char_prove_rung)

  fun z3_trans (state, thm1, thm2, t) =
    (state, if SmtRegLanProve.is_equiv t then
       SmtReplayTermBridge.align_conclusion t (SmtRegLanProve.trans thm1 thm2)
     else Thm.TRANS thm1 thm2)

  (* `z3_trans_star` is supposed to handle multiple symmetry and transitivity
     rules. Z3 provides the following example:

     A1 |- R a b   A2 |- R c b   A3 |- R c d
     --------------------------------------- trans*
                A1 u A2 u A3 |- R a d

     Although more generally, the proof rule is supposed to handle any number of
     theorems passed as arguments and any path between the elements.

     R must be a symmetric and transitive relation. Equality is the only
     relation observed in Z3 proof traces, so replay equality chains directly
     and keep METIS only as a measurable fallback. *)

  fun trans_star_exact_prove (thms, t) =
  let
    fun term_eq (t1, t2) = Term.compare (t1, t2) = EQUAL
    val (lhs, rhs) = boolSyntax.dest_eq t
      handle Feedback.HOL_ERR _ =>
        raise ERR "trans_star_exact_prove"
          ("conclusion is not an equation: " ^ Library.term_to_string t)
    fun edge_thms thm =
      let
        val (l, r) = boolSyntax.dest_eq (Thm.concl thm)
          handle Feedback.HOL_ERR _ =>
            raise ERR "trans_star_exact_prove"
              ("premise is not an equation: " ^
               Library.term_to_string (Thm.concl thm))
      in
        [(l, r, thm), (r, l, Thm.SYM thm)]
      end
    fun add_outgoing (from, next, thm) edges =
      let val outgoing = Option.getOpt (Redblackmap.peek (edges, from), [])
      in Redblackmap.insert (edges, from, (next, thm) :: outgoing) end
    val edges = List.foldl
      (fn (thm, edges) => List.foldl
        (fn (edge, edges) => add_outgoing edge edges) edges (edge_thms thm))
      (Redblackmap.mkDict Term.compare) thms
    fun search [] [] _ = NONE
      | search [] pending visited = search (List.rev pending) [] visited
      | search ((node, path) :: rest) pending visited =
          if term_eq (node, rhs) then
            SOME (List.rev path)
          else
            let
              fun add_edge ((next, thm), (queue, visited')) =
                if HOLset.member (visited', next) then
                  (queue, visited')
                else
                  ((next, thm :: path) :: queue, HOLset.add (visited', next))
              val outgoing = Option.getOpt (Redblackmap.peek (edges, node), [])
              val (new_queue, visited') =
                List.foldl add_edge (pending, visited) (List.rev outgoing)
            in
              search rest new_queue visited'
            end
    fun chain [] = Thm.ALPHA lhs rhs
      | chain (thm :: thms') =
          List.foldl (fn (next, acc) => Thm.TRANS acc next) thm thms'
  in
    case search [(lhs, [])] [] (HOLset.singleton Term.compare lhs) of
      SOME path => chain path
    | NONE =>
        raise ERR "trans_star_exact_prove"
          ("no equality path from " ^ Library.term_to_string lhs ^
           " to " ^ Library.term_to_string rhs ^ " through " ^
           Int.toString (List.length thms) ^ " premise(s)")
  end

  fun z3_trans_star (state, thms, t) =
    if SmtRegLanProve.is_equiv t then
      (state, SmtRegLanProve.congruence thms t)
    else (state, profile "trans_star[exact]"
      trans_star_exact_prove (thms, t))
    handle (exact_err as Feedback.HOL_ERR _) =>
      (state, profile "trans_star[metis-fallback]" metis_prove (thms, t))
      handle Feedback.HOL_ERR _ => raise exact_err

  fun z3_true_axiom (state, t) =
    (state, boolTheory.TRUTH)

  fun z3_unit_resolution (state, thms, t) =
    (state,unit_resolution (thms,t))
    handle failure as Feedback.HOL_ERR _ =>
      ((state,normalized_unit_resolution (thms,t))
       handle Feedback.HOL_ERR _ => raise failure)

  (* end of inference rule implementations *)

  (***************************************************************************)
  (* proof traversal, turning proofterms into theorems                       *)
  (***************************************************************************)

  fun take _ [] = []
    | take 0 _ = []
    | take n (x :: xs) = x :: take (n - 1) xs

  fun term_diag tm =
    Library.term_to_string tm
    handle _ => "<unprintable term>"

  fun thm_diag thm =
    Library.thm_to_string thm
    handle _ => "<unprintable theorem>"

  fun list_summary item_to_string items =
  let
    val total = List.length items
    val shown = take 3 items
    val body = String.concatWith ", " (List.map item_to_string shown)
    val more = if total > List.length shown then ", ..." else ""
  in
    "[" ^ body ^ more ^ "]"
  end

  fun term_set_summary label set =
    label ^ "=" ^ Int.toString (HOLset.numItems set) ^ " " ^
    list_summary term_diag (HOLset.listItems set)

  fun state_summary (state : state) =
    String.concatWith "; " [
      term_set_summary "asserted_hyps" (#asserted_hyps state),
      term_set_summary "definition_hyps" (#definition_hyps state),
      term_set_summary "z3_vars" (#var_set state),
      "translation_definitions=" ^ Int.toString
        (List.length (#translation_definitions state)),
      "z3_version=" ^ #supplied_version state,
      "z3_dialect=" ^ #z3_version state
    ]

  fun proofterm_replay_handler (AND_ELIM _) = "and_elim"
    | proofterm_replay_handler (APPLY_DEF _) = "apply_def"
    | proofterm_replay_handler (ASSERTED _) = "asserted"
    | proofterm_replay_handler (COMMUTATIVITY _) = "commutativity"
    | proofterm_replay_handler (DEF_AXIOM _) = "def_axiom"
    | proofterm_replay_handler (ELIM_UNUSED _) = "elim_unused"
    | proofterm_replay_handler (HYPOTHESIS _) = "hypothesis"
    | proofterm_replay_handler (IFF_FALSE _) = "iff_false"
    | proofterm_replay_handler (IFF_TRUE _) = "iff_true"
    | proofterm_replay_handler (INTRO_DEF _) = "intro_def"
    | proofterm_replay_handler (LEMMA _) = "lemma"
    | proofterm_replay_handler (MONOTONICITY _) = "monotonicity"
    | proofterm_replay_handler (MP _) = "mp"
    | proofterm_replay_handler (MP_EQ _) = "mp_eq"
    | proofterm_replay_handler (NNF_NEG _) = "nnf_neg"
    | proofterm_replay_handler (NNF_POS _) = "nnf_pos"
    | proofterm_replay_handler (NOT_OR_ELIM _) = "not_or_elim"
    | proofterm_replay_handler (PROOF_BIND _) = "proof_bind"
    | proofterm_replay_handler (QUANT_INST _) = "quant_inst"
    | proofterm_replay_handler (QUANT_INTRO _) = "quant_intro"
    | proofterm_replay_handler (REFL _) = "refl"
    | proofterm_replay_handler (REWRITE _) = "rewrite"
    | proofterm_replay_handler (SKOLEM _) = "skolem"
    | proofterm_replay_handler (SYMM _) = "symm"
    | proofterm_replay_handler (TH_LEMMA_ARITH _) = "th_lemma[arith]"
    | proofterm_replay_handler (TH_LEMMA_ARRAY _) = "th_lemma[array]"
    | proofterm_replay_handler (TH_LEMMA_BASIC _) = "th_lemma[basic]"
    | proofterm_replay_handler (TH_LEMMA_BV _) = "th_lemma[bv]"
    | proofterm_replay_handler (TH_LEMMA_DATATYPE _) = "th_lemma[datatype]"
    | proofterm_replay_handler (TH_LEMMA_SEQ _) = "th_lemma[seq]"
    | proofterm_replay_handler (TH_LEMMA_CHAR _) = "th_lemma[char]"
    | proofterm_replay_handler (TH_LEMMA_ADVANCED _) = "th_lemma[advanced]"
    | proofterm_replay_handler (TRANS _) = "trans"
    | proofterm_replay_handler (TRANS_STAR _) = "trans_star"
    | proofterm_replay_handler (TRUE_AXIOM _) = "true_axiom"
    | proofterm_replay_handler (UNIT_RESOLUTION _) = "unit_resolution"
    | proofterm_replay_handler (UNKNOWN_RULE (name, _, _)) = name
    | proofterm_replay_handler (ID id) = "@" ^ Int.toString id
    | proofterm_replay_handler (THEOREM _) = "<replayed theorem>"

  fun proofterm_rule (ID id) = "@" ^ Int.toString id
    | proofterm_rule (THEOREM _) = "<replayed theorem>"
    | proofterm_rule (TH_LEMMA_ARITH (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_ARRAY (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_BASIC (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_BV (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_DATATYPE (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_SEQ (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_CHAR (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (TH_LEMMA_ADVANCED (metadata, _, _)) =
        th_lemma_rule_name metadata
    | proofterm_rule (UNKNOWN_RULE (name, _, _)) = name
    | proofterm_rule pt =
        (case lookup_rule_by_handler (proofterm_replay_handler pt) of
          SOME rule => #name rule
        | NONE => proofterm_replay_handler pt)

  fun proofterm_concl (AND_ELIM (_, concl)) = SOME concl
    | proofterm_concl (APPLY_DEF (_, concl)) = SOME concl
    | proofterm_concl (ASSERTED concl) = SOME concl
    | proofterm_concl (COMMUTATIVITY concl) = SOME concl
    | proofterm_concl (DEF_AXIOM concl) = SOME concl
    | proofterm_concl (ELIM_UNUSED concl) = SOME concl
    | proofterm_concl (HYPOTHESIS concl) = SOME concl
    | proofterm_concl (IFF_FALSE (_, concl)) = SOME concl
    | proofterm_concl (IFF_TRUE (_, concl)) = SOME concl
    | proofterm_concl (INTRO_DEF concl) = SOME concl
    | proofterm_concl (LEMMA (_, concl)) = SOME concl
    | proofterm_concl (MONOTONICITY (_, concl)) = SOME concl
    | proofterm_concl (MP (_, _, concl)) = SOME concl
    | proofterm_concl (MP_EQ (_, _, concl)) = SOME concl
    | proofterm_concl (NNF_NEG (_, concl)) = SOME concl
    | proofterm_concl (NNF_POS (_, concl)) = SOME concl
    | proofterm_concl (NOT_OR_ELIM (_, concl)) = SOME concl
    | proofterm_concl (PROOF_BIND _) = NONE
    | proofterm_concl (QUANT_INST (_, concl)) = SOME concl
    | proofterm_concl (QUANT_INTRO (_, concl)) = SOME concl
    | proofterm_concl (REFL concl) = SOME concl
    | proofterm_concl (REWRITE concl) = SOME concl
    | proofterm_concl (SKOLEM concl) = SOME concl
    | proofterm_concl (SYMM (_, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_ARITH (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_ARRAY (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_BASIC (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_BV (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_DATATYPE (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_SEQ (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_CHAR (_, _, concl)) = SOME concl
    | proofterm_concl (TH_LEMMA_ADVANCED (_, _, concl)) = SOME concl
    | proofterm_concl (TRANS (_, _, concl)) = SOME concl
    | proofterm_concl (TRANS_STAR (_, concl)) = SOME concl
    | proofterm_concl (TRUE_AXIOM concl) = SOME concl
    | proofterm_concl (UNIT_RESOLUTION (_, concl)) = SOME concl
    | proofterm_concl (UNKNOWN_RULE (_, _, concl)) = SOME concl
    | proofterm_concl (ID _) = NONE
    | proofterm_concl (THEOREM thm) = SOME (Thm.concl thm)

  fun proofterm_ref (ID id) = "ID " ^ Int.toString id
    | proofterm_ref (THEOREM thm) = "THEOREM(" ^ term_diag (Thm.concl thm) ^ ")"
    | proofterm_ref pt =
        case proofterm_concl pt of
          SOME concl => proofterm_rule pt ^ "(" ^ term_diag concl ^ ")"
        | NONE => proofterm_rule pt

  fun rule_application name pts concl =
    name ^ "(premises=" ^ list_summary proofterm_ref pts ^
    ", conclusion=" ^ term_diag concl ^ ")"

  fun hol_err_diag holerr =
    Feedback.top_structure_of holerr ^ "." ^
    Feedback.top_function_of holerr ^ ": " ^
    Feedback.message_of holerr
    handle Feedback.HOL_ERR _ => Feedback.message_of holerr

  fun raise_replay_error function state name pts concl thms holerr =
    raise ERR function
      ("Z3 proof replay failure\n" ^
       "proof rule: " ^ name ^ "\n" ^
       "local proof subterm: " ^ rule_application name pts concl ^ "\n" ^
       "parsed HOL conclusion: " ^ term_diag concl ^ "\n" ^
       "replay state: " ^ state_summary state ^ "\n" ^
       "premise HOL theorems: " ^ list_summary thm_diag thms ^ "\n" ^
       "underlying HOL_ERR: " ^ hol_err_diag holerr)

  fun raise_final_error stage state thm holerr =
    raise ERR "check_proof"
      ("Z3 proof replay finalization failure\n" ^
       "stage: " ^ stage ^ "\n" ^
       "replay state: " ^ state_summary state ^ "\n" ^
       "local theorem: " ^ thm_diag thm ^ "\n" ^
       "underlying HOL_ERR: " ^ hol_err_diag holerr)

  (* We use a depth-first post-order traversal of the proof, checking
     each premise of a proofterm (i.e., deriving the corresponding
     theorem) before checking the proofterm's inference itself.
     Proofterms that have proof IDs then cause the proof to be updated
     (at this ID) immediately after they have been checked, so that
     future uses of the same proof ID merely require a lookup in the
     proof (rather than a new derivation of the theorem).  To achieve
     a tail-recursive implementation, we use continuation-passing
     style. *)

  fun check_thm (name, thm, concl) =
    if Thm.concl thm !~ concl then
      raise ERR "check_thm" (name ^ ": conclusion is " ^ Library.term_to_string
        (Thm.concl thm) ^ ", expected: " ^ Library.term_to_string concl)
    else if Library.trace() > 2 then
      Feedback.HOL_MESG
        ("HolSmtLib: " ^ name ^ " proved: " ^ Library.thm_to_string thm)
    else ()

  (* Some certificates use a goal fact without printing a proof premise
     for it. Substitution and the context proof retain their hypotheses. *)
  fun prove_from_assertions prove_closed (state : state) target =
    let
      val assertions = HOLset.union (#asserted_hyps state,
                                    #allowed_asserted_hyps state)
      val premises = Susp.delay (fn () => List.concat (List.map
        (SmtSeqEquations.conjunctive_facts o Thm.ASSUME)
        (HOLset.listItems assertions)))
      fun contextual () = profile "step(assertions)"
        (SmtStepProve.prove (Susp.force premises)) target
      val (definitions, normalized) =
        checked_definition_normalization (#var_set state)
          (definitions_of state (replay_free_variables target)) target
        handle Feedback.HOL_ERR _ => (Thm.REFL target, target)
      val indices = [Susp.force (#asserted_equations state),
                     Susp.force (#allowed_equations state)]
      val substitution = Thm.TRANS definitions
        (indexed_assertion_conv Forward indices normalized)
      val residue = boolSyntax.rhs (Thm.concl substitution)
      fun substituted () = Thm.EQ_MP (Thm.SYM substitution)
        (prove_closed "step(assertion-substitution)" residue)
    in
      if SmtReplayCanon.equality_operands_alpha_equal
           (Thm.concl substitution) then contextual ()
      else SmtResource.or_else substituted contextual
    end

  fun finish_with_assertions prove_closed name state target =
    SmtResource.or_else
      (fn () => prove_closed name target)
      (fn () => prove_from_assertions prove_closed state target)

  fun z3_rewrite_step (state, target) =
    let
      val closed_step = Susp.delay new_closed_step_prover
      fun prove_closed name target =
        Susp.force closed_step name target
      val counterexample = Susp.delay (fn () =>
        SmtFpProve.refutes_word_rewrite
          (fn () => packed_facts state) target)
      (* The word rung can refute the exact rewrite while later native
         methods can still introduce definitions. Remember the result
         for the final generic proof, which has no premises. *)
      val bv_refuted = ref false
      fun remember_refutation evaluation =
        if null (Thm.hyp evaluation) then
          (Library.check_oracle_tags "Z3_ProofReplay" "word rewrite"
            evaluation;
           bv_refuted := true)
          handle Feedback.HOL_ERR _ => ()
        else ()
      fun refuted () = !bv_refuted orelse Susp.force counterexample
    in
      z3_rewrite_entry prove_closed (refuted, remember_refutation)
        (state, target)
      handle failure as Feedback.HOL_ERR _ =>
        ((state,
          if refuted () then prove_from_assertions prove_closed state target
          else finish_with_assertions prove_closed "rewrite(step)"
                 state target)
         handle Feedback.HOL_ERR _ => raise failure)
    end

  (* Keep the rule's diagnostic if the shared step prover also declines. *)
  fun z3_th_lemma_step handler (args as (state, premises, target)) =
    handler args
    handle failure as Feedback.HOL_ERR _ =>
      ((state, profile "th_lemma(step)" (SmtStepProve.prove premises) target)
       handle Feedback.HOL_ERR _ => raise failure)

  fun z3_array_th_lemma_step (args as (state, premises, _)) =
    z3_th_lemma_array args
    handle failure as Feedback.HOL_ERR _ =>
      (let
         val target = th_lemma_target args
         val theorem =
           finish_with_assertions prove_closed_step "th_lemma(step)"
             state target
       in (state, Drule.LIST_MP premises theorem) end
       handle Feedback.HOL_ERR _ => raise failure)

  fun z3_datatype_th_lemma_step (args as (state, premises, target)) =
    SmtDatatypeProve.with_metis_retry
      (fn remember => z3_th_lemma_datatype remember args)
      (SmtResource.budget_rung (fn () =>
        (state, profile "th_lemma(step)" (SmtStepProve.prove premises) target)))

  fun zero_prems (state : state, proof : proof)
      (name : string)
      (z3_rule_fn : state * Term.term -> state * Thm.thm)
      (concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      : (state * proof) * Thm.thm =
  let
    val (state, thm) = replay_rule name z3_rule_fn (state, concl)
      handle Feedback.HOL_ERR holerr =>
        raise_replay_error name state name [] concl [] holerr
    val _ = profile_step "check_thm" check_thm (name, thm, concl)
      handle Feedback.HOL_ERR holerr =>
        raise_replay_error "check_thm" state name [] concl [thm] holerr
  in
    continuation ((state, proof), thm)
  end

  fun one_arg_zero_prems (state : state, proof : proof)
      (name : string)
      (z3_rule_fn : state * 'a * Term.term -> state * Thm.thm)
      (arg : 'a, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      : (state * proof) * Thm.thm =
  let
    val (state, thm) = replay_rule name z3_rule_fn (state, arg, concl)
      handle Feedback.HOL_ERR holerr =>
        raise_replay_error name state name [] concl [] holerr
    val _ = profile_step "check_thm" check_thm (name, thm, concl)
      handle Feedback.HOL_ERR holerr =>
        raise_replay_error "check_thm" state name [] concl [thm] holerr
  in
    continuation ((state, proof), thm)
  end

  fun one_prem (state_proof : state * proof)
      (name : string)
      (z3_rule_fn : state * Thm.thm * Term.term -> state * Thm.thm)
      (pt : proofterm, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      : (state * proof) * Thm.thm =
    thm_of_proofterm (state_proof, pt) (continuation o
      (fn ((state, proof), thm) =>
        let
          val (state, thm) = replay_rule name z3_rule_fn (state, thm, concl)
            handle Feedback.HOL_ERR holerr =>
              raise_replay_error name state name [pt] concl [thm] holerr
          val _ = profile_step "check_thm" check_thm (name, thm, concl)
            handle Feedback.HOL_ERR holerr =>
              raise_replay_error "check_thm" state name [pt] concl [thm] holerr
        in
          ((state, proof), thm)
        end))

  and quant_intro_prem (state_proof : state * proof)
      (name : string)
      (z3_rule_fn : state * Term.term list * Thm.thm * Term.term ->
        state * Thm.thm)
      (pt : proofterm, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      : (state * proof) * Thm.thm =
    let
      val (vars, body) =
        case pt of
          PROOF_BIND ([], _) =>
            quant_intro_annotation_mismatch "annotation is empty"
        | PROOF_BIND pair => pair
        | _ => quant_intro_annotation_mismatch
            "premise is not an immediate proof-bind annotation"
    in
      thm_of_proofterm (state_proof, body) (continuation o
        (fn ((state, proof), thm) =>
          let
            val (state, thm) = replay_rule name z3_rule_fn
              (state, vars, thm, concl)
              handle Feedback.HOL_ERR holerr =>
                raise_replay_error name state name [pt] concl [thm] holerr
            val _ = profile_step "check_thm" check_thm (name, thm, concl)
              handle Feedback.HOL_ERR holerr =>
                raise_replay_error "check_thm" state name [pt] concl
                  [thm] holerr
          in
            ((state, proof), thm)
          end))
    end

  and two_prems (state_proof : state * proof)
      (name : string)
      (z3_rule_fn : state * Thm.thm * Thm.thm * Term.term -> state * Thm.thm)
      (pt1 : proofterm, pt2 : proofterm, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      : (state * proof) * Thm.thm =
    thm_of_proofterm (state_proof, pt1) (continuation o
      (fn (state_proof, thm1) =>
        thm_of_proofterm (state_proof, pt2) (fn ((state, proof), thm2) =>
          let
            val (state, thm) = replay_rule name z3_rule_fn
              (state, thm1, thm2, concl)
                handle Feedback.HOL_ERR holerr =>
                  raise_replay_error name state name [pt1, pt2] concl
                    [thm1, thm2] holerr
            val _ = profile_step "check_thm" check_thm (name, thm, concl)
              handle Feedback.HOL_ERR holerr =>
                raise_replay_error "check_thm" state name [pt1, pt2] concl
                  [thm1, thm2, thm] holerr
          in
            ((state, proof), thm)
          end)))

  and list_prems (state : state, proof : proof)
      (name : string)
      (z3_rule_fn : state * Thm.thm list * Term.term -> state * Thm.thm)
      ([] : proofterm list, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      (acc : Thm.thm list)
      : (state * proof) * Thm.thm =
    let
      val acc = List.rev acc
      val (state, thm) = replay_rule name z3_rule_fn (state, acc, concl)
        handle Feedback.HOL_ERR holerr =>
          raise_replay_error name state name [] concl acc holerr
      val _ = profile_step "check_thm" check_thm (name, thm, concl)
        handle Feedback.HOL_ERR holerr =>
          raise_replay_error "check_thm" state name [] concl (thm :: acc) holerr
    in
      continuation ((state, proof), thm)
    end
    | list_prems (state_proof : state * proof)
      (name : string)
      (z3_rule_fn : state * Thm.thm list * Term.term -> state * Thm.thm)
      (pt :: pts : proofterm list, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      (acc : Thm.thm list)
      : (state * proof) * Thm.thm =
    thm_of_proofterm (state_proof, pt)
      (fn (state_proof, thm) =>
        list_prems state_proof name z3_rule_fn (pts, concl) continuation
          (thm :: acc))

  and list_bound_prems (state : state, proof : proof)
      (name : string)
      (z3_rule_fn : state * (Term.term list * Thm.thm) list * Term.term ->
        state * Thm.thm)
      ([] : proofterm list, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      (acc : (Term.term list * Thm.thm) list)
      : (state * proof) * Thm.thm =
    let
      val acc = List.rev acc
      val thms = List.map Lib.snd acc
      val (state, thm) = replay_rule name z3_rule_fn (state, acc, concl)
        handle Feedback.HOL_ERR holerr =>
          raise_replay_error name state name [] concl thms holerr
      val _ = profile_step "check_thm" check_thm (name, thm, concl)
        handle Feedback.HOL_ERR holerr =>
          raise_replay_error "check_thm" state name [] concl
            (thm :: thms) holerr
    in
      continuation ((state, proof), thm)
    end
    | list_bound_prems (state_proof : state * proof)
      (name : string)
      (z3_rule_fn : state * (Term.term list * Thm.thm) list * Term.term ->
        state * Thm.thm)
      (pt :: pts : proofterm list, concl : Term.term)
      (continuation : (state * proof) * Thm.thm -> (state * proof) * Thm.thm)
      (acc : (Term.term list * Thm.thm) list)
      : (state * proof) * Thm.thm =
    let
      val (vars, body) =
        case pt of
          PROOF_BIND pair => pair
        | _ => ([], pt)
    in
      thm_of_proofterm (state_proof, body) (fn (state_proof, thm) =>
        list_bound_prems state_proof name z3_rule_fn (pts, concl)
          continuation ((vars, thm) :: acc))
    end

  and thm_of_proofterm (state_proof, AND_ELIM x) continuation =
        one_prem state_proof "and_elim" z3_and_elim x continuation
    | thm_of_proofterm (state_proof, APPLY_DEF x) continuation =
        one_prem state_proof "apply_def" z3_apply_def x continuation
    | thm_of_proofterm (state_proof, ASSERTED x) continuation =
        zero_prems state_proof "asserted" z3_asserted x continuation
    | thm_of_proofterm (state_proof, COMMUTATIVITY x) continuation =
        zero_prems state_proof "commutativity" z3_commutativity x continuation
    | thm_of_proofterm (state_proof, DEF_AXIOM x) continuation =
        zero_prems state_proof "def_axiom" z3_def_axiom x continuation
    | thm_of_proofterm (state_proof, ELIM_UNUSED x) continuation =
        zero_prems state_proof "elim_unused" z3_elim_unused x continuation
    | thm_of_proofterm (state_proof, HYPOTHESIS x) continuation =
        zero_prems state_proof "hypothesis" z3_hypothesis x continuation
    | thm_of_proofterm (state_proof, IFF_FALSE x) continuation =
        one_prem state_proof "iff_false" z3_iff_false x continuation
    | thm_of_proofterm (state_proof, IFF_TRUE x) continuation =
        one_prem state_proof "iff_true" z3_iff_true x continuation
    | thm_of_proofterm (state_proof, INTRO_DEF x) continuation =
        zero_prems state_proof "intro_def" z3_intro_def x continuation
    | thm_of_proofterm (state_proof, LEMMA x) continuation =
        one_prem state_proof "lemma" z3_lemma x continuation
    | thm_of_proofterm (state_proof, MONOTONICITY x) continuation =
        list_prems state_proof "monotonicity" z3_monotonicity x continuation []
    | thm_of_proofterm (state_proof, MP x) continuation =
        two_prems state_proof "mp" z3_mp x continuation
    | thm_of_proofterm (state_proof, MP_EQ x) continuation =
        two_prems state_proof "mp~" z3_mp_eq x continuation
    | thm_of_proofterm (state_proof, NNF_NEG x) continuation =
        list_bound_prems state_proof "nnf_neg" z3_nnf_neg_bound x
          continuation []
    | thm_of_proofterm (state_proof, NNF_POS x) continuation =
        list_bound_prems state_proof "nnf_pos" z3_nnf_pos_bound x
          continuation []
    | thm_of_proofterm (state_proof, NOT_OR_ELIM x) continuation =
        one_prem state_proof "not_or_elim" z3_not_or_elim x continuation
    | thm_of_proofterm (state_proof, PROOF_BIND (_, body)) continuation =
        (* proof-bind is a binder annotation rather than a logical rule.  The
           consumers that need the preserved variables (the NNF rules) destruct
           the annotation themselves; everywhere else — including an empty
           annotation — it erases to its body, which is the theorem the
           surrounding rule expects. *)
        thm_of_proofterm (state_proof, body) continuation
    | thm_of_proofterm (state_proof, QUANT_INST x) continuation =
        one_arg_zero_prems state_proof "quant_inst" z3_quant_inst x continuation
    | thm_of_proofterm (state_proof, QUANT_INTRO x) continuation =
        quant_intro_prem state_proof "quant_intro" z3_quant_intro x
          continuation
    | thm_of_proofterm (state_proof, REFL x) continuation =
        zero_prems state_proof "refl" z3_refl x continuation
    | thm_of_proofterm (state_proof, REWRITE x) continuation =
        zero_prems state_proof "rewrite" z3_rewrite_step x continuation
    | thm_of_proofterm (state_proof, SKOLEM x) continuation =
        zero_prems state_proof "skolem" z3_skolem x continuation
    | thm_of_proofterm (state_proof, SYMM x) continuation =
        one_prem state_proof "symm" z3_symm x continuation
    | thm_of_proofterm (state_proof, TH_LEMMA_ARITH (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step z3_th_lemma_arith) (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_ARRAY (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_array_th_lemma_step) (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_BASIC (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step z3_th_lemma_basic) (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_BV (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step z3_th_lemma_bv) (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_DATATYPE
        (metadata, pts, concl)) continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          z3_datatype_th_lemma_step (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_SEQ (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step (z3_th_lemma_seq metadata))
          (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_CHAR (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step (z3_th_lemma_char metadata))
          (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TH_LEMMA_ADVANCED (metadata, pts, concl))
        continuation =
        list_prems state_proof (th_lemma_rule_name metadata)
          (z3_th_lemma_step (z3_th_lemma_advanced metadata))
          (pts, concl) continuation []
    | thm_of_proofterm (state_proof, TRANS x) continuation =
        two_prems state_proof "trans" z3_trans x continuation
    | thm_of_proofterm (state_proof, TRANS_STAR x) continuation =
        list_prems state_proof "trans*" z3_trans_star x continuation []
    | thm_of_proofterm (state_proof, TRUE_AXIOM x) continuation =
        zero_prems state_proof "true_axiom" z3_true_axiom x continuation
    | thm_of_proofterm (state_proof, UNIT_RESOLUTION x) continuation =
        list_prems state_proof "unit_resolution" z3_unit_resolution x
          continuation []
    | thm_of_proofterm (state_proof, UNKNOWN_RULE (name, pts, concl))
        continuation =
        list_prems state_proof name
          (fn (state, thms, target) =>
            (state, SmtStepProve.prove thms target))
          (pts, concl) continuation []
    | thm_of_proofterm ((state, proof), ID id) continuation =
        (case Redblackmap.peek (proof_steps proof, id) of
          SOME (THEOREM thm) =>
            continuation ((state, proof), thm)
        | SOME pt =>
            let
              val rule = proofterm_rule_name pt
              fun cache_result ((state, proof), thm) =
                let
                  val _ =
                    if Library.trace () > 2 then
                      Feedback.HOL_MESG
                        ("HolSmtLib: updating proof at ID " ^
                         Int.toString id)
                    else ()
                  val proof = cache_proof_theorem proof (id, thm)
                  val _ =
                    trace_proof_step id rule "end"
                  val _ = replay_completed_steps () :=
                    !(replay_completed_steps ()) + 1
                  val _ =
                    if !(replay_completed_steps ()) mod 100 = 0 andalso
                       (case OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" of
                          SOME "1" => true
                        | SOME "full" => true
                        | _ => false) then
                      (Feedback.HOL_MESG
                        ("Z3 replay progress: completed=" ^
                         Int.toString (!(replay_completed_steps ())) ^
                         " id=" ^ Int.toString id ^
                         " rule=" ^ rule);
                       TextIO.flushOut TextIO.stdOut)
                    else ()
                in
                  ((state, proof), thm)
                end
              val _ = trace_proof_step id rule "start"
              val _ = if Library.trace () > 2 then
                  Feedback.HOL_MESG
                    ("HolSmtLib: replaying proof at ID " ^ Int.toString id)
                else ()
              val result =
                thm_of_proofterm ((state, proof), pt) cache_result
            in
              continuation result
            end
        | NONE =>
            raise ERR "thm_of_proofterm"
              ("proof has no proofterm for ID " ^ Int.toString id))
    | thm_of_proofterm (state_proof, THEOREM thm) continuation =
        continuation (state_proof, thm)

  (* Remove the definitions `defs` from the set of hypotheses in `thm`,
     returning the resulting theorem, i.e.:

     A u defs |- t
     -------------  remove_definitions (defs, var_set)
       A |- t

     Each definition in `defs` must be an equality with a variable from
     `var_set` on either side.  That variable must not be free in `t` nor in
     `A`; its stored equality orientation is preserved.

     There is a major complication: some definitions reference variables in
     other definitions and they may even be duplicated (with and without
     expansion), e.g.:

     z1 = x + 1
     z2 = x + 1 + 2
     z2 = z1 + 2
     z3 = 3 + y

     Furthermore, another major complication is that such nested definitions
     can easily cause exponential term blow-up in case all such definitions were
     to be fully expanded (e.g. by substituting each variable with one of its
     definitions), which might occur in a naive attempt at removing these
     definitions. Therefore, a more careful implementation is warranted.

     Resolve assignments on an owned syntax DAG, not on successive realized
     theorems. Duplicate definitions are simultaneous unification obligations;
     checked packed-word witnesses handle the exceptional anchored SCCs.
     Prepare every exact stored-orientation image before the single global
     INST. Ordinary acyclic assignments have no unfolded-size admission: the
     tricky shared chains above are small DAGs, not small expanded trees. *)

  fun prove_self_word_identity
      (definition, lhs, rhs, self_dependent, _) =
    SmtResource.or_else
      (fn () =>
        (if self_dependent andalso
            wordsSyntax.is_word_type (Term.type_of lhs) then
           SOME (profile
             "check_proof(remove_definitions:self-word-identity)"
             (fn definition =>
               if Term.is_var rhs andalso rhs ~~ lhs then
                 Thm.REFL lhs
               else
                 SmtWordProve.bv_resource_prove
                   "remove-definitions-self-word-identity"
                   (HOLFlags.with_bflags
                      [(blastLib.print_counterexamples, false)]
                      Library.replay_BBLAST_PROVE) definition) definition)
         else NONE))
      (fn () => NONE)

  fun with_definition_dependency var_set definition consume =
    let
      val (lhs, rhs) = Option.valOf
        (oriented_definition_parts var_set definition)
      val (stored_left, stored_right) = boolSyntax.dest_eq definition
      val name_on_left = Term.is_var stored_left andalso
        Term.term_eq stored_left lhs
      val () =
        if name_on_left orelse
           (Term.is_var stored_right andalso Term.term_eq stored_right lhs) then
          ()
        else
          raise ERR "with_definition_dependency"
            "oriented name is absent from stored definition"
      val dependencies = replay_free_variables rhs
      val entry = (definition, lhs, rhs,
        HOLset.member (dependencies, lhs), name_on_left)
    in
      consume (entry, dependencies)
    end

  local
    structure G = SmtReplayGraph
    structure R = SmtReplayResolve
  in
  fun remove_definitions (defs, var_set, thm): Thm.thm =
  let
    (* Historical unused definitions confer no assignment permission. *)
    val defs = HOLset.intersection (defs, Thm.hypset thm)
  in
    if HOLset.isEmpty defs then thm
    else let
      val originals = HOLset.listItems defs
      fun is_oriented definition = Option.isSome
        (oriented_definition_parts var_set definition)
      (* Keep the original optional whole-source EVAL contract here, not the
         recorded graph API's finite whole-operand admission. EVAL may discard
         a binder without opening it; speculative counting/opening would add
         a new refusal or unfolded traversal. No constructed graph is supplied
         to this compatibility shortcut. A miss remains an ordinary Hyp. *)
      fun prove_ground source =
        let
          val evaluated = bossLib.EVAL source
          val (left, right) = boolSyntax.dest_eq (Thm.concl evaluated)
          val (tags, _) = Tag.dest_tag (Thm.tag evaluated)
        in if Term.same_const right boolSyntax.T andalso
            List.null (Thm.hyp evaluated) andalso
            List.null (Tag.axioms_of (Thm.tag evaluated)) andalso
            List.all (fn tag => tag = "DISK_THM") tags then
            let
              val proof = Drule.EQT_ELIM evaluated
              (* EVAL normally retains its exact original left endpoint.
                 Do not compare that entire shared Source through a freshly
                 allocated equality wrapper just to prove reflexivity. *)
              val exact = if Portable.pointer_eq (left, source) then proof
                else Thm.EQ_MP (Thm.ALPHA left source) proof
            in SOME (source, exact) end
          else NONE end
        handle Conv.UNCHANGED => NONE
             | Feedback.HOL_ERR _ => NONE
      val (originals, ground_sources) = List.partition is_oriented originals
      val ground_laws = List.mapPartial prove_ground ground_sources
      (* Preserve the checked self-word route, including its profile,
         before general simultaneous unification. *)
      fun identity (definition, (entries, laws)) =
        with_definition_dependency var_set definition
          (fn (entry, _) => case prove_self_word_identity entry of
              SOME proof => (entries, (definition, proof) :: laws)
            | NONE => (entry :: entries, laws))
      val (entries, identities) = List.foldl identity ([], []) originals
      val active = HOLset.addList (Term.empty_tmset,
        List.map (fn (definition, _, _, _, _) => definition) entries)
      val graph = G.new ()
      val base = G.root_scope graph
      val variables = HOLset.listItems var_set
      val allocated = List.map (G.variable graph base G.SolverFlexible)
        variables
      val scope = G.new_scope graph base (ListPair.zip (variables, allocated))
      (* This is the legacy uncapped application-DAG import contract, NOT a
         bound on the expanded images of ordinary acyclic definitions. *)
      val dag_limit = Option.valOf Int.maxInt
      val imported = List.map G.execute_import
        (G.plan_imports graph scope dag_limit originals)
      (* Remaining binders must have known dependencies. Retain the old
         bounded binder admission; do not treat an opaque binder as closed. *)
      val binder_limit =
        SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val opened = ref (Redblackmap.mkDict Int.compare)
      fun open_node node =
        case Redblackmap.peek (!opened, G.node_id node) of
          SOME saved => saved
        | NONE => let
            val saved = case G.view graph node of
                G.Application (left, right) =>
                  G.application graph scope (open_node left, open_node right)
              | G.OpaqueRetained =>
                  let
                    val term = G.representative graph node
                    val _ = ignore (SmtResource.term_children term)
                  in
                    #node (G.admit_binder graph scope binder_limit term)
                  end
              | _ => node
            val () = opened := Redblackmap.insert
              (!opened, G.node_id node, saved)
          in saved end
      val sources = List.map (open_node o #node) imported
      val needed = List.mapPartial (fn (original, node) =>
        if HOLset.member (active, original) then SOME node else NONE)
        (ListPair.zip (originals, sources))
      val needed_ids = Redblackset.addList (Redblackset.empty Int.compare,
        List.map G.node_id needed)
      (* Only definition operands enter discovery/admission. Compatibility
         applies the one final substitution to the ordinary theorem below;
         unrelated retained binders gain no new opening quota. The public
         remove_hyps/goal checks retain their original authority. *)
      val roots = sources @ allocated
      fun exact node proof = Thm.EQ_MP
        (Thm.ALPHA (Thm.concl proof) (G.representative graph node)) proof
      val identity_table = List.foldl (fn ((term, proof), table) =>
        Redblackmap.insert (table, term, proof))
        (Redblackmap.mkDict Term.compare) identities
      val identity_laws = List.mapPartial (fn (original, node) =>
        Option.map (fn proof => (node, exact node proof))
          (Redblackmap.peek (identity_table, original)))
        (ListPair.zip (originals, sources))
      val laws = identity_laws
      val environment = SmtReplayDefinitionEnvironment.prepare graph
        {scope = scope, allocated = allocated, sources = sources,
         needed = needed, roots = roots}
      val admission = {metric = G.RawNodes,
        limit = binder_limit,
        check_type = fn _ => ()}
      val projection_budget = Z3_DefinitionProjection.operand_budget
      val large_original = List.exists (fn node =>
        case G.unfolded_nodes graph G.RawNodes projection_budget node of
          SOME size => size > projection_budget | NONE => false) sources
      val resolve =
        let open SmtReplayDefinitionEnvironment
        in
          if large_original
          then resolve_needed_checked_variables_retaining_binders
          else resolve_needed_checked_variables
        end
      val checked = resolve environment
        {preserved = [], laws = laws, admission = admission}
      val laws = laws @ #reflexive_sources checked
      fun cycle_error selection =
        let
          val (count, names, self) = case selection of
              SmtReplayDefinitionEnvironment.Unresolved
                {definitions, variables, direct_self} =>
                (definitions, variables, direct_self)
            | _ => let
                val names = HOLset.addList (Term.empty_tmset,
                  List.map (fn (_, name, _, _, _) => name) entries)
                val self = HOLset.addList (Term.empty_tmset,
                  List.mapPartial (fn (_, name, _, dependent, _) =>
                    if dependent then SOME name else NONE) entries)
              in (List.length entries, HOLset.numItems names,
                  HOLset.numItems self) end
        in raise ERR "remove_definitions"
          ("no unreferenced variables; definition_count=" ^
           Int.toString count ^ "; defined_variable_count=" ^
           Int.toString names ^ "; direct_self_candidate_count=" ^
           Int.toString self) end
      fun unification_error () = raise ERR "remove_definitions"
        "compact definition unification declined"
      fun resolution_error () = raise ERR "remove_definitions"
        "compact definition resolution requires binder/scope admission"
      fun packed () =
        let
          val request = {scope = scope, allocated = allocated,
            sources = sources, needed = needed, roots = roots,
            preserved = [], laws = laws, admission = admission}
          val (outcome, refusal) =
            SmtReplayPackedSCC.resolve_replay graph request
        in case outcome of
            SmtReplayPackedSCC.Resolved {resolution, images, ...} =>
              (resolution, images, refusal)
          | SmtReplayPackedSCC.RequiresWitness selection =>
              cycle_error selection
          | SmtReplayPackedSCC.UnificationRefused _ => unification_error ()
          | SmtReplayPackedSCC.ResolutionRefused _ => resolution_error ()
        end
      val (resolution, images, refusal) = case #outcome checked of
          SmtReplayDefinitionEnvironment.Resolved resolution =>
            (resolution, [], NONE)
        | SmtReplayDefinitionEnvironment.RequiresWitness
            (selection as SmtReplayDefinitionEnvironment.Unresolved _) =>
            cycle_error selection
        | SmtReplayDefinitionEnvironment.RequiresWitness _ => packed ()
        (* The old unifier-first leaf route could also request a checked
           packed family with fresh per-bit definitions. No exception is
           swallowed to obtain that fallback. *)
        | SmtReplayDefinitionEnvironment.UnificationRefused _ => packed ()
        | SmtReplayDefinitionEnvironment.ResolutionRefused _ =>
            resolution_error ()
      fun finalize () =
      let
        (* An unchanged imported residue already has an authentic original
           spelling. Reuse it in native images rather than cloning its DAG and
           forcing PROVE_HYP to compare two unfolded trees. This chooses syntax
           only; every discharge still has its own checked theorem below. *)
        val native_images = ref (if not large_original then
            Redblackmap.mkDict Int.compare
          else let
            val original_vector = Vector.fromList originals
          in List.foldl
            (fn (row : SmtReplayDefinitionEnvironment.definition, table) =>
              if R.node resolution (#residue row) <> #residue row then table
              else let
                val (left, right) = boolSyntax.dest_eq
                  (Vector.sub (original_vector, #occurrence row))
                val term = if #name_on_left row then right else left
              in Redblackmap.insert (table, G.node_id (#residue row), term) end)
              (Redblackmap.mkDict Int.compare)
              (SmtReplayDefinitionEnvironment.definitions environment)
          end)
        fun native node =
          if not large_original then G.representative graph node
          else case Redblackmap.peek (!native_images, G.node_id node) of
            SOME term => term
          | NONE => let
              val term = case G.view graph node of
                  G.Application (left, right) =>
                    Term.mk_comb (native left, native right)
                | _ => G.representative graph node
              val () = native_images := Redblackmap.insert
                (!native_images, G.node_id node, term)
            in term end
        fun native_exact node proof =
          let
            val target = native node
            fun alpha () =
              if Portable.pointer_eq (Thm.concl proof, target) then proof
              else Thm.EQ_MP (Thm.ALPHA (Thm.concl proof) target) proof
          in
            case refusal of
                NONE => alpha ()
              | SOME _ =>
                  (* Both occurrences can contain the shared actual word. *)
                  (SmtSkeletonProve.exact_conclusion target proof
                   handle Feedback.HOL_ERR _ => alpha ())
          end
        val substitutions = List.mapPartial (fn (variable, node) =>
          let val resolved = R.node resolution node
          in if resolved = node then NONE
             else SOME (variable |-> native resolved) end)
          (ListPair.zip (variables, allocated))
        val image_table = List.foldl (fn ((index, proof), table) =>
          Redblackmap.insert (table, index, proof))
          (Redblackmap.mkDict Int.compare) images
        val law_table = List.foldl (fn ((node, proof), table) =>
          Redblackmap.insert (table, G.node_id node, proof))
          (Redblackmap.mkDict Int.compare) laws
        fun witness (index, source) =
          let
            val current = R.node resolution source
            fun reflexivity () =
              let
                val target = native current
                val (left, right) = boolSyntax.dest_eq target
                val () = if Term.term_eq left right then () else
                  raise ERR "remove_definitions"
                    "resolved stored assignment is not reflexive"
              in native_exact current (Thm.REFL left) end
          in case Redblackmap.peek (image_table, index) of
              SOME proof => SOME (native_exact current proof)
            | NONE => case Redblackmap.peek (law_table, G.node_id source) of
                SOME proof => SOME (native_exact current
                  (Thm.INST substitutions proof))
              | NONE => if Redblackset.member (needed_ids, G.node_id source)
                  then SOME (reflexivity ()) else NONE
          end
        (* No realized-theorem elimination loop: even closed-law and packed
           images are prepared before this one traversal of the input theorem. *)
        val witnessed = List.mapPartial (fn (index, (original, source)) =>
          Option.map (fn proof => (original, source, proof))
            (witness (index, source)))
          (ListPair.zip (List.tabulate (List.length sources, Lib.I),
            ListPair.zip (originals, sources)))
        val hyp_thms = List.map #3 witnessed
        (* Remove checked ground Sources before substitution, not by opening
           or instantiating their discarded bodies. PROVE_HYP retains the exact
           input Goal and every other Hyp/tag; there is still only one INST. *)
        val discharged_thm = List.foldl
          (fn ((_, proof), result) => Drule.PROVE_HYP proof result)
          thm ground_laws
        (* Small isolated components can be closed by bounded existential
           projection, after removing the large independent definitions. This
           keeps their irrelevant bindings out of the native input traversal.
           Ineligible shapes use the unchanged one-shot path, never a refusal.
           Both paths instantiate the input at most once. *)
        val projection = if not large_original then NONE else
          let
            val retained = HOLset.listItems (HOLset.difference
              (Thm.hypset discharged_thm,
               HOLset.addList (Term.empty_tmset, originals)))
          in Z3_DefinitionProjection.prepare
            {assignments = substitutions, definitions = List.map
               (fn (original, source, proof) =>
                 {source = original, proof = proof,
                  free = List.map (G.representative graph)
                    (Option.valOf (G.free_variable_nodes graph source))})
               witnessed,
             retained = retained, conclusion = Thm.concl discharged_thm}
          end
        val (substitution, proofs) = case projection of NONE =>
            (substitutions, hyp_thms)
          | SOME plan => (Z3_DefinitionProjection.substitutions plan,
              Z3_DefinitionProjection.early_witnesses plan)
        val result = Thm.INST substitution discharged_thm
        val result = List.foldl
          (fn (proof, result) => Drule.PROVE_HYP proof result) result proofs
      in
        case projection of NONE => result
          | SOME plan => Z3_DefinitionProjection.finish plan result
      end
    in
      case refusal of
          NONE => finalize ()
        | SOME original =>
            (finalize () handle Feedback.HOL_ERR _ => raise original)
    end
  end
  end

  (* Finalization may reconcile only beta/eta spelling differences with an
     original assumption.  Semantic proof obligations belong to their proof
     nodes; accepting them here would silently rescue an incomplete replay
     rule. *)
  fun remove_hyps expected expected_set thm : Thm.thm =
  let
    val bad_hyps = HOLset.difference (Thm.hypset thm, expected_set)
    fun changed conversion term =
      (conversion term, true) handle Conv.UNCHANGED => (Thm.REFL term, false)
    fun canonical_normalization term =
      let
        val (beta, used_beta) = changed
          (Conv.TOP_DEPTH_CONV Thm.BETA_CONV) term
        val beta_term = boolSyntax.rhs (Thm.concl beta)
        val (eta, used_eta) = changed
          (Conv.TOP_DEPTH_CONV Drule.ETA_CONV) beta_term
      in
        {theorem = Thm.TRANS beta eta,
         used_beta = used_beta,
         used_eta = used_eta}
      end
    fun remove_hyp normalized_expected (hyp, theorem) =
      let
        val hyp_result = canonical_normalization hyp
        val hyp_normalization = #theorem hyp_result
        fun unsupported () =
          raise ERR "remove_hyps"
            (unsupported_hyp_removal_diagnostic ^
             ": stage=hyp_removal; policy=beta-eta-canonical-lookup; " ^
             "extra hypothesis=" ^ Library.term_to_string hyp)
        fun lookup expected =
          case Redblackmap.peek (expected,
              boolSyntax.rhs (Thm.concl hyp_normalization)) of
            NONE => unsupported ()
          | SOME (result, normalized_assumption) =>
              let
                val used_beta = #used_beta hyp_result orelse
                  #used_beta result
                val used_eta = #used_eta hyp_result orelse #used_eta result
                fun record label th = profile label (fn () => th) ()
              in
                case SmtReplayCanon.transport_hypothesis
                       hyp_normalization normalized_assumption of
                  NONE => unsupported ()
                | SOME th =>
                    if used_eta andalso not used_beta then
                      record "check_proof(hyp_removal:eta-only-lookup)" th
                    else if used_beta then
                      record "check_proof(hyp_removal:beta-lookup)" th
                    else
                      record "check_proof(hyp_removal:exact-lookup)" th
              end
        val hyp_theorem = profile
          "check_proof(hyp_removal:beta-eta-lookup)" lookup
          normalized_expected
      in
        Drule.PROVE_HYP hyp_theorem theorem
      end
  in
    if HOLset.isEmpty bad_hyps then thm
    else
      let
        fun index_assumption (assumption, indexed) =
          let
            val result = canonical_normalization assumption
            val normalized =
              Thm.EQ_MP (#theorem result) (Thm.ASSUME assumption)
            (* Keep the first source when canonical forms coincide. *)
            fun keep_first (prior, _) = prior
          in
            Redblackmap.insertWith keep_first
              (indexed, Thm.concl normalized, (result, normalized))
          end
        val normalized_expected = List.foldl index_assumption
          (Redblackmap.mkDict Term.compare) expected
      in
        HOLset.foldl (remove_hyp normalized_expected) thm bad_hyps
      end
  end

  (* A reflexive equality is independently derivable by the kernel, whatever
     spelling Z3 chose for its sides. *)
  fun is_reflexive_equality hyp =
    case Lib.total boolSyntax.dest_eq hyp of
      SOME (lhs, rhs) => Term.aconv lhs rhs
    | NONE => false

  fun remove_extra_hyps (asserted, thm) =
  let
    val extra_hyps = HOLset.difference (Thm.hypset thm, asserted)
    fun remove_hyp (hyp, thm) =
      if is_reflexive_equality hyp then
        Drule.PROVE_HYP (Thm.REFL (Lib.fst (boolSyntax.dest_eq hyp))) thm
      else
        thm
  in
    HOLset.foldl remove_hyp thm extra_hyps
  end
in
  val asserted_membership_diagnostic = asserted_membership_diagnostic
  val unsupported_rewrite_diagnostic = unsupported_rewrite_diagnostic
  val unsupported_hyp_removal_diagnostic =
    unsupported_hyp_removal_diagnostic
  val remove_definitions = remove_definitions
  val remove_extra_hyps = remove_extra_hyps

  (* Define the names of [link] that have no definition yet, unless it would
     give a defined name another one.  Replay can meet a fresh bit before the
     step that states what it stands for, so a link whose equation is not
     proved changes no state: the step keeps its ordinary replay path, and a
     later link can define the names.  Soundness comes from the final
     definition elimination. *)
  fun define_fresh_bits data (state : state) =
    if HOLset.isEmpty (#flexible_vars state) then state
    else
      let
        fun define_packed ({kind, definitions, equation, ...} : Fresh.link,
                           state : state) =
          if kind <> Fresh.PackedFloat then state
          else
            case definitions of
              [definition] =>
                let val word = boolSyntax.lhs definition in
                  if not (HOLset.member (#flexible_vars state, word)) then
                    state
                  else
                    let
                      val state' = state_define state [definition]
                      val fact = packed_field state' word
                      val theorem =
                        SmtFpProve.packed_link_prove [fact] equation
                    in state_cache_thm state' theorem end
                    handle Feedback.HOL_ERR _ => state
                end
            | _ => state
        val links = Fresh.stated data
        val state = List.foldl define_packed state links
      in List.foldl define_stated_bits state links end

  fun new_replay_state_using datatype_services
      allowed_asserted_hyps definitions proof data named : state = {
    datatype_services = datatype_services,
    allowed_asserted_hyps = allowed_asserted_hyps,
    assertion_projections = ref [],
    asserted_hyps = Term.empty_tmset,
    asserted_equations = Susp.delay (fn () => Termtab.empty),
    allowed_equations = Susp.delay (fn () =>
      HOLset.foldl (fn (assertion, index) => index_assertion assertion index)
        Termtab.empty allowed_asserted_hyps),
    definition_hyps = Term.empty_tmset,
    definitions_by_lhs = Redblackmap.mkDict Term.compare,
    definition_occurrences_rev = NONE,
    flexible_vars = proof_vars proof,
    thm_cache = Net.empty,
    large_thm_cache = [],
    var_set = proof_vars proof,
    fresh_data = data,
    packed_words = Redblackmap.mkDict Term.compare,
    fresh_bits = Term.empty_tmset,
    named_definitions = named,
    boolean_aliases =
      Susp.delay (fn () => Z3_FreshDefinitions.boolean_aliases data),
    proposed_bits = ref (Unsearched data),
    proposed_bit_checks = new_bit_checks (),
    listed_bit_schemas = SmtListedBits.new_schemas (),
    word_dividers = SmtWordDivider.new_cache (),
    translation_definitions = definitions,
    skeleton_context = SmtSkeletonDispatch.new_context SmtArithProve.prove,
    word_context = SmtWordGraph.new_context (),
    frontier_context = SmtSkeletonProve.new_sat_context (),
    def_skeleton_context = ref NONE,
    fp_context = new_fp_context (),
    string_index_cache = SmtStringProve.new_contextual_index_cache (),
    z3_version = proof_version proof,
    supplied_version = supplied_version proof
  }

  fun initial_replay_state_using services allowed definitions proof =
    let
      val data = Z3_FreshDefinitions.prepare proof
      val (named, equations) = Z3_FreshDefinitions.named data
      val equations = equations @ Z3_FreshDefinitions.sequence_definitions data
      val state = new_replay_state_using services allowed definitions proof
        data named
    in
      define_fresh_bits data
        (if List.null equations then state else state_define state equations)
    end

  fun initial_replay_state allowed definitions proof =
    initial_replay_state_using (SmtDatatypeProve.native_datatype_services ())
      allowed definitions proof


  (* returns a theorem that concludes ``F``, with its hypotheses (a
     subset of) those asserted in the proof *)
  fun check_proof_impl definitions (asl, g, proof) : Thm.thm =
  let
    val _ = replay_completed_steps () := 0
    val _ = if Library.trace () > 1 then
        Feedback.HOL_MESG "HolSmtLib: checking Z3 proof"
      else ()

    (* initial state *)
    val expected = boolSyntax.mk_neg g :: asl
    val allowed_asserted_hyps = HOLset.addList (Term.empty_tmset, expected)
    val state = SmtReplayArithmetic.with_admission_errors (fn () =>
      initial_replay_state allowed_asserted_hyps definitions proof)

    (* ID 0 denotes the proof's root node *)
    val ((state, _), thm) = SmtWordProve.with_divider_context
      (#word_dividers state) (#word_context state)
      (fn state => thm_of_proofterm ((state, proof), ID 0) Lib.I) state

    val _ = Feq (Thm.concl thm) orelse
      raise ERR "check_proof" "final conclusion is not 'F'"

    (* Close independent staged owners before resolving other proof-local
       definitions. A dependent owner still goes through general resolution. *)
    val thm = SmtResource.or_else
      (fn () => SmtWordDivider.discharge_registered (#word_dividers state) thm)
      (fn () => thm)
    val final_thm = SmtReplayArithmetic.replay_step "Z3 remove_definitions"
      (profile "check_proof(remove_definitions)" remove_definitions)
      (#definition_hyps state, #var_set state, thm)
      handle Feedback.HOL_ERR holerr =>
        raise_final_error "remove_definitions" state thm holerr

    (* workaround for Z3 bug *)
    val final_thm = SmtReplayArithmetic.replay_step "Z3 remove_extra_hyps"
      (profile "check_proof(remove_extra_hyps)" remove_extra_hyps)
      (#asserted_hyps state, final_thm)
      handle Feedback.HOL_ERR holerr =>
        raise_final_error "remove_extra_hyps" state final_thm holerr

    (* if the final theorem contains hyps that are not in `asl`, it likely means
       that we've run into a Z3 issue where it slightly modifies the original
       assumptions; as a workaround we try to remove those hyps here *)
    val final_thm = SmtReplayArithmetic.replay_step "Z3 hyp_removal"
      (profile "check_proof(hyp_removal)"
         (remove_hyps expected allowed_asserted_hyps)) final_thm
      handle Feedback.HOL_ERR holerr =>
        raise_final_error "hyp_removal" state final_thm holerr

  in
    final_thm
  end


  fun check_proof_with_definitions definitions args : Thm.thm =
    Library.with_definition_free_variables
      (with_def_axiom_cache_boundary
         (profile "check_proof(total)" (check_proof_impl definitions))) args

  fun check_proof args : Thm.thm = check_proof_with_definitions [] args

end  (* local *)

end
