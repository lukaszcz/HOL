structure SmtLib_GraphCarrierStore :> SmtLib_GraphCarrierStore =
struct
  structure Q = SmtLib_GraphQueryAnalysis
  structure D = SmtLib_OutputSchedule
  structure F = SmtLib_OutputFragments

  type carrier = Q.carrier
  datatype origin =
      Ordinary of carrier
    | Fallback of {dependencies:carrier list,expression:carrier}
  datatype key = Key of
    {identity:int,arity:int,syntax:carrier,origin:origin}
  type binding = {identity:int,syntax:carrier,name:string}
  datatype bounds = Bounds of (int,binding) Redblackmap.dict
  datatype region = Region of
    {root:int,path:(int * int) list,
     environment:(int * string) list}
  type declaration = {key:key,name:string}
  type encoding =
    {input:carrier,head:carrier,atomic_head:Term.term option,
     smt_symbol:string,arity:int}
  datatype terms = Terms of
    {symbols:(key,declaration) Redblackmap.dict,
     sorts:(key,string list * string) Redblackmap.dict,
     order:key list,helpers:string list,encodings:encoding list,
     documents:(region,int * int) D.state}
  type symbol =
    {name:string,arity:int,syntax:carrier,origin:origin,
     graph_node:Q.scoped_node option,sorts:(string list * string) option}
  type interface =
    {operations:(carrier,bounds,terms,key)
       SmtLib.outbound_term_store_operations,
     empty_bounds:bounds,empty_terms:terms,
     region:int * bounds -> region,
     region_at:int * (int * int) list * bounds -> region,
     child_region:region * bounds -> region option,
     find_document:terms * region * carrier -> F.doc option,
     bind_document:terms * region * carrier * F.doc -> terms * F.doc,
     wrap_document:terms * region * F.doc -> F.doc,
     symbols:terms -> symbol list,encodings:terms -> encoding list}

  fun compare_key (Key {identity=left,arity=la,...},
      Key {identity=right,arity=ra,...}) =
    case Int.compare (left,right) of
      EQUAL => Int.compare (la,ra) | result => result
  fun compare_position ((ls,ln),(rs,rn)) =
    case Int.compare (ls,rs) of
      EQUAL => Int.compare (ln,rn) | result => result
  fun compare_binding_id ((left,ln),(right,rn)) =
    case Int.compare (left,right) of
      EQUAL => String.compare (ln,rn) | result => result
  fun compare_region (Region {root=left,path=lp,environment=le,...},
      Region {root=right,path=rp,environment=re,...}) =
    case Int.compare (left,right) of
      EQUAL =>
        (case List.collate compare_position (lp,rp) of
           EQUAL => List.collate compare_binding_id (le,re)
         | result => result)
    | result => result

  fun create (context:Q.outbound_context) {prefix} : interface =
    let
      fun bound_peek (Bounds bindings,current) =
        Option.map #name
          (Redblackmap.peek (bindings,(#semantic_key context) current))
      fun bound_find input = case bound_peek input of
          SOME name => name | NONE => raise Redblackmap.NotFound
      fun bound_insert (Bounds bindings,current,name) =
        let val identity = (#semantic_key context) current
            val binding = {identity=identity,syntax=current,name=name}
        in Bounds (Redblackmap.insert (bindings,identity,binding)) end
      fun ordered_bounds (Bounds bindings) =
        let
          fun decorate (_,binding as {syntax,...}:binding) =
            let val leaf = case (#view context) syntax of
                    Q.VariableView (_,raw) => SOME raw
                  | _ => NONE
            in (leaf,binding) end
          fun tie (left:binding,right:binding) =
            Int.compare (#identity left,#identity right)
          fun compare ((SOME left,lb),(SOME right,rb)) =
                (case Term.compare (left,right) of
                   EQUAL => tie (lb,rb) | result => result)
            | compare ((SOME _,_),(NONE,_)) = LESS
            | compare ((NONE,_),(SOME _,_)) = GREATER
            | compare ((NONE,left),(NONE,right)) = tie (left,right)
          val entries = List.map decorate (Redblackmap.listItems bindings)
        in List.map #2 (Listsort.sort compare entries) end
      fun bound_items bounds = List.map
        (fn {syntax,name,...}:binding => (syntax,name))
        (ordered_bounds bounds)
      fun bound_count (Bounds bindings) = Redblackmap.numItems bindings
      fun ordinary_key (current,arity) =
        Key {identity=(#semantic_key context) current,arity=arity,
          syntax=current,origin=Ordinary current}
      fun fallback_key (dependencies,expression) =
        let val syntax = (#list_mk_abs context) (dependencies,expression)
        in Key {identity=(#semantic_key context) syntax,
          arity=List.length dependencies,syntax=syntax,
          origin=Fallback {dependencies=dependencies,expression=expression}}
        end
      fun term_peek (Terms {symbols,...},key) =
        Option.map #name (Redblackmap.peek (symbols,key))
      fun term_find input = case term_peek input of
          SOME name => name | NONE => raise Redblackmap.NotFound
      fun term_insert (Terms {symbols,sorts,order,helpers,encodings,
          documents},key,name) =
        let val order = if not (Option.isSome
                (Redblackmap.peek (symbols,key))) then
                key :: order else order
        in Terms {
          symbols=Redblackmap.insert (symbols,key,{key=key,name=name}),
          sorts=sorts,order=order,helpers=helpers,encodings=encodings,
          documents=documents} end
      fun term_count (Terms {symbols,...}) = Redblackmap.numItems symbols
      fun record_sorts (Terms {symbols,sorts,order,helpers,encodings,
          documents},key,value) =
        Terms {symbols=symbols,
          sorts=Redblackmap.insert (sorts,key,value),
          order=order,helpers=helpers,encodings=encodings,
          documents=documents}
      fun record_encoding (Terms {symbols,sorts,order,helpers,encodings,
          documents},{input,smt_symbol,arity}) =
        let val (head,_) = (#strip_comb context) input
            val atomic_head = case (#view context) head of
                Q.ConstantView atom => SOME atom
              | Q.VariableView (_,atom) => SOME atom | _ => NONE
            val encoding : encoding =
              {input=input,head=head,atomic_head=atomic_head,
               smt_symbol=smt_symbol,arity=arity}
        in Terms {symbols=symbols,sorts=sorts,order=order,
          helpers=helpers,encodings=encoding::encodings,
          documents=documents} end
      fun reserve_helper (terms as Terms {symbols,sorts,order,helpers,
          encodings,documents},name) =
        if List.exists (fn saved => saved=name) helpers then (terms,false)
        else (Terms {symbols=symbols,sorts=sorts,order=order,
          helpers=name::helpers,encodings=encodings,
          documents=documents},true)
      (* This snapshot is an equality key. The Term.compare order used
         for emitted dependency arguments is independent of its order. *)
      fun environment (Bounds bindings) = Redblackmap.foldr
        (fn (identity,{name,...}:binding,rest) => (identity,name)::rest)
        [] bindings
      fun region_at (root,path,bounds) = Region
        {root=root,path=path,environment=environment bounds}
      fun region (root,bounds) = region_at (root,[],bounds)
      fun child_region (Region {root,path,environment=saved},bounds) =
        let val current = environment bounds
        in if current = saved then NONE
           else SOME (Region {root=root,path=path,environment=current})
        end
      fun find_document (Terms {documents,...},region,current) =
        D.find (documents,region,(#key context) current)
      fun bind_document (Terms {symbols,sorts,order,helpers,encodings,
          documents},region,current,expression) =
        let val (documents,reference) =
              D.bind (documents,region,(#key context) current,expression)
        in (Terms {symbols=symbols,sorts=sorts,
          order=order,helpers=helpers,encodings=encodings,
          documents=documents},reference) end
      fun wrap_document (Terms {documents,...},region,body) =
        D.wrap (documents,region,body)
      fun symbols (Terms {symbols,sorts,order,...}) =
        let fun describe key =
              let val {key=Key {syntax,origin,arity,...},name} =
                      Redblackmap.find (symbols,key)
              in {name=name,arity=arity,syntax=syntax,origin=origin,
                graph_node=(#graph_node context) syntax,
                sorts=Redblackmap.peek (sorts,key)}
              end
        in List.map describe (List.rev order) end
      fun encodings (Terms {encodings,...}) = List.rev encodings
      val operations =
        {bound_find=bound_find,bound_peek=bound_peek,
         bound_insert=bound_insert,bound_items=bound_items,
         bound_count=bound_count,ordinary_key=ordinary_key,
         fallback_key=fallback_key,term_find=term_find,term_peek=term_peek,
         term_insert=term_insert,term_count=term_count,
         record_sorts=record_sorts,record_encoding=record_encoding,
         reserve_helper=reserve_helper}
    in
      {operations=operations,
       empty_bounds=Bounds (Redblackmap.mkDict Int.compare),
       empty_terms=Terms {
         symbols=Redblackmap.mkDict compare_key,
         sorts=Redblackmap.mkDict compare_key,order=[],helpers=[],encodings=[],
         documents=D.create {compare_region=compare_region,
           compare_key=compare_position,prefix=prefix}},
       region=region,region_at=region_at,child_region=child_region,
       find_document=find_document,
       bind_document=bind_document,wrap_document=wrap_document,symbols=symbols,
       encodings=encodings}
    end
end
