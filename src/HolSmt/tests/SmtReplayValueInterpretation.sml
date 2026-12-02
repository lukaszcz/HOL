(* Typed cell syntax/constructor worker only; no native/proof admission. *)
structure SmtReplayValueInterpretation :> SmtReplayValueInterpretation =
struct
  structure G=SmtReplayGraph
  datatype cell_body = Borrowed of G.node | Atomic of Term.term
    | Application of (int * int) * (int * int)
  type cell =
    {key:int * int,name:Term.term,hol_type:Type.hol_type,body:cell_body}
  fun interpret tick graph typed terms error cells replacements =
    let
         fun interpret [] replacements=replacements
           | interpret ((row:cell)::rest) replacements=
               let
                 val _=tick ()
                 val (actual,actual_type)=case #body row of
                     Borrowed node=>
                       (G.representative graph node,G.type_of graph node)
                   | Atomic value=>
                       if Term.is_var value orelse Term.is_const value then
                         (value,Term.type_of value)
                       else raise error "execute" "non-atomic leaf plan"
                   | Application(left,right)=>
                       let val (f,fty)=typed left val (x,_)=typed right
                           val _=tick ()
                       in (Term.mk_comb (f,x),#2 (Type.dom_rng fty)) end
                 val _=tick ()
                 val _=terms:=Redblackmap.insert
                   (!terms,#key row,(actual,actual_type))
                 val _=tick ()
               in interpret rest
                 ({redex= #name row,residue=actual}::replacements) end
    in interpret cells replacements end
end
