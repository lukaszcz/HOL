structure SmtLib_OutputFragments :> SmtLib_OutputFragments =
struct
  datatype doc = Doc of string Redblackset.set * node
  and node =
      Text of string
    | Concat of doc list

  val no_references = Redblackset.empty String.compare

  fun free_references (Doc (references,_)) = references

  fun text fragment = Doc (no_references,Text fragment)

  fun concat [document] = document
    | concat documents =
        let val references = List.foldl
          (fn (document,known) =>
            Redblackset.union (known,free_references document))
          no_references documents
        in Doc (references,Concat documents) end

  fun join separator [] = concat []
    | join separator (first :: rest) =
        let
          val between = text separator
          fun collect [] reversed = concat (List.rev reversed)
            | collect (document :: remaining) reversed =
                collect remaining (document :: between :: reversed)
        in
          collect rest [first]
        end

  datatype frame = Documents of doc list

  fun render sink document =
    let
      fun resume [] = ()
        | resume (Documents documents :: pending) = visit documents pending
      and visit [] pending = resume pending
        | visit (child :: remaining) pending =
            render_one child remaining pending
      and render_one (Doc (_,current)) remaining pending =
        case current of
          Text fragment => (sink fragment;visit remaining pending)
        | Concat children => visit children (defer remaining pending)
      and defer [] pending = pending
        | defer remaining pending = Documents remaining :: pending
    in
      render_one document [] []
    end
end
