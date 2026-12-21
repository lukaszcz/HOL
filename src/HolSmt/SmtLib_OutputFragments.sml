structure SmtLib_OutputFragments :> SmtLib_OutputFragments =
struct
  datatype doc = Text of string | Concat of doc list
  val text = Text

  fun concat [document] = document
    | concat documents = Concat documents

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

  (* Keep siblings on an explicit stack for deeply nested expressions. *)
  fun render sink document =
    let
      fun visit [] [] = ()
        | visit [] (next :: pending) = visit next pending
        | visit (Text fragment :: rest) pending =
            (sink fragment; visit rest pending)
        | visit [Concat children] pending = visit children pending
        | visit (Concat children :: rest) pending =
            visit children (rest :: pending)
    in visit [document] [] end
end
