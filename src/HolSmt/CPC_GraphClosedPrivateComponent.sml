(* Kernel computations of exact admitted closed private component targets. *)
structure CPC_GraphClosedPrivateComponent :> CPC_GraphClosedPrivateComponent =
struct
  open SmtReplayImport SmtWordGraph bossLib smtfloatTheory
    smtfloatReplayWordTheory
  val island_limit = 8192
  (* A width<=16 n2w literal costs at most 2*16+5=37 nodes. Equality
     contributes three, so n+40 bounds the complete component computation.
     Its ALPHA bound also dominates the whole target-congruence equation. *)
  fun admit limit target =
    let val budget = Int.min (limit,island_limit)
        fun fits metric = case metric budget target of
            SOME n => 3+2*(n+40) <= budget
          | NONE => false
    in budget > 0 andalso fits SmtReplayImport.bounded_raw_size andalso
      fits SmtReplayImport.bounded_binder_size end
end
