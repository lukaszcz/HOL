(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayBinder :> SmtReplayBinder =
struct
  open SmtReplayGraph SmtReplayProof SmtReplayResolve
  structure G = SmtReplayGraph
  type admission =
    {metric : G.metric,input_limit : int,output_limit : int,
     check_type : Type.hol_type -> unit}
end
