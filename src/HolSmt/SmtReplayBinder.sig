(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayBinder =
sig
  type admission =
    {metric : SmtReplayGraph.metric, input_limit : int, output_limit : int,
     check_type : Type.hol_type -> unit}
end
