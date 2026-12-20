signature blastReconstruct =
sig
  include Abbrev

  type proof = blastSearch.proof

  (* Reconstruction replays the recorded tableau script in the kernel, on
     the goal spelt as the search took it in.  Each rule step is the rule
     instantiated at the values the search found for its variables, so no
     step searches or unifies: the cost is proportional to the script.
     NONE when the script does not replay to a proof of the goal. *)
  val reconstructWith :
    Context.t -> goal -> proof -> (goal list * validation) option
end
