signature SmtFpGraph =
sig
  type term = Term.term
  type thm = Thm.thm

  exception Declined of string

  type descriptor =
    {value : term, sign : term, exponent : term, fraction : term,
     representation : thm}

  (* Ground FP evaluation shared with the proof ladder. *)
  val ground_eval_conv : Conv.conv
  (* Run the companion evaluator at the same nodes as FP evaluation. *)
  val ground_eval_with : Conv.conv -> Conv.conv
  (* Memoized reduction of ground values, with a predicate for its results. *)
  val new_ground_value_reduction : unit -> Conv.conv * (term -> bool)

  (* Opaque FP operands, including injected native values and open real
     conversions. *)
  val is_fp_input : term -> bool

  (* The representation theorem states that value is smtfp_bits of the three
     fields.  Selected constants have concrete fields; NaN uses sign zero and
     all-ones exponent/fraction as one checked representative of the abstract
     NaN value.  Arbitrary variables and uninterpreted FP leaves may retain
     smtfp_rep selectors in their fields.

     convert_atom lowers the selected classifiers and comparisons to Boolean
     and word structure.  Its RHS contains none of the selected smtfloat
     predicates or their smtfp_nan_pattern, smtfp_mag_lt, and smtfp_word_*
     helpers.  Converting the resulting word structure is a separate stage. *)
  val represent : term -> descriptor
  val convert_atom : term -> thm
  val convert_word_projection : Conv.conv
  (* Share a producer-local schema cache through the selected word worker.
     LET/beta closes on helper templates before their field insertion. *)
  val lower_words : Conv.conv
  (* Exact outer-shape domain of [lower_atom], excluding dynamic resource and
     producer failures discovered while constructing the conversion. *)
  val lower_atom_domain : term -> bool
  (* Compose FP conversion with sharing-preserving field and word lowering. *)
  val lower_atom : term -> thm
  (* Proof-step cache for the atom-to-word equality and its common
     word projections. Callers own their additional rules and source stops. *)
  type lowering
  val new_lowering : unit -> lowering
  val convert_atom_in : lowering -> term -> thm
  val convert_word_projection_in : lowering -> Conv.conv
  val lower_atom_in : lowering -> term -> thm
  (* Simplify a producer's classifier using checked facts about its inputs.
     Only a literal Boolean result is returned. *)
  val simplify_producer_classification : (term -> thm option) -> Conv.conv
end
