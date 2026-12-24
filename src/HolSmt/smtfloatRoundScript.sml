(* Copyright (c) 2026 The HOL4 contributors. *)

(* Rounding a real number that lies between two neighbouring floating-point
   values.  A cell is the distance between the two neighbours, and the rest is
   the distance of the number's magnitude from the neighbour closer to zero.
   The number need not be a multiple of the least ULP, so these results apply
   to products, quotients and roots as well as to sums. *)
Theory smtfloatRound
Ancestors
  arithmetic binary_ieee smtfloat smtfloatReplay

Definition smtfp_real_round_up_def:
  smtfp_real_round_up mode (sign : word1) (q : num) (rest : real) cell <=>
    rest <> 0 /\
    case mode of
      RNE => cell < 2 * rest \/ cell = 2 * rest /\ ODD q
    | RNA => cell <= 2 * rest
    | RTP => sign = 0w
    | RTN => sign = 1w
    | RTZ => F
End
