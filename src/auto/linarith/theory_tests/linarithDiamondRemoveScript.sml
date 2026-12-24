Theory linarithDiamondRemove
Ancestors
  linarithDiamondRoot

(* Both spellings retract inherited declarations in each table. The
   sibling declarations are absent here, but their retractions must
   still be persisted for ordered replay. *)

val _ =
  linarithData.remove_arith
    "linarithDiamondRoot.arith_diamond_root_fact"

val _ =
  linarithData.remove_arith
    "linarithDiamondRoot$arith_diamond_root_second_fact"

val _ =
  linarithData.remove_arith
    "linarithDiamondAdd$arith_diamond_contested_fact"

val _ =
  linarithData.remove_arith_split
    "linarithDiamondRoot$arith_split_diamond_root_rule"

val _ =
  linarithData.remove_arith_split
    "linarithDiamondRoot.arith_split_diamond_root_second_rule"

val _ =
  linarithData.remove_arith_split
    "linarithDiamondAdd.arith_split_diamond_contested_rule"
