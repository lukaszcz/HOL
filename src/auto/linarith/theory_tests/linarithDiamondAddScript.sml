Theory linarithDiamondAdd
Ancestors
  linarithDiamondRoot
Libs
  linarithData

Definition arith_diamond_add_def:
  arith_diamond_add (p : bool) = p
End

Theorem arith_diamond_add_fact[arith]:
  !p. arith_diamond_add p <=> p
Proof
  simp[arith_diamond_add_def]
QED

Definition arith_split_diamond_add_def:
  arith_split_diamond_add (p : bool) = p
End

Theorem arith_split_diamond_add_rule[arith_split]:
  !P p. P (arith_split_diamond_add p) <=> P p
Proof
  simp[arith_split_diamond_add_def]
QED

(* The sibling branch retracts these names without having the declarations
   in its ancestry. Ordered replay tests that the persisted retractions
   compose with the declarations. *)

Definition arith_diamond_contested_def:
  arith_diamond_contested (p : bool) = p
End

Theorem arith_diamond_contested_fact[arith]:
  !p. arith_diamond_contested p <=> p
Proof
  simp[arith_diamond_contested_def]
QED

Definition arith_split_diamond_contested_def:
  arith_split_diamond_contested (p : bool) = p
End

Theorem arith_split_diamond_contested_rule[arith_split]:
  !P p. P (arith_split_diamond_contested p) <=> P p
Proof
  simp[arith_split_diamond_contested_def]
QED
