Theory HolSmtStrings
Ancestors
  smtstring
Libs
  HolSmtLib

Theorem concatenation_length:
  STRLEN (STRCAT (s:string) t) = STRLEN s + STRLEN t
Proof
  Z3_TAC
QED

Theorem prefix_example:
  isPREFIX (s:string) (STRCAT s t)
Proof
  Z3_TAC
QED

Theorem suffix_example:
  IS_SUFFIX (STRCAT (s:string) t) t
Proof
  CVC_TAC
QED

(* For operations specific to SMT-LIB, str_inj embeds an ordinary HOL
   string into the Unicode string type. *)
Theorem regular_language_example:
  smt_in_re (str_inj "a") (reglan_to_re (str_inj "a"))
Proof
  Z3_TAC
QED

Theorem string_to_integer:
  smtstr_to_int (str_inj "12") = 12
Proof
  Z3_TAC
QED
