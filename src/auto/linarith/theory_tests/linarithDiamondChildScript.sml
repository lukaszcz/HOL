Theory linarithDiamondChild
Ancestors
  linarithDiamondAdd linarithDiamondRemove

fun fail message =
  raise Fail ("linarith diamond test: " ^ message)

fun count theorem theorems =
  List.length
    (List.filter
      (fn candidate => aconv (concl candidate) (concl theorem)) theorems)

val add_fact = linarithDiamondAddTheory.arith_diamond_add_fact
val add_split = linarithDiamondAddTheory.arith_split_diamond_add_rule
val contested_fact =
  linarithDiamondAddTheory.arith_diamond_contested_fact
val contested_split =
  linarithDiamondAddTheory.arith_split_diamond_contested_rule
val root_facts =
  map (DB.fetch "linarithDiamondRoot")
    ["arith_diamond_root_fact", "arith_diamond_root_second_fact"]
val root_splits =
  map (DB.fetch "linarithDiamondRoot")
    ["arith_split_diamond_root_rule", "arith_split_diamond_root_second_rule"]

(* Ambient tables follow load order. Root declarations precede their
   retractions by ancestry, regardless of the sibling load order. *)
val facts = linarithData.arith_facts ()
val splits = linarithData.arith_split_thms_of (Context.snapshot ())

fun absent theorems removed =
  List.all (fn theorem => count theorem theorems = 0) removed

val _ =
  if count add_fact facts = 1 andalso count add_split splits = 1
  then ()
  else fail "a sibling declaration was lost or duplicated"

val _ =
  if absent facts root_facts andalso absent splits root_splits
  then ()
  else fail "a sibling retraction did not beat the root declaration"

(* Unrelated sibling declarations can arrive in either order. Check that
   absent-key removals persist, then replay the recorded deltas in the
   order where the declaration precedes the retraction. *)
fun deltas settype thy =
  ThmSetData.theory_data {settype = settype, thy = thy}

fun has_removal settype name =
  List.exists
    (fn ThmSetData.REMOVE key => key = name | _ => false)
    (deltas settype "linarithDiamondRemove")

val _ =
  if has_removal "arith" "linarithDiamondAdd$arith_diamond_contested_fact"
     andalso has_removal "arith_split"
       "linarithDiamondAdd$arith_split_diamond_contested_rule"
  then ()
  else fail "an absent-key retraction was not persisted"

fun replay settype =
  let
    val recorded = List.concat (map (deltas settype)
      ["linarithDiamondRoot", "linarithDiamondAdd", "linarithDiamondRemove"])
    val table = List.foldl (fn (delta, acc) => thmTable.apply_delta delta acc)
      Symtab.empty recorded
  in
    map (fn (_, theorem) => theorem) (Symtab.dest table)
  end

val replayed_facts = replay "arith"
val replayed_splits = replay "arith_split"

val _ =
  if count add_fact replayed_facts = 1 andalso
     count add_split replayed_splits = 1 andalso
     absent replayed_facts (contested_fact :: root_facts) andalso
     absent replayed_splits (contested_split :: root_splits)
  then ()
  else fail "ordered replay lost, duplicated, or resurrected a declaration"
