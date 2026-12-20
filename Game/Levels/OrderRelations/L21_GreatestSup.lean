import Game.Topics.OrderRelations

World "OrderRelations"
Level 21
Title "最大元なら上限"

Introduction "
B の最大元 m は、B のすべての元以上なので上界です。任意の上界 u と m を比べるとき、`m ∈ B` をどう使えるでしょうか。ここでは半順序の三条件を仮定しません。
"

/-- 最大元なら上限。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "最大元はすべての元以上にあります。"
  Hint (hidden := true) "入力例　`exact {hm}.2`"
  exact hm.2
  Hint "任意の上界 u を取ります。"
  Hint (hidden := true) "入力例　`intro u hu`"
  intro u hu
  Hint "{m} が集合の元であるため上界 {u} は {m} 以上です。"
  Hint (hidden := true) "入力例　`exact {hu} {m} {hm}.1`"
  exact hu m hm.1

NewTheorem TextII.infUnique

Conclusion "
### 証明を振り返る
最大元は上界であり、自身も集合の元です。したがってどの上界も最大元以上なので、最大元は上界の中で最小です。
"
