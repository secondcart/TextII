import Game.Topics.OrderRelations

World "OrderRelations"
Level 21
Title "最大元なら上限"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

最大元なら上限です。この含意には実は半順序性の仮定さえ不要です。
"

/-- 最大元なら上限。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  Hint (strict := true) "上界性と最小性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "最大元はすべての元以上にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}.2`"
  exact hm.2
  Hint (strict := true) "任意の上界 u を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro u hu`"
  intro u hu
  Hint (strict := true) "{m} が集合の元であるため上界 {u} は {m} 以上です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hu} {m} {hm}.1`"
  exact hu m hm.1

NewTheorem TextII.infUnique

Conclusion "
### 証明を振り返る
最大元は上界であり、自身も集合の元です。したがってどの上界も最大元以上なので、最大元は上界の中で最小です。
"
