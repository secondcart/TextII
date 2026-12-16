import Game.Topics.OrderRelations

World "OrderRelations"
Level 23
Title "最小元なら下限"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上限に関する定理の双対です。
"

/-- 最小元なら下限。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  Hint (strict := true) "下界性と最大性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `TextII.Lower {R} {B} {m}` です。最小元は下界です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}.2`"
  exact hm.2
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro l hl`"
  intro l hl
  Hint (strict := true) "最小元は集合の元なので任意の下界以上です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hl} {m} {hm}.1`"
  exact hl m hm.1

NewTheorem TextII.supMemGreatest

Conclusion "
### 証明を振り返る
最小元は下界です。しかも集合の一員なので、ほかのどの下界もこの元以下となり、下界の中で最大です。
"
