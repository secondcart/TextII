import Game.Topics.OrderRelations

World "OrderRelations"
Level 23
Title "最小元なら下限"

Introduction "
最小元 m と任意の下界 l を比べます。第21問で上界の条件を最大元に適用したように、今度は下界の条件をどの元に使いますか。
"

/-- 最小元なら下限。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "目標は `TextII.Lower {R} {B} {m}` です。最小元は下界です。"
  Hint (hidden := true) "入力例　`exact {hm}.2`"
  exact hm.2
  Hint "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) "入力例　`intro l hl`"
  intro l hl
  Hint "最小元は集合の元なので任意の下界以上です。"
  Hint (hidden := true) "入力例　`exact {hl} {m} {hm}.1`"
  exact hl m hm.1

NewTheorem TextII.supMemGreatest

Conclusion "
### 証明を振り返る
最小元は下界です。しかも集合の一員なので、ほかのどの下界もこの元以下となり、下界の中で最大です。
"
