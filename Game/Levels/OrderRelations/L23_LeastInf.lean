import Game.Topics.OrderRelations

World "OrderRelations"
Level 23
Title "最小元なら下限"

Introduction "上限に関する定理の双対です。"

/-- 最小元なら下限。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  Hint "下界性と最大性に分けます。"
  constructor
  Hint "最小元は下界です。"
  exact hm.2
  Hint "任意の下界を取ります。"
  intro l hl
  Hint "最小元は集合の元なので任意の下界以上です。"
  exact hl m hm.1

NewTheorem TextII.supMemGreatest

Conclusion "最小元なら下限でもあります。"
