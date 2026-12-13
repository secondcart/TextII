import Game.Topics.OrderRelations

World "OrderRelations"
Level 21
Title "最大元なら上限"

Introduction "最大元なら上限です。この含意には実は半順序性の仮定さえ不要です。"

/-- 最大元なら上限。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  Hint "上界性と最小性に分けます。"
  constructor
  Hint "最大元はすべての元以上にあります。"
  exact hm.2
  Hint "任意の上界 u を取ります。"
  intro u hu
  Hint "m が集合の元であるため上界 u は m 以上です。"
  exact hu m hm.1

NewTheorem TextII.infUnique

Conclusion "最大元の所属条件が重要です。"
