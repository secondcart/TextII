import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 16
Title "直積への所属を証明する"

Introduction "第一成分が A に属し、第二成分が B に属するとき、順序対は直積の元です。"

/-- 直積への所属を証明する。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  Hint "`change` で直積の所属を連言に変換します。"
  change a ∈ A ∧ b ∈ B
  Hint "両成分の所属をそれぞれ示します。"
  constructor
  Hint "第一成分の所属は仮定 ha です。"
  exact ha
  Hint "第二成分の所属は仮定 hb です。"
  exact hb

Conclusion "直積への所属は二つの条件を同時に満たすことです。"
