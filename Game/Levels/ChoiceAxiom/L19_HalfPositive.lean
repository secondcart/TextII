import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 19
Title "最小元の候補を半分にする"

Introduction "最小元の候補を半分にする。仮定と証明目標を確認しましょう。"

/-- 最小元の候補を半分にする。 -/
Statement (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  Hint "元 m の所属を不等式に直します。"
  change 0 < m ∧ m ≤ 1 at hm
  Hint "半分にした値についての所属条件を展開します。"
  change 0 < m / 2 ∧ m / 2 ≤ 1
  Hint "二つの不等式に分けます。"
  constructor
  Hint "半分にしても正です。"
  linarith [hm.1]
  Hint "半分にしても1以下です。"
  linarith [hm.2]

NewTheorem TextII.intNotWellOrdered

Conclusion "最小元の候補を半分にするを証明できました。"
