import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 14
Title "明示的な選択：閉区間の中点"

Introduction "明示的な選択：閉区間の中点。仮定と証明目標を確認しましょう。"

/-- 明示的な選択：閉区間の中点。 -/
Statement (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  Hint "閉区間への所属を二つの不等式に変えます。"
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
  Hint "両側の不等式を証明します。"
  constructor
  Hint "左端以上であることを示します。"
  linarith
  Hint "右端以下であることを示します。"
  linarith

NewTheorem TextII.natHasLeast

Conclusion "明示的な選択：閉区間の中点を証明できました。"
