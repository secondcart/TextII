import Game.Topics.OrderRelations

World "OrderRelations"
Level 31
Title "開区間の反転"

Introduction "区間 (0,1) は x を 1-x に移しても区間内に残ります。"

/-- 開区間の反転。表示された命題を証明してください。 -/
Statement (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  Hint "区間の左側の不等式を取り出します。"
  have hx0 : 0 < x := hx.1
  Hint "区間の右側の不等式を取り出します。"
  have hx1 : x < 1 := hx.2
  Hint "反転後の二つの不等式に分けます。"
  constructor
  Hint "1-x は正です。"
  linarith
  Hint "1-x は 1 未満です。"
  linarith

NewTheorem TextII.openSup

Conclusion "上限の反例を下限の反例に変換するための準備です。"
