import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 14
Title "奇数と偶数への振り分け"

Introduction "まず具体的な計算規則を確認します。"

/-- 奇数と偶数への振り分け。 -/
Statement (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  Hint "二つの値を確認します。"
  constructor
  Hint "奇数への振り分けは定義通りです。"
  rfl
  Hint "偶数への振り分けも定義通りです。"
  rfl

NewDefinition TextII.parityMap
NewTheorem TextII.parityValuePos

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
