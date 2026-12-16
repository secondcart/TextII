import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 14
Title "奇数と偶数への振り分け"

Introduction "まず具体的な計算規則を確認します。"

/-- 奇数と偶数への振り分け。 -/
Statement (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  Hint "二つの値を確認します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "奇数への振り分けは定義通りです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "偶数への振り分けも定義通りです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.parityMap
NewTheorem TextII.parityValuePos

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの値を確認します。 Lean：`constructor`\n2. 両辺が定義上等しいことを確認する。 奇数への振り分けは定義通りです。 Lean：`rfl`\n3. 両辺が定義上等しいことを確認する。 偶数への振り分けも定義通りです。 Lean：`rfl`"
