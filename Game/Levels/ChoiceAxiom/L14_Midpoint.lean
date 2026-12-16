import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 14
Title "明示的な選択：閉区間の中点"

Introduction "明示的な選択：閉区間の中点。仮定と証明目標を確認しましょう。"

/-- 明示的な選択：閉区間の中点。 -/
Statement (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  Hint "閉区間への所属を二つの不等式に変えます。"
  Hint (hidden := true) "入力例：`change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b`。変数名は画面に合わせてください。"
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
  Hint "両側の不等式を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左端以上であることを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "右端以下であることを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.natHasLeast

Conclusion "明示的な選択：閉区間の中点を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 閉区間への所属を二つの不等式に変えます。 Lean：`change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b`\n2. 結論を構成する条件を個別に示す。 両側の不等式を証明します。 Lean：`constructor`\n3. 線形の等式・不等式から結論を導く。 左端以上であることを示します。 Lean：`linarith`\n4. 線形の等式・不等式から結論を導く。 右端以下であることを示します。 Lean：`linarith`"
