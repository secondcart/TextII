import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 19
Title "最小元の候補を半分にする"

Introduction "最小元の候補を半分にする。仮定と証明目標を確認しましょう。"

/-- 最小元の候補を半分にする。 -/
Statement (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  Hint "元 m の所属を不等式に直します。"
  Hint (hidden := true) "入力例：`change 0 < m ∧ m ≤ 1 at hm`。変数名は画面に合わせてください。"
  change 0 < m ∧ m ≤ 1 at hm
  Hint "半分にした値についての所属条件を展開します。"
  Hint (hidden := true) "入力例：`change 0 < m / 2 ∧ m / 2 ≤ 1`。変数名は画面に合わせてください。"
  change 0 < m / 2 ∧ m / 2 ≤ 1
  Hint "二つの不等式に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "半分にしても正です。"
  Hint (hidden := true) "入力例：`linarith [hm.1]`。変数名は画面に合わせてください。"
  linarith [hm.1]
  Hint "半分にしても1以下です。"
  Hint (hidden := true) "入力例：`linarith [hm.2]`。変数名は画面に合わせてください。"
  linarith [hm.2]

NewTheorem TextII.intNotWellOrdered

Conclusion "最小元の候補を半分にするを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 元 m の所属を不等式に直します。 Lean：`change 0 < m ∧ m ≤ 1 at hm`\n2. 定義上等しい具体的な式に読み替える。 半分にした値についての所属条件を展開します。 Lean：`change 0 < m / 2 ∧ m / 2 ≤ 1`\n3. 結論を構成する条件を個別に示す。 二つの不等式に分けます。 Lean：`constructor`\n4. 線形の等式・不等式から結論を導く。 半分にしても正です。 Lean：`linarith [hm.1]`\n5. 線形の等式・不等式から結論を導く。 半分にしても1以下です。 Lean：`linarith [hm.2]`"
