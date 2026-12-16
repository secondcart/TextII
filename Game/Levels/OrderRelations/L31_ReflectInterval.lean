import Game.Topics.OrderRelations

World "OrderRelations"
Level 31
Title "開区間の反転"

Introduction "区間 (0,1) は x を 1-x に移しても区間内に残ります。"

/-- 開区間の反転。表示された命題を証明してください。 -/
Statement (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  Hint (strict := true) "区間の左側の不等式を取り出します。"
  Hint (hidden := true) "入力例：`have hx0 : 0 < x := hx.1`。変数名は画面に合わせてください。"
  have hx0 : 0 < x := hx.1
  Hint (strict := true) "区間の右側の不等式を取り出します。"
  Hint (hidden := true) "入力例：`have hx1 : x < 1 := hx.2`。変数名は画面に合わせてください。"
  have hx1 : x < 1 := hx.2
  Hint "反転後の二つの不等式に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "1-x は正です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "1-x は 1 未満です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.openSup

Conclusion "上限の反例を下限の反例に変換するための準備です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 区間の左側の不等式を取り出します。 Lean：`have hx0 : 0 < x := hx.1`\n2. 後で利用する中間結果を証明する。 区間の右側の不等式を取り出します。 Lean：`have hx1 : x < 1 := hx.2`\n3. 結論を構成する条件を個別に示す。 反転後の二つの不等式に分けます。 Lean：`constructor`\n4. 線形の等式・不等式から結論を導く。 1-x は正です。 Lean：`linarith`\n5. 線形の等式・不等式から結論を導く。 1-x は 1 未満です。 Lean：`linarith`"
