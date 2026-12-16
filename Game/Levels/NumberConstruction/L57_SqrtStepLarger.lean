import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 57
Title "更新式は元より大きい"

Introduction "更新式は元より大きい。定義と既習の定理を一つずつ使いましょう。"

/-- 更新式は元より大きい。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  Hint (strict := true) "差の等式を利用します。"
  Hint (hidden := true) "入力例：`have he := TextII.sqrtStepDiff q h`。変数名は画面に合わせてください。"
  have he := TextII.sqrtStepDiff q h
  Hint (strict := true) "分子と分母は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)`。変数名は画面に合わせてください。"
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  Hint "差が正なので元より大きいです。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.sqrtStepSquare

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 差の等式を利用します。 Lean：`have he := TextII.sqrtStepDiff q h`\n2. 後で利用する中間結果を証明する。 分子と分母は正です。 Lean：`have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)`\n3. 線形の等式・不等式から結論を導く。 差が正なので元より大きいです。 Lean：`linarith`"
