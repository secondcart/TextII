import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 58
Title "更新式の平方も2未満"

Introduction "更新式の平方も2未満。定義と既習の定理を一つずつ使いましょう。"

/-- 更新式の平方も2未満。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  Hint (strict := true) "平方の差の等式です。"
  Hint (hidden := true) "入力例：`have he := TextII.sqrtStepSquare q h`。変数名は画面に合わせてください。"
  have he := TextII.sqrtStepSquare q h
  Hint (strict := true) "分子は負、分母は正です。"
  Hint (hidden := true) "入力例：`have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)`。変数名は画面に合わせてください。"
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  Hint "平方が2未満であることを得ます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.sqrtStepLarger div_neg_of_neg_of_pos

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 平方の差の等式です。 Lean：`have he := TextII.sqrtStepSquare q h`\n2. 後で利用する中間結果を証明する。 分子は負、分母は正です。 Lean：`have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)`\n3. 線形の等式・不等式から結論を導く。 平方が2未満であることを得ます。 Lean：`linarith`"
