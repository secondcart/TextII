import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 37
Title "誤差を半分ずつに分ける"

Introduction "誤差を半分ずつに分ける。定義と既習の定理を一つずつ使いましょう。"

/-- 誤差を半分ずつに分ける。 -/
Statement (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  Hint (strict := true) "絶対値の三角不等式を用意します。"
  Hint (hidden := true) "入力例：`have ht := abs_sub_le a b c`。変数名は画面に合わせてください。"
  have ht := abs_sub_le a b c
  Hint "二つの誤差と三角不等式を合わせます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.seqRelSymm abs_sub_le

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 絶対値の三角不等式を用意します。 Lean：`have ht := abs_sub_le a b c`\n2. 線形の等式・不等式から結論を導く。 二つの誤差と三角不等式を合わせます。 Lean：`linarith`"
