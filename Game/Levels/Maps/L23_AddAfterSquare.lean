import Game.Topics.Maps

World "Maps"
Level 23
Title "二乗してから足す"

Introduction "まず二乗し、次に1を足します。"

/-- 二乗してから足す。表示された命題を証明してください。 -/
Statement (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  Hint "合成と二つの写像の定義から成立します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

Conclusion "順序を変えると式が変わります。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 合成と二つの写像の定義から成立します。 Lean：`rfl`"
