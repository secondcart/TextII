import Game.Topics.Maps

World "Maps"
Level 23
Title "二乗してから足す"

Introduction "まず二乗し、次に1を足します。"

/-- 二乗してから足す。表示された命題を証明してください。 -/
Statement (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  Hint "合成と二つの写像の定義から成立します。"
  rfl

Conclusion "順序を変えると式が変わります。"
