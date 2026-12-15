import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 15
Title "商型上の乗法の計算"

Introduction "商型上の乗法の計算。定義と既習の定理を一つずつ使いましょう。"

/-- 商型上の乗法の計算。 -/
Statement : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  Hint "代表元に対する計算で確認します。"
  rfl

NewDefinition TextII.intMul
NewTheorem TextII.intMulRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
