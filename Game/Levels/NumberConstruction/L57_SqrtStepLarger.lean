import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 57
Title "更新式は元より大きい"

Introduction "更新式は元より大きい。定義と既習の定理を一つずつ使いましょう。"

/-- 更新式は元より大きい。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  Hint "差の等式を利用します。"
  have he := TextII.sqrtStepDiff q h
  Hint "分子と分母は正です。"
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  Hint "差が正なので元より大きいです。"
  linarith

NewTheorem TextII.sqrtStepSquare

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
