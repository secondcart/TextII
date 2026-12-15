import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 47
Title "有理数の切断：下方閉性"

Introduction "有理数の切断：下方閉性。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：下方閉性。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  Hint "二つの元と仮定を取ります。"
  intro x hx y hy
  Hint "所属条件を展開します。"
  change x < r at hx
  Hint "目標の所属を展開します。"
  change y < r
  Hint "不等式の推移性です。"
  exact lt_trans hy hx

NewTheorem TextII.rationalCutProper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
