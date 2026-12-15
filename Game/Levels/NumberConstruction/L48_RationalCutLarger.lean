import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 48
Title "有理数の切断：さらに大きい元"

Introduction "有理数の切断：さらに大きい元。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：さらに大きい元。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  Hint "任意の元を取ります。"
  intro x hx
  Hint "境目より小さいことを展開します。"
  change x < r at hx
  Hint "境目との中点を選びます。"
  refine ⟨(x + r) / 2, ?_, ?_⟩
  Hint "中点の所属を展開します。"
  change (x + r) / 2 < r
  Hint "中点は境目より小さいです。"
  linarith
  Hint "中点は x より大きいです。"
  linarith

NewTheorem TextII.rationalCutDownward

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
