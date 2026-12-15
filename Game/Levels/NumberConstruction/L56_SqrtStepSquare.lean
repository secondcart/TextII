import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 56
Title "発展：更新式の平方"

Introduction "発展：更新式の平方。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：更新式の平方。 -/
Statement (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  Hint "分母は非零です。"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "更新式を展開します。"
  unfold TextII.sqrtStep
  Hint "分母を払って等式を整理します。"
  field_simp [hd] <;> ring

NewTheorem TextII.sqrtStepDiff

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
