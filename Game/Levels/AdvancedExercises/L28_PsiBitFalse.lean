import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 28
Title "比較条件が偽ならビットは0"

Introduction "ここでは false が数学の0に対応します。"

/-- 比較条件が偽ならビットは0。 -/
Statement (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  Hint "比較条件が偽であることを使って if を整理します。"
  simp [TextII.psi, h]

NewDefinition TextII.psi
NewTheorem TextII.ratIndexBetween

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
