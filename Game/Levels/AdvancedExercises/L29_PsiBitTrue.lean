import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 29
Title "比較条件が真ならビットは1"

Introduction "ここでは true が数学の1に対応します。"

/-- 比較条件が真ならビットは1。 -/
Statement (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  Hint "比較条件が真であることを使って if を整理します。"
  Hint (hidden := true) "入力例：`simp [TextII.psi, h]`。変数名は画面に合わせてください。"
  simp [TextII.psi, h]

NewTheorem TextII.psiBitFalse

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 比較条件が真であることを使って if を整理します。 Lean：`simp [TextII.psi, h]`"
