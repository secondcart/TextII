import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 3
Title "対角集合に交差する点はない"

Introduction "直積なら存在するはずの交差点を調べます。"

/-- 対角集合に交差する点はない。 -/
Statement : (false,true) ∉ TextII.diagonalTwo := by
  Hint "二点のどちらとも一致しないことを示します。"
  Hint (hidden := true) "入力例：`simp [TextII.diagonalTwo]`。変数名は画面に合わせてください。"
  simp [TextII.diagonalTwo]

NewTheorem TextII.diagonalTwoMembers

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 二点のどちらとも一致しないことを示します。 Lean：`simp [TextII.diagonalTwo]`"
