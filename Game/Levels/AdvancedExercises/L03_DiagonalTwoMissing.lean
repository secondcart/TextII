import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 3
Title "対角集合に交差する点はない"

Introduction "直積なら存在するはずの交差点を調べます。"

/-- 対角集合に交差する点はない。 -/
Statement : (false,true) ∉ TextII.diagonalTwo := by
  Hint "二点のどちらとも一致しないことを示します。"
  simp [TextII.diagonalTwo]

NewTheorem TextII.diagonalTwoMembers

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
