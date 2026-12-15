import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 2
Title "対角二点の所属"

Introduction "false は0、true は1に対応します。"

/-- 対角二点の所属。 -/
Statement : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  Hint "対角集合の定義を展開して所属条件を確認します。"
  simp [TextII.diagonalTwo]

NewDefinition TextII.diagonalTwo
NewTheorem TextII.productCross

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
