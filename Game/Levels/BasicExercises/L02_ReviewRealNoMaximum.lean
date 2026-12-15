import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 2
Title "演習28.2(1)：実数には最大元がない"

Introduction "記述式の翻訳は ∀ x : ℝ, ∃ y : ℝ, x < y です。証明は補充演習です。"

/-- 演習28.2(1)：実数には最大元がない。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  Hint "任意の実数を取ります。"
  intro x
  Hint "それより大きい実数を具体的に選びます。"
  use x + 1
  Hint "選んだ値が条件を満たすことを示します。"
  linarith

NewTheorem TextII.reviewInterDiff

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
