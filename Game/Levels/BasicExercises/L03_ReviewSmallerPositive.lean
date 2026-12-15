import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 3
Title "演習28.2(2)：より小さい正の実数の存在"

Introduction "存在する実数が正であるという条件も必要です。量化記号への翻訳を確認した後、証明に進みます。"

/-- 演習28.2(2)：より小さい正の実数の存在。 -/
Statement : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  Hint "正の実数を取ります。"
  intro ε hε
  Hint "二つの不等式を満たす証人を選びます。"
  refine ⟨ε / 2, ?_, ?_⟩
  Hint "選んだ元が正であることを示します。"
  linarith
  Hint "元の正数より小さいことを示します。"
  linarith

NewTheorem TextII.reviewRealNoMaximum

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
