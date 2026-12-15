import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 7
Title "演習28.3-C：像の共通部分と単射性の必要十分条件"

Introduction "二方向で何を仮定し何を示すのかを確認します。"

/-- 演習28.3-C：像の共通部分と単射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  Hint "二方向の含意に分けます。"
  constructor
  Hint "集合の等式から単射性を得る補助定理を使います。"
  exact TextII.injOfImageInter f
  Hint "単射性と任意の二集合を取ります。"
  intro hf S T
  Hint "単射性から等号を得る補助定理を使います。"
  exact TextII.reviewImageInterOfInj f hf S T

NewTheorem TextII.injOfImageInter

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
