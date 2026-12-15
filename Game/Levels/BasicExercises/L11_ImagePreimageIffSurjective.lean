import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 11
Title "演習28.4-D：像と逆像の等式と全射性の必要十分条件"

Introduction "必要十分条件をまとめます。"

/-- 演習28.4-D：像と逆像の等式と全射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  Hint "二方向を示します。"
  constructor
  Hint "等式から全射性を得ます。"
  exact TextII.surjOfImagePreimage f
  Hint "全射性と任意の集合を取ります。"
  intro hf T
  Hint "全射性から等式を得ます。"
  exact TextII.reviewImagePreimageOfSurj f hf T

NewTheorem TextII.surjOfImagePreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
