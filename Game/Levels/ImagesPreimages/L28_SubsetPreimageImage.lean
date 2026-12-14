import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 28
Title "演習15.4-A：像の逆像への包含"

Introduction "像を取って逆像を取ると、元の入力は必ず含まれます。"

/-- 演習15.4-A：像の逆像への包含。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  Hint "S の任意の元 x を取ります。"
  intro x hx
  Hint "逆像への所属を値の所属に変換します。"
  change f x ∈ f '' S
  Hint "第2問の像への所属の定理を使います。"
  exact TextII.imageIntro f S x hx

NewTheorem TextII.imageIntro

Conclusion "像の逆像は元の集合より小さくなりません。"
