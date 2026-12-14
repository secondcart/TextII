import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 21
Title "補足：差集合の逆像"

Introduction "差集合についても逆像は等号を保ちます。"

/-- 補足：差集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "差集合の所属は連言と否定です。"
  change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)
  Hint "両辺は同じ命題です。"
  rfl


Conclusion "逆像と集合演算の対応を確認しました。"
