import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 20
Title "命題15.2：補集合の逆像"

Introduction "左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。"

/-- 命題15.2：補集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "逆像と補集合の所属を展開すると両辺は同じ否定になります。"
  change (¬ f x ∈ C) ↔ (¬ f x ∈ C)
  Hint "同じ命題の同値です。"
  rfl


Conclusion "型によって全体集合が区別されます。"
