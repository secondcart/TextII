import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 19
Title "命題15.2：共通部分の逆像"

Introduction "逆像では入力が最初から固定されています。単射性も全射性も仮定しません。"

/-- 命題15.2：共通部分の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "逆像と共通部分の所属を展開すると、両辺は同じ連言になります。"
  change (f x ∈ C ∧ f x ∈ D) ↔ (f x ∈ C ∧ f x ∈ D)
  Hint "同じ命題の同値なので成立します。"
  rfl


Conclusion "逆像は共通部分と両立します。"
