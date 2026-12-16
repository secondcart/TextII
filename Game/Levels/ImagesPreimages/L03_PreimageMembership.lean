import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 3
Title "逆像の所属条件"

Introduction "逆像 f ⁻¹' T は T に到達するすべての入力を集めた集合です。逆写像の存在は不要です。"

/-- 逆像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  Hint "逆像 Set.preimage の定義から両辺は同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition Set.preimage

Conclusion "逆像では固定された入力の値の所属を調べます。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 逆像 Set.preimage の定義から両辺は同じです。 Lean：`rfl`"
