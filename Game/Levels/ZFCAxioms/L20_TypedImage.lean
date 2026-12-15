import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 20
Title "通常のLeanでの像の存在"

Introduction "終域の型 β が既にあるため、通常の Lean の像は直接作れます。これは ZFC の置換公理図式そのものを証明したものではありません。"

/-- 通常のLeanでの像の存在。 -/
Statement {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  Hint "像を証人にします。"
  refine ⟨f '' A, ?_⟩
  Hint "任意の終域の元について所属を比較します。"
  intro y
  Hint "像の所属条件は定義上同じです。"
  rfl

NewTheorem TextII.identityReplacement

Conclusion "通常のLeanでの像の存在を証明できました。"
