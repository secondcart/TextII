import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 2
Title "通常のLeanの集合の外延性"

Introduction "通常の Set α の外延性は Lean 内で証明済みの定理です。抽象的な関係 E の外延性を仮定することとは区別します。"

/-- 通常のLeanの集合の外延性。 -/
Statement {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "必要な同値は仮定にあります。"
  exact h

NewTheorem TextII.equalOfSameMembers

Conclusion "通常のLeanの集合の外延性を証明できました。"
