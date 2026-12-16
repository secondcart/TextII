import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 15
Title "直積の定義"

Introduction "A : Set α と B : Set β の直積は Set (α × β) 型です。順序対の型 α × β そのものとは異なります。"

/-- 直積の定義。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  Hint "直積への所属条件は両成分の所属の連言として定義されています。 を使います。"
  Hint (hidden := true) "直積への所属条件は両成分の所属の連言として定義されています。`rfl` を使います。"
  rfl

NewDefinition Set.prod

Conclusion "直積への所属が命題論理の連言に対応します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
