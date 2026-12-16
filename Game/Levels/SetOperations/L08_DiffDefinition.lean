import Game.Topics.SetOperations

World "SetOperations"
Level 8
Title "差集合の定義"

Introduction "差集合は A に属し B に属さない元の集合です。引き算とは異なり、所属と非所属を組み合わせます。"

/-- 差集合の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  Hint "定義上同じ命題です。 で証明できます。"
  Hint (hidden := true) "定義上同じ命題です。`rfl` で証明できます。"
  rfl

Conclusion "差集合は連言と否定に対応します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
