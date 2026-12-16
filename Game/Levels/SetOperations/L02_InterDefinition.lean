import Game.Topics.SetOperations

World "SetOperations"
Level 2
Title "共通部分の定義"

Introduction "共通部分は両方に属する元の集合です。前問と比較しましょう。"

/-- 共通部分の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  Hint "所属条件は定義上同じです。 を使います。"
  Hint (hidden := true) "所属条件は定義上同じです。`rfl` を使います。"
  rfl

Conclusion "共通部分は連言に対応します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
