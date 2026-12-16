import Game.Topics.SetOperations

World "SetOperations"
Level 10
Title "型全体に対する補集合"

Introduction "Lean の Aᶜ は型 α 全体に対する補集合です。任意の全体集合 U に対する教科書の補集合は U ∖ A（Lean のバックスラッシュ記号）で表します。"

/-- 型全体に対する補集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  Hint "補集合への所属は非所属と定義上同じです。。"
  Hint (hidden := true) "補集合への所属は非所属と定義上同じです。`rfl`。"
  rfl

Conclusion "全体集合を意識してください。型全体に対する補集合と、任意の U に関する相対補集合は一般に異なります。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
