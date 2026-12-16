import Game.Topics.SetOperations

World "SetOperations"
Level 10
Title "型全体に対する補集合"

Introduction "
Lean の Aᶜ は型 α 全体に対する補集合です。任意の全体集合 U に対する補集合は U ∖ A（Lean のバックスラッシュ記号）で表します。
"

/-- 型全体に対する補集合。 -/
Statement {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  Hint (strict := true) "補集合に属するとは、もとの集合の所属条件を否定することです。両辺は定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
全体集合を意識してください。型全体に対する補集合と、任意の U に関する相対補集合は一般に異なります。
"
