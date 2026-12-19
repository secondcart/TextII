import Game.Topics.SetOperations

World "SetOperations"
Level 10
Title "型全体に対する補集合"

Introduction "
Lean の `Aᶜ` は型 α 全体に対する補集合です。任意の全体集合 U に対しては差集合 `U ∖ A` を使います。A に入らない元でも U に入らなければ、二種類の補集合への所属は同じでしょうか。
"

/-- 型全体に対する補集合。 -/
Statement {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  Hint "型全体の補集合に属する、という条件を元の集合への所属を用いて読み直しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
全体集合を意識してください。型全体に対する補集合と、任意の U に関する相対補集合は一般に異なります。
"
