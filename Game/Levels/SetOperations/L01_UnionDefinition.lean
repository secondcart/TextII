import Game.Topics.SetOperations

World "SetOperations"
Level 1
Title "和集合の定義"

Introduction "
和集合は少なくとも一方に属する元の集合です。両方に属する場合も含みます。Leanでは所属条件と右辺の選言は定義上同じです。
"

/-- 和集合の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  Hint (strict := true) "和集合に入る条件は、A と B の少なくとも一方に入ることです。右辺と定義が一致します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
和集合は二つの所属の選言に対応します。A と B の両方に属する元も「少なくとも一方」という条件を満たします。
"
