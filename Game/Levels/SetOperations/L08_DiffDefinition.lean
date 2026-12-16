import Game.Topics.SetOperations

World "SetOperations"
Level 8
Title "差集合の定義"

Introduction "
差集合は A に属し B に属さない元の集合です。引き算とは異なり、所属と非所属を組み合わせます。
"

/-- 差集合の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  Hint (strict := true) "B を A から除くと、A に入り B に入らない元が残ります。これが差集合の定義です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
A から B を除くと、A の元のうち B に入らなかったものが残ります。B に入らないというだけでは、もともと A にあったことは保証されません。
"
