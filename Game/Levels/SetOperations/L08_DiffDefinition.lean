import Game.Topics.SetOperations

World "SetOperations"
Level 8
Title "差集合の定義"

Introduction "
差集合 A ∖ B は A の元から B に属する元を除いた集合です。B に入っていない元でも、A に属していなければ差集合に入るでしょうか。
"

/-- 差集合の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  Hint "元が差集合に残るためには、左の集合に関する条件と、右の集合に関する条件がどうなればよいでしょうか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
A から B を除くと、A の元のうち B に入らなかったものが残ります。B に入らないというだけでは、もともと A にあったことは保証されません。
"
