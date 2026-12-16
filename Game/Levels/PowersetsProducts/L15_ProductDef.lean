import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 15
Title "直積の定義"

Introduction "
A : Set α と B : Set β の直積は Set (α × β) 型です。順序対の型 α × β そのものとは異なります。
"

/-- 直積の定義。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  Hint (strict := true) "直積への所属条件は両成分の所属の連言として定義されています。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Set.prod

Conclusion "
### 証明を振り返る
直積への所属は、第一成分が A に入り、かつ第二成分が B に入ることです。成分ごとに異なる集合を調べます。
"
