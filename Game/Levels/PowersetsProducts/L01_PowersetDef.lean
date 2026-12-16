import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 1
Title "冪集合の定義"

Introduction "
A の冪集合の元は A の部分集合です。A : Set α ならば冪集合の型は Set (Set α) です。
"

/-- 冪集合の定義。 -/
Statement {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  Hint (strict := true) "両側は定義上同じ命題です。同値を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Set.powerset

Conclusion "
### 証明を振り返る
冪集合の元を一つ選ぶことは、元の集合の部分集合を一つ選ぶことです。ここで B 自身が一つの元になります。
"
