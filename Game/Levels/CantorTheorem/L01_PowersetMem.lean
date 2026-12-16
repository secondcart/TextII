import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 1
Title "冪集合への所属条件"

Introduction "
Set α は型 α の部分集合全体、Set.powerset A は指定された集合 A の部分集合全体です。今回は両者を区別して使います。
"

/-- 冪集合への所属条件。 -/
Statement {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  Hint (strict := true) "冪集合に属することは部分集合であることと定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
B が A の冪集合の元であることは、B の元がすべて A に属することです。所属を一段ほどくと部分集合の関係が現れます。
"
