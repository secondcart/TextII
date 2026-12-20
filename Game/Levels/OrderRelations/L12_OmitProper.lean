import Game.Topics.OrderRelations

World "OrderRelations"
Level 12
Title "一点を除いた集合は真部分集合"

Introduction "
`TextII.properSets X` は X の真部分集合全体です。`S ⊆ X` に加えて `S ≠ X` が必要です。X から元 a を一つ除いたとき、二つの集合を区別できる元は何でしょうか。
"

/-- 一点を除いた集合は真部分集合。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  Hint "包含と非等号を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "差集合の元 x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "差集合の定義の第一条件が {X} への所属です。"
  Hint (hidden := true) "入力例　`exact {hx}.1`"
  exact hx.1
  Hint "差集合が {X} 自身に等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro heq`"
  intro heq
  Hint "{a} の所属を差集合への所属に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {heq}] at {ha}`"
  rw [← heq] at ha
  Hint "{a} が自分の一点集合に属するので矛盾です。"
  Hint (hidden := true) "入力例　`exact {ha}.2 (Set.mem_singleton_iff.mpr rfl)`"
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

NewDefinition TextII.properSets
NewTheorem TextII.maximalGreatest

Conclusion "
### 証明を振り返る
X から a を取り除いた集合は X に含まれます。a 自身が X にだけ属するので、等号は成立しません。
"
