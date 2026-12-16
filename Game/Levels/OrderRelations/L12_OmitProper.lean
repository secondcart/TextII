import Game.Topics.OrderRelations

World "OrderRelations"
Level 12
Title "一点を除いた集合は真部分集合"

Introduction "
真部分集合全体 properSets X を定義します。元 a を一つ除けば真部分集合になります。
"

/-- 一点を除いた集合は真部分集合。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  Hint (strict := true) "包含と非等号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "差集合の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "差集合の定義の第一条件が {X} への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}.1`"
  exact hx.1
  Hint (strict := true) "差集合が {X} 自身に等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "{a} の所属を差集合への所属に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {heq}] at {ha}`"
  rw [← heq] at ha
  Hint (strict := true) "{a} が自分の一点集合に属するので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}.2 (Set.mem_singleton_iff.mpr rfl)`"
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

NewDefinition TextII.properSets
NewTheorem TextII.maximalGreatest

Conclusion "
### 証明を振り返る
X から a を取り除いた集合は X に含まれます。a 自身が X にだけ属するので、等号は成立しません。
"
