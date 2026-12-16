import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 5
Title "空集合の冪集合は一点集合"

Introduction "
空集合の冪集合には空集合そのものが一つだけ含まれます。集合の集合なので外延性は一段だけ使います。
"

/-- 空集合の冪集合は一点集合。 -/
Statement {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  Hint (strict := true) "結論が目標に合う規則を選び、残る前提を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "冪集合の元として任意の集合 B を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro B`"
  intro B
  Hint (strict := true) "同値を二方向に分けます。最初は `{B} ∈ 𝒫 ∅ → {B} ∈ \{∅}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{B} が空集合に含まれると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hB`"
  intro hB
  Hint (strict := true) "空集合は {B} にも含まれます。双方向の包含から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.Subset.antisymm {hB} (Set.empty_subset {B})`"
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  Hint (strict := true) "{B} = ∅ と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hB`"
  intro hB
  Hint (strict := true) "{B} を空集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {B}`"
  subst B
  Hint (strict := true) "空集合は空集合の部分集合でもあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset (∅ : Set {α})`"
  exact Set.empty_subset (∅ : Set α)

Conclusion "
### 証明を振り返る
空集合の部分集合に元があれば、その元は空集合にも属してしまいます。部分集合は空集合自身に限られるので、冪集合にはちょうど一つ元があります。
"
