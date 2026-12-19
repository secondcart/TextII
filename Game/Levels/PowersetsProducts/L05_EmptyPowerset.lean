import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 5
Title "空集合の冪集合は一点集合"

Introduction "
空集合の部分集合にはどのような集合があり得るでしょうか。第6回の外延性と、互いの包含から集合の等号を得る方法を組み合わせます。
"

/-- 空集合の冪集合は一点集合。 -/
Statement {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  Hint "外延性で任意の部分集合候補 B について、両方の集合への所属を比べます。"
  Hint (hidden := true) "入力例　`ext B`"
  ext B
  Hint "同値を二方向に分けます。最初は `{B} ∈ 𝒫 ∅ → {B} ∈ \{∅}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{B} が空集合に含まれると仮定します。"
  Hint (hidden := true) "入力例　`intro hB`"
  intro hB
  Hint "空集合は {B} にも含まれます。双方向の包含から等号を得ます。"
  Hint (hidden := true) "入力例　`exact Set.Subset.antisymm {hB} (Set.empty_subset {B})`"
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  Hint "{B} = ∅ と仮定します。"
  Hint (hidden := true) "入力例　`intro hB`"
  intro hB
  Hint "{B} を空集合に置き換えます。"
  Hint (hidden := true) "入力例　`subst {B}`"
  subst B
  Hint "空集合は空集合の部分集合でもあります。"
  Hint (hidden := true) "入力例　`exact Set.empty_subset (∅ : Set {α})`"
  exact Set.empty_subset (∅ : Set α)

Conclusion "
### 証明を振り返る
空集合の部分集合に元があれば、その元は空集合にも属してしまいます。部分集合は空集合自身に限られるので、冪集合にはちょうど一つ元があります。
"
