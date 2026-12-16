import Game.Topics.OrderRelations

World "OrderRelations"
Level 34
Title "冪集合の最小元"

Introduction "
冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

空集合は冪集合の元で、すべての元以下にあります。
"

/-- 冪集合の最小元。 -/
Statement {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  Hint (strict := true) "所属と最小性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "空集合は {X} の部分集合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset {X}`"
  exact Set.empty_subset X
  Hint (strict := true) "冪集合の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "空集合はすべての集合に含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset {S}`"
  exact Set.empty_subset S

NewTheorem TextII.powersetGreatest

Conclusion "
### 紙の証明
空集合は X の部分集合なので冪集合の元です。また、どの部分集合にも空集合は含まれます。よって包含順序で空集合は冪集合の最小元になります。
"
