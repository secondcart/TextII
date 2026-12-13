import Game.Topics.OrderRelations

World "OrderRelations"
Level 34
Title "演習12.4-B：冪集合の最小元"

Introduction "空集合は冪集合の元で、すべての元以下にあります。"

/-- 演習12.4-B：冪集合の最小元。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  Hint "所属と最小性を分けます。"
  constructor
  Hint "空集合は X の部分集合です。"
  exact Set.empty_subset X
  Hint "冪集合の任意の元を取ります。"
  intro S hS
  Hint "空集合はすべての集合に含まれます。"
  exact Set.empty_subset S

NewTheorem TextII.powersetGreatest

Conclusion "冪集合の最小元は空集合です。"
