import Game.Topics.OrderRelations

World "OrderRelations"
Level 33
Title "演習12.4-A：冪集合の最大元"

Introduction "教科書の二元集合の例を一般の集合 X に拡張します。"

/-- 演習12.4-A：冪集合の最大元。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  Hint "所属と最大性を分けます。"
  constructor
  Hint "X が自分の部分集合であることを示します。"
  intro x hx
  Hint "反射性です。"
  exact hx
  Hint "冪集合の任意の元 S を取ります。"
  intro S hS
  Hint "冪集合への所属が X への包含です。"
  exact hS

NewTheorem TextII.openInf

Conclusion "冪集合の最大元は X です。"
