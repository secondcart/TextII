import Game.Topics.OrderRelations

World "OrderRelations"
Level 33
Title "冪集合の最大元"

Introduction "
冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

二元集合の例を一般の集合 X に拡張します。
"

/-- 冪集合の最大元。 -/
Statement {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  Hint (strict := true) "所属と最大性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{X} が自分の部分集合であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "目標は `{x} ∈ {X}` です。反射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "冪集合の任意の元 S を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "冪集合への所属が {X} への包含です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hS}`"
  exact hS

NewTheorem TextII.openInf

Conclusion "
### 紙の証明
X 自身は X の部分集合なので冪集合に入ります。さらに冪集合のどの元も X に含まれます。所属と上界の条件が両方そろい、最大元は X です。
"
