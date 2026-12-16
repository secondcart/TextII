import Game.Topics.OrderRelations

World "OrderRelations"
Level 1
Title "包含関係は半順序"

Introduction "
半順序は反射性・反対称性・推移性です。第10回の独自述語を再利用します。任意の集合の冪集合にも包含関係を制限できます。
"

/-- 包含関係は半順序。 -/
Statement {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  Hint (strict := true) "半順序を三つの性質に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.IsPartialRel`"
  unfold TextII.IsPartialRel
  Hint (strict := true) "反射性と残り二条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "集合 S とその任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S x hx`"
  intro S x hx
  Hint (strict := true) "元の所属がそのまま結論です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "反対称性と推移性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "双方向の包含を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro S T hST hTS`"
  intro S T hST hTS
  Hint (strict := true) "集合の外延性から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.Subset.antisymm {hST} {hTS}`"
  exact Set.Subset.antisymm hST hTS
  Hint (strict := true) "二つの包含と S の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S T V hST hTV x hx`"
  intro S T V hST hTV x hx
  Hint (strict := true) "まず {x} が {T} に属することを導きます。"
  Hint (hidden := true) (strict := true) "入力例　`have hxT : {x} ∈ {T} := {hST} {hx}`"
  have hxT : x ∈ T := hST hx
  Hint (strict := true) "次の包含で {V} への所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hTV} {hxT}`"
  exact hTV hxT

NewDefinition TextII.IsPartialRel

Conclusion "
### 証明を振り返る
各集合は自分自身を含み、互いに含み合う二集合は等しく、包含は推移します。この三つを合わせると集合の包含は半順序です。
"
