import Game.Topics.OrderRelations

World "OrderRelations"
Level 1
Title "包含関係は半順序"

Introduction "半順序は反射性・反対称性・推移性です。第10回の独自述語を再利用します。任意の集合の冪集合にも包含関係を制限できます。"

/-- 包含関係は半順序。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  Hint "半順序を三つの性質に展開します。"
  unfold TextII.IsPartialRel
  Hint "反射性と残り二条件に分けます。"
  constructor
  Hint "集合 S とその任意の元 x を取ります。"
  intro S x hx
  Hint "元の所属がそのまま結論です。"
  exact hx
  Hint "反対称性と推移性を分けます。"
  constructor
  Hint "双方向の包含を仮定します。"
  intro S T hST hTS
  Hint "集合の外延性から等号を得ます。"
  exact Set.Subset.antisymm hST hTS
  Hint "二つの包含と S の元を取ります。"
  intro S T V hST hTV x hx
  Hint "まず x が T に属することを導きます。"
  have hxT : x ∈ T := hST hx
  Hint "次の包含で V への所属を得ます。"
  exact hTV hxT

NewDefinition TextII.IsPartialRel

Conclusion "集合の包含は半順序です。"
