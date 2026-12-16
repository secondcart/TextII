import Game.Topics.OrderRelations

World "OrderRelations"
Level 1
Title "包含関係は半順序"

Introduction "半順序は反射性・反対称性・推移性です。第10回の独自述語を再利用します。任意の集合の冪集合にも包含関係を制限できます。"

/-- 包含関係は半順序。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  Hint "半順序を三つの性質に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.IsPartialRel`。変数名は画面に合わせてください。"
  unfold TextII.IsPartialRel
  Hint "反射性と残り二条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "集合 S とその任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro S x hx`。変数名は画面に合わせてください。"
  intro S x hx
  Hint "元の所属がそのまま結論です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "反対称性と推移性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "双方向の包含を仮定します。"
  Hint (hidden := true) "入力例：`intro S T hST hTS`。変数名は画面に合わせてください。"
  intro S T hST hTS
  Hint "集合の外延性から等号を得ます。"
  Hint (hidden := true) "入力例：`exact Set.Subset.antisymm hST hTS`。変数名は画面に合わせてください。"
  exact Set.Subset.antisymm hST hTS
  Hint "二つの包含と S の元を取ります。"
  Hint (hidden := true) "入力例：`intro S T V hST hTV x hx`。変数名は画面に合わせてください。"
  intro S T V hST hTV x hx
  Hint (strict := true) "まず x が T に属することを導きます。"
  Hint (hidden := true) "入力例：`have hxT : x ∈ T := hST hx`。変数名は画面に合わせてください。"
  have hxT : x ∈ T := hST hx
  Hint "次の包含で V への所属を得ます。"
  Hint (hidden := true) "入力例：`exact hTV hxT`。変数名は画面に合わせてください。"
  exact hTV hxT

NewDefinition TextII.IsPartialRel

Conclusion "集合の包含は半順序です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 半順序を三つの性質に展開します。 Lean：`unfold TextII.IsPartialRel`\n2. 結論を構成する条件を個別に示す。 反射性と残り二条件に分けます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 集合 S とその任意の元 x を取ります。 Lean：`intro S x hx`\n4. 得られた証明を現在の結論に適用する。 元の所属がそのまま結論です。 Lean：`exact hx`\n5. 結論を構成する条件を個別に示す。 反対称性と推移性を分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 双方向の包含を仮定します。 Lean：`intro S T hST hTS`\n7. 得られた証明を現在の結論に適用する。 集合の外延性から等号を得ます。 Lean：`exact Set.Subset.antisymm hST hTS`\n8. 仮定を置くか、任意の対象を固定する。 二つの包含と S の元を取ります。 Lean：`intro S T V hST hTV x hx`\n9. 後で利用する中間結果を証明する。 まず x が T に属することを導きます。 Lean：`have hxT : x ∈ T := hST hx`\n10. 得られた証明を現在の結論に適用する。 次の包含で V への所属を得ます。 Lean：`exact hTV hxT`"
