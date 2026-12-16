import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 16
Title "定理11.6前半：同値関係から分割を作る"

Introduction "IsPartition は型全体の分割を表します。空でない、異なるブロックは交わらない、全体を覆う、という三条件を先ほどの定理でまとめます。"

/-- 定理11.6前半：同値関係から分割を作る。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  Hint "分割の三つの条件を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.IsPartition`。変数名は画面に合わせてください。"
  unfold TextII.IsPartition
  Hint "空でない条件と残りの条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "任意のブロックを取ります。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "第一条件の補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.classNonempty h S hS`。変数名は画面に合わせてください。"
  exact TextII.classNonempty h S hS
  Hint "重複しない条件と全体を覆う条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "共通の元を持つ二つのブロックを取ります。"
  Hint (hidden := true) "入力例：`intro S hS T hT x hxS hxT`。変数名は画面に合わせてください。"
  intro S hS T hT x hxS hxT
  Hint "第二条件の補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.classOverlap h S T hS hT x hxS hxT`。変数名は画面に合わせてください。"
  exact TextII.classOverlap h S T hS hT x hxS hxT
  Hint "型全体の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "第三条件の補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.classCover h x`。変数名は画面に合わせてください。"
  exact TextII.classCover h x

NewDefinition TextII.IsPartition
NewTheorem TextII.classNonempty TextII.classOverlap TextII.classCover

Conclusion "同値関係から集合の分割を構成できました。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 分割の三つの条件を展開します。 Lean：`unfold TextII.IsPartition`\n2. 結論を構成する条件を個別に示す。 空でない条件と残りの条件に分けます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 任意のブロックを取ります。 Lean：`intro S hS`\n4. 得られた証明を現在の結論に適用する。 第一条件の補助定理を使います。 Lean：`exact TextII.classNonempty h S hS`\n5. 結論を構成する条件を個別に示す。 重複しない条件と全体を覆う条件に分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 共通の元を持つ二つのブロックを取ります。 Lean：`intro S hS T hT x hxS hxT`\n7. 得られた証明を現在の結論に適用する。 第二条件の補助定理を使います。 Lean：`exact TextII.classOverlap h S T hS hT x hxS hxT`\n8. 仮定を置くか、任意の対象を固定する。 型全体の任意の元を取ります。 Lean：`intro x`\n9. 得られた証明を現在の結論に適用する。 第三条件の補助定理を使います。 Lean：`exact TextII.classCover h x`"
