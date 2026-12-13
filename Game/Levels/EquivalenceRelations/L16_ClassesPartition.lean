import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 16
Title "定理11.6前半：同値関係から分割を作る"

Introduction "IsPartition は型全体の分割を表します。空でない、異なるブロックは交わらない、全体を覆う、という三条件を先ほどの定理でまとめます。"

/-- 定理11.6前半：同値関係から分割を作る。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  Hint "分割の三つの条件を展開します。"
  unfold TextII.IsPartition
  Hint "空でない条件と残りの条件に分けます。"
  constructor
  Hint "任意のブロックを取ります。"
  intro S hS
  Hint "第一条件の補助定理を使います。"
  exact TextII.classNonempty h S hS
  Hint "重複しない条件と全体を覆う条件に分けます。"
  constructor
  Hint "共通の元を持つ二つのブロックを取ります。"
  intro S hS T hT x hxS hxT
  Hint "第二条件の補助定理を使います。"
  exact TextII.classOverlap h S T hS hT x hxS hxT
  Hint "型全体の任意の元を取ります。"
  intro x
  Hint "第三条件の補助定理を使います。"
  exact TextII.classCover h x

NewDefinition TextII.IsPartition
NewTheorem TextII.classNonempty TextII.classOverlap TextII.classCover

Conclusion "同値関係から集合の分割を構成できました。"
