import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 16
Title "同値関係から分割を作る"

Introduction "
分割の条件をまとめます。各ブロックが空でないこと、交わるブロックは一致すること、全体を覆うことの三つを前の三問と対応させましょう。
"

/-- 同値関係から分割を作る。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  Hint (strict := true) "分割の三つの条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.IsPartition`"
  unfold TextII.IsPartition
  Hint (strict := true) "空でない条件と残りの条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "任意のブロックを取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "第一条件の補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.classNonempty {h} {S} {hS}`"
  exact TextII.classNonempty h S hS
  Hint (strict := true) "重複しない条件と全体を覆う条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "共通の元を持つ二つのブロックを取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS T hT x hxS hxT`"
  intro S hS T hT x hxS hxT
  Hint (strict := true) "第二条件の補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.classOverlap {h} {S} {T} {hS} {hT} {x} {hxS} {hxT}`"
  exact TextII.classOverlap h S T hS hT x hxS hxT
  Hint (strict := true) "型全体の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "第三条件の補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.classCover {h} {x}`"
  exact TextII.classCover h x

NewDefinition TextII.IsPartition
NewTheorem TextII.classNonempty TextII.classOverlap TextII.classCover

Conclusion "
### 紙の証明
各同値類は代表元を含みます。二つの類が交われば対称性と推移性で一致します。また任意の元は自分の類に属します。したがって同値類全体は分割の三条件を満たします。
"
