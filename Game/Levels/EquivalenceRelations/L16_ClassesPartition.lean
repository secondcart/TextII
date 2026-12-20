import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 16
Title "同値関係から分割を作る"

Introduction "
`TextII.IsPartition P` は、各ブロックが空でないこと、共通の元を持つ二つのブロックは一致すること、型の全体を覆うことの三条件をこの順に並べた連言です。前の三問をそれぞれどこで使いますか。
"

/-- 同値関係から分割を作る。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  Hint "分割の三つの条件を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.IsPartition`"
  unfold TextII.IsPartition
  Hint "空でない条件と残りの条件に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "任意のブロックを取ります。"
  Hint (hidden := true) "入力例　`intro S hS`"
  intro S hS
  Hint "第13問で示した、各同値類に元が存在することを使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.classNonempty {h} {S} {hS}`"
  exact TextII.classNonempty h S hS
  Hint "共通の元があれば一致することと、全体を覆うことを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "共通の元を持つ二つのブロックを取ります。"
  Hint (hidden := true) "入力例　`intro S hS T hT x hxS hxT`"
  intro S hS T hT x hxS hxT
  Hint "第14問の結果に、二つの類と共通の元の情報を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.classOverlap {h} {S} {T} {hS} {hT} {x} {hxS} {hxT}`"
  exact TextII.classOverlap h S T hS hT x hxS hxT
  Hint "型全体の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "第15問で得た、指定した元を含む類の存在を使います。"
  Hint (hidden := true) "入力例　`exact TextII.classCover {h} {x}`"
  exact TextII.classCover h x

NewDefinition TextII.IsPartition
NewTheorem TextII.classNonempty TextII.classOverlap TextII.classCover

Conclusion "
### 紙の証明
各同値類は代表元を含みます。二つの類が交われば対称性と推移性で一致します。また任意の元は自分の類に属します。したがって同値類全体は分割の三条件を満たします。

### 紙で考える課題
台集合を `{1, 2, 3, 4}` として、その分割を一つ作り、三条件を確かめましょう。「同じブロックに属する」という関係を満たすすべての順序対を列挙してください。各ブロックの大きさから組の総数も確認しましょう。
"
