import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 31
Title "教材用モデル：0には元がない"

Introduction "
natMem は既存の自然数の大小関係です。自然数を集合論から構成したモデルそのものではありません。
"

/-- 教材用モデル：0には元がない。 -/
Statement : TextII.EmptySpec TextII.natMem 0 := by
  Hint (strict := true) "0の元があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "教材用の所属を通常の大小関係に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} < 0 at {hx}`"
  change x < 0 at hx
  Hint (strict := true) "自然数は0未満になりません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.natMem
NewTheorem TextII.positiveInductionSet

Conclusion "
### 証明を振り返る
この模型では m が n に属することを m < n と読みます。0 未満の自然数は存在しないので、0 は空集合の役割を果たします。
"
