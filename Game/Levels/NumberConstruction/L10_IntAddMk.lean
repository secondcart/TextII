import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 10
Title "商型上の加法の計算"

Introduction "
intAdd は Quotient.liftOn₂ を使い、intAddRespect を根拠に加法を定義しています。代表元での計算規則を確かめます。
"

/-- 商型上の加法の計算。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  Hint (strict := true) "代表元に対する定義通りの計算です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intAdd Quotient.liftOn₂
NewTheorem TextII.intAddRespect

Conclusion "
### 証明を振り返る
商での整数の和は、二組の第一成分同士と第二成分同士を足してから同値類を取ることで計算できます。
"
