import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 17
Title "整数の符号を反転する"

Introduction "
差 a−b の符号を反転すると b−a です。この操作が代表元のどの成分を動かすか考えましょう。
"

/-- 整数の符号を反転する。 -/
Statement : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  Hint (strict := true) "定義による計算です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intNeg Quotient.liftOn
NewTheorem TextII.intNegRespect

Conclusion "
### 紙の証明
整数の符号反転は代表元の二成分を交換して定義される。(3,1) にこの操作を施すと (1,3) になるので、商型では 2 が −2 に移る。
"
