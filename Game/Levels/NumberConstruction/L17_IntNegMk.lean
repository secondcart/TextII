import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 17
Title "整数の符号を反転する"

Introduction "整数の符号を反転する。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の符号を反転する。 -/
Statement : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  Hint "定義による計算です。"
  rfl

NewDefinition TextII.intNeg Quotient.liftOn
NewTheorem TextII.intNegRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
