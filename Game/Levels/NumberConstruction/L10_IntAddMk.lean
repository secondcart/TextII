import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 10
Title "商型上の加法の計算"

Introduction "intAdd は Quotient.liftOn₂ を使い、intAddRespect を根拠に加法を定義しています。代表元での計算規則を確かめます。"

/-- 商型上の加法の計算。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  Hint "代表元に対する定義通りの計算です。"
  rfl

NewDefinition TextII.intAdd Quotient.liftOn₂
NewTheorem TextII.intAddRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
