import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 10
Title "商型上の加法の計算"

Introduction "intAdd は Quotient.liftOn₂ を使い、intAddRespect を根拠に加法を定義しています。代表元での計算規則を確かめます。"

/-- 商型上の加法の計算。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  Hint "代表元に対する定義通りの計算です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.intAdd Quotient.liftOn₂
NewTheorem TextII.intAddRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 代表元に対する定義通りの計算です。 Lean：`rfl`"
