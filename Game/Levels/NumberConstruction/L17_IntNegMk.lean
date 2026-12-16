import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 17
Title "整数の符号を反転する"

Introduction "整数の符号を反転する。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の符号を反転する。 -/
Statement : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  Hint "定義による計算です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.intNeg Quotient.liftOn
NewTheorem TextII.intNegRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 定義による計算です。 Lean：`rfl`"
