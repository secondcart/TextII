import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 15
Title "商型上の乗法の計算"

Introduction "
(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。
"

/-- 商型上の乗法の計算。 -/
Statement : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  Hint (strict := true) "代表元に対する計算で確認します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intMul
NewTheorem TextII.intMulRespect

Conclusion "
### 証明を振り返る
商上の乗法は、差の積を展開して作った代表元の類を返します。入力を組で与えれば、その組の自然数の演算で積を計算できます。
"
