import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 53
Title "自然数と整数の濃度は等しい"

Introduction "
二方向の単射から濃度の一致を導きます。指定通り Schröder–Bernstein の定理を利用します。
"

/-- 自然数と整数の濃度は等しい。 -/
Statement : TextII.SameSize TextII.PosNat ℤ := by
  Hint (strict := true) "濃度の一致を二方向の単射の存在に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.sizeLEAntisymm`"
  apply TextII.sizeLEAntisymm
  Hint (strict := true) "正の自然数から整数への単射を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj`"
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  Hint (strict := true) "整数から正の自然数への単射を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj`"
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

NewTheorem TextII.intToPosInj

Conclusion "
### 紙の証明
正の自然数はそのまま整数に埋め込める。逆向きには、整数を符号に応じて正の奇数と偶数に振り分ける単射がある。両方向に単射があるので Schröder–Bernstein の定理により全単射が存在する。
"
