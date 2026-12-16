import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 53
Title "演習18.5：自然数と整数の濃度は等しい"

Introduction "二方向の単射から濃度の一致を導きます。教科書の指定通り Schröder–Bernstein の定理を利用します。"

/-- 演習18.5：自然数と整数の濃度は等しい。 -/
Statement : TextII.SameSize TextII.PosNat ℤ := by
  Hint "濃度の一致を二方向の単射の存在に帰着します。"
  Hint (hidden := true) "入力例：`apply TextII.sizeLEAntisymm`。変数名は画面に合わせてください。"
  apply TextII.sizeLEAntisymm
  Hint "正の自然数から整数への単射を与えます。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  Hint "整数から正の自然数への単射を与えます。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

NewTheorem TextII.intToPosInj

Conclusion "演習18.5を完了しました。次回は可算集合を学びます。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 濃度の一致を二方向の単射の存在に帰着します。 Lean：`apply TextII.sizeLEAntisymm`\n2. 得られた証明を現在の結論に適用する。 正の自然数から整数への単射を与えます。 Lean：`exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj`\n3. 得られた証明を現在の結論に適用する。 整数から正の自然数への単射を与えます。 Lean：`exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj`"
