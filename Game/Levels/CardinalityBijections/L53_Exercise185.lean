import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 53
Title "演習18.5：自然数と整数の濃度は等しい"

Introduction "二方向の単射から濃度の一致を導きます。教科書の指定通り Schröder–Bernstein の定理を利用します。"

/-- 演習18.5：自然数と整数の濃度は等しい。 -/
Statement : TextII.SameSize TextII.PosNat ℤ := by
  Hint "濃度の一致を二方向の単射の存在に帰着します。"
  apply TextII.sizeLEAntisymm
  Hint "正の自然数から整数への単射を与えます。"
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  Hint "整数から正の自然数への単射を与えます。"
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

NewTheorem TextII.intToPosInj

Conclusion "演習18.5を完了しました。次回は可算集合を学びます。"
