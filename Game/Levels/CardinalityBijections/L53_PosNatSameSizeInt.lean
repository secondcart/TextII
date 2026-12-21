import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 53
Title "正の自然数と整数の濃度は等しい"

Introduction "
第46問と第52問で用意した二つの単射を使います。互いに逆だと確かめなくても、正の自然数と整数が同じ濃度だと言えるのはなぜでしょうか。
"

/-- 正の自然数と整数の濃度は等しい。 -/
Statement : TextII.SameSize TextII.PosNat ℤ := by
  Hint "濃度の一致を二方向の単射の存在に帰着します。"
  Hint (hidden := true) "入力例　`apply TextII.sizeLEAntisymm`"
  apply TextII.sizeLEAntisymm
  Hint "正の自然数から整数への単射を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj`"
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  Hint "整数から正の自然数への単射を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj`"
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

NewTheorem TextII.intToPosInj

Conclusion "
### 紙の証明
正の自然数から整数への包含は単射です。逆方向には整数を正の奇数と偶数に振り分ける単射があります。第39問を使うと、Schröder–Bernstein の定理により両者の濃度が等しいと分かります。

### 紙で考える課題
Schröder–Bernstein の定理を使わずに、1、2、3、4、5、… を順に 0、1、−1、2、−2、… に送る全単射を式で書いてください。逆写像を作り、二つの合成を調べましょう。第53問と比べ、どんな違いがありますか。
"
