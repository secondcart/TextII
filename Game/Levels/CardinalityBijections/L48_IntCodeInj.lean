import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 48
Title "整数の符号化は単射"

Introduction "
0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。
"

/-- 整数の符号化は単射。 -/
Statement : Function.Injective TextII.intCode := by
  Hint (strict := true) "符号化した二つの値の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a} が非負かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : 0 ≤ {a}`"
  by_cases ha : 0 ≤ a
  Hint (strict := true) "{a} が非負の場合に {b} の符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 ≤ {b}`"
  by_cases hb : 0 ≤ b
  Hint (strict := true) "両方とも非負の場合の式にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intCode, ite_eq_left {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_left hb] at hab
  Hint (strict := true) "2a+1=2b+1 から {a}={b} を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "{a} が非負、{b} が負の場合の式にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intCode, ite_eq_left {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_right hb] at hab
  Hint (strict := true) "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "{a} が負の場合に {b} の符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 ≤ {b}`"
  by_cases hb : 0 ≤ b
  Hint (strict := true) "{a} が負、{b} が非負の場合の式にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intCode, ite_eq_right {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_left hb] at hab
  Hint (strict := true) "偶数と奇数の等号は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "両方とも負の場合の式にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intCode, ite_eq_right {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_right hb] at hab
  Hint (strict := true) "-2a=-2b から {a}={b} を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intCodePos

Conclusion "
### 紙の証明
符号が奇数なら元の整数は 0 以上、偶数なら負である。符号が等しい二つの入力には同じ式が使われている。その式は 2z+1 か −2z であり、いずれも等号から入力の一致が従う。
"
