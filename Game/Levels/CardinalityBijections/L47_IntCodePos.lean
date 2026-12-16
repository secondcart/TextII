import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 47
Title "符号化の値は正"

Introduction "
0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。
"

/-- 符号化の値は正。 -/
Statement (z : ℤ) : 0 < TextII.intCode z := by
  Hint (strict := true) "{z} の符号で場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hz : 0 ≤ {z}`"
  by_cases hz : 0 ≤ z
  Hint (strict := true) "非負の場合の条件分岐を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intCode`"
  unfold TextII.intCode
  Hint (strict := true) "真の分岐を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [ite_eq_left {hz}]`"
  rw [ite_eq_left hz]
  Hint (strict := true) "2z+1 が正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "負の場合の条件分岐を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intCode`"
  unfold TextII.intCode
  Hint (strict := true) "偽の分岐を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [ite_eq_right {hz}]`"
  rw [ite_eq_right hz]
  Hint (strict := true) "負の整数 {z} に対して -2z は正になります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.posToIntInj ite_eq_left ite_eq_right
NewDefinition TextII.intCode

Conclusion "
### 紙の証明
z が 0 以上なら符号は 2z+1 であり、1 以上になる。z が負なら符号は −2z であり、正になる。したがってどちらの場合も正の自然数に使える値が得られる。
"
