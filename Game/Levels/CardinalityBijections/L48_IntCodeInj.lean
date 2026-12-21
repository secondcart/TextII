import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 48
Title "整数の符号化は単射"

Introduction "
第47問の二つの式から同じ番号が生じる可能性はありますか。入力がどちらの枝に入ったか、出力を 2 で割った余りから読み取ってみましょう。
"

/-- 整数の符号化は単射。 -/
Statement : Function.Injective TextII.intCode := by
  Hint "符号化した二つの値の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a} が非負かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : 0 ≤ {a}`"
  by_cases ha : 0 ≤ a
  Hint (strict := true) "{a} が非負の場合に {b} の符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 ≤ {b}`"
  by_cases hb : 0 ≤ b
  Hint "両方とも非負の場合の式にします。"
  Hint (hidden := true) "入力例　`simp only [TextII.intCode, ite_eq_left {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_left hb] at hab
  Hint "2a+1=2b+1 から {a}={b} を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "{a} が非負、{b} が負の場合の式にします。"
  Hint (hidden := true) "入力例　`simp only [TextII.intCode, ite_eq_left {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_right hb] at hab
  Hint "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint (strict := true) "{a} が負の場合に {b} の符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 ≤ {b}`"
  by_cases hb : 0 ≤ b
  Hint "{a} が負、{b} が非負の場合の式にします。"
  Hint (hidden := true) "入力例　`simp only [TextII.intCode, ite_eq_right {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_left hb] at hab
  Hint "偶数と奇数の等号は矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "両方とも負の場合の式にします。"
  Hint (hidden := true) "入力例　`simp only [TextII.intCode, ite_eq_right {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_right hb] at hab
  Hint "-2a=-2b から {a}={b} を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intCodePos

Conclusion "
### 紙の証明
非負の整数には奇数、負の整数には偶数が付きます。番号が一致した二つの整数は同じ枝に入り、`2 * a + 1 = 2 * b + 1` または `-2 * a = -2 * b` から `a = b` が従います。第47問と同様、整数の符号は判定できます。
"
