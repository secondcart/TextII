import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 51
Title "正の自然数の値を整数で読む"

Introduction "
0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

PosNat と整数の間の型変換を補助定理としてまとめます。
"

/-- 正の自然数の値を整数で読む。 -/
Statement (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  Hint (strict := true) "型変換で値が変わらない定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intCodeCast {z}`"
  exact TextII.intCodeCast z

NewTheorem TextII.intCodeNatPos
NewDefinition TextII.intToPos

Conclusion "
### 紙の証明
正の自然数としての出力から正値の証明を取り去ると、符号を自然数に変換した値が残る。符号は正なので、これを整数で読めば元の符号に一致する。
"
