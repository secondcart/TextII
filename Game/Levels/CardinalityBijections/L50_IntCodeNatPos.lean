import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 50
Title "自然数に変換しても正"

Introduction "
0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

正の整数を自然数に変換しても値が正であることを示し、PosNat を構成する準備をします。
"

/-- 自然数に変換しても正。 -/
Statement (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  Hint (strict := true) "整数として正であることを得ます。途中で使う `0 < TextII.intCode {z}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.intCodePos {z}`"
  have hp := TextII.intCodePos z
  Hint (strict := true) "自然数に変換して整数に戻せることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := TextII.intCodeCast {z}`"
  have hc := TextII.intCodeCast z
  Hint (strict := true) "型変換と整数の不等式から自然数としても正と分かります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intCodeCast

Conclusion "
### 紙の証明
符号を自然数に移した値が 0 なら、整数に戻しても 0 になる。一方、戻した値は元の正の符号に等しい。ゆえに自然数に移した値も正である。
"
