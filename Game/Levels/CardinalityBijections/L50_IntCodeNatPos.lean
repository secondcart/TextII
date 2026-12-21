import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 50
Title "自然数に変換しても正"

Introduction "
第49問の変換では値が保存されました。正の自然数の型 `TextII.PosNat` に必要な、自然数としての正値性をどう引き出しますか。
"

/-- 自然数に変換しても正。 -/
Statement (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  Hint (strict := true) "整数として正であることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.intCodePos {z}`"
  have hp := TextII.intCodePos z
  Hint (strict := true) "自然数に変換して整数に戻せることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := TextII.intCodeCast {z}`"
  have hc := TextII.intCodeCast z
  Hint "型変換と整数の不等式から自然数としても正と分かります。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intCodeCast

Conclusion "
### 紙の証明
変換した自然数が 0 なら、整数に戻した値も 0 です。第49問によればこれは元の符号化の値であり、第47問の正値性に反します。したがって変換後の自然数も正です。
"
