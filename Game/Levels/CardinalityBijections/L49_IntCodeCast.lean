import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 49
Title "型変換で値は失われない"

Introduction "
Int.toNat は負の整数に適用すると0になります。今回は符号化した値が正なので元に戻せます。
"

/-- 型変換で値は失われない。 -/
Statement (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  Hint (strict := true) "正であることから非負を得て変換の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos {z}))`"
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

NewTheorem TextII.intCodeInj Int.toNat_of_nonneg

Conclusion "
### 紙の証明
負の整数を自然数に変換すると 0 になるが、今回の符号は常に正である。したがって符号を自然数にしてから整数に戻すと、元の符号がそのまま得られる。
"
