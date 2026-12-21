import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 49
Title "型変換で値は失われない"

Introduction "
第48問までは番号も整数型でした。`Int.toNat` は負の整数を 0 にするので、自然数に変換してから整数へ戻したときに元の番号が残る理由を確かめましょう。
"

/-- 型変換で値は失われない。 -/
Statement (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  Hint "正であることから非負を得て変換の定理を適用します。"
  Hint (hidden := true) "入力例　`exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos {z}))`"
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

NewTheorem TextII.intCodeInj Int.toNat_of_nonneg

Conclusion "
### 紙の証明
第47問より符号化した値は正なので非負です。非負の整数には `Int.toNat` による切り捨てが起きず、整数に戻すと変換前の値に一致します。
"
