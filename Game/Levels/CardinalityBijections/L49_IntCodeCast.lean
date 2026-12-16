import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 49
Title "演習18.5-B：型変換で値は失われない"

Introduction "Int.toNat は負の整数に適用すると0になります。今回は符号化した値が正なので元に戻せます。"

/-- 演習18.5-B：型変換で値は失われない。 -/
Statement (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  Hint "正であることから非負を得て変換の定理を適用します。"
  Hint (hidden := true) "入力例：`exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))`。変数名は画面に合わせてください。"
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

NewTheorem TextII.intCodeInj Int.toNat_of_nonneg

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 正であることから非負を得て変換の定理を適用します。 Lean：`exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))`"
