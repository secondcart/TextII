import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 50
Title "演習18.5-B：自然数に変換しても正"

Introduction "正の整数を自然数に変換しても値が正であることを示し、PosNat を構成する準備をします。"

/-- 演習18.5-B：自然数に変換しても正。 -/
Statement (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  Hint (strict := true) "整数として正であることを得ます。"
  Hint (hidden := true) "入力例：`have hp := TextII.intCodePos z`。変数名は画面に合わせてください。"
  have hp := TextII.intCodePos z
  Hint (strict := true) "自然数に変換して整数に戻せることを得ます。"
  Hint (hidden := true) "入力例：`have hc := TextII.intCodeCast z`。変数名は画面に合わせてください。"
  have hc := TextII.intCodeCast z
  Hint "型変換と整数の不等式から自然数としても正と分かります。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intCodeCast

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 整数として正であることを得ます。 Lean：`have hp := TextII.intCodePos z`\n2. 後で利用する中間結果を証明する。 自然数に変換して整数に戻せることを得ます。 Lean：`have hc := TextII.intCodeCast z`\n3. 整数・自然数の線形算術を確認する。 型変換と整数の不等式から自然数としても正と分かります。 Lean：`omega`"
