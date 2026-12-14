import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 50
Title "演習18.5-B：自然数に変換しても正"

Introduction "正の整数を自然数に変換しても値が正であることを示し、PosNat を構成する準備をします。"

/-- 演習18.5-B：自然数に変換しても正。 -/
Statement (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  Hint "整数として正であることを得ます。"
  have hp := TextII.intCodePos z
  Hint "自然数に変換して整数に戻せることを得ます。"
  have hc := TextII.intCodeCast z
  Hint "型変換と整数の不等式から自然数としても正と分かります。"
  omega

NewTheorem TextII.intCodeCast

Conclusion "ここで証明した内容を次の問題でも利用します。"
