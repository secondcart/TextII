import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 51
Title "正の自然数の値を整数で読む"

Introduction "
第50問の証明を値に添えた写像が `TextII.intToPos` です。正の自然数から値を取り出して整数として見ると、第49問のどの式になりますか。
"

/-- 正の自然数の値を整数で読む。 -/
Statement (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  Hint "型変換で値が変わらない定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.intCodeCast {z}`"
  exact TextII.intCodeCast z

NewTheorem TextII.intCodeNatPos
NewDefinition TextII.intToPos

Conclusion "
### 紙の証明
部分型の値を取り出すと、符号化した整数を自然数に変換したものが残ります。それを整数へ戻すと第49問により元の符号化の値に一致します。画面の `↑↑` は、自然数の値を取り出してから整数に移す二段階を表します。
"
