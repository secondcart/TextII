import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 51
Title "演習18.5-B：正の自然数の値を整数で読む"

Introduction "PosNat と整数の間の型変換を補助定理としてまとめます。"

/-- 演習18.5-B：正の自然数の値を整数で読む。 -/
Statement (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  Hint "intToPos の定義を展開します。"
  change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z
  Hint "型変換で値が変わらない定理を使います。"
  exact TextII.intCodeCast z

NewTheorem TextII.intCodeNatPos
NewDefinition TextII.intToPos

Conclusion "ここで証明した内容を次の問題でも利用します。"
