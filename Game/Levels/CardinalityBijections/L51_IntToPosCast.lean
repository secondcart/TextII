import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 51
Title "演習18.5-B：正の自然数の値を整数で読む"

Introduction "PosNat と整数の間の型変換を補助定理としてまとめます。"

/-- 演習18.5-B：正の自然数の値を整数で読む。 -/
Statement (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  Hint "intToPos の定義を展開します。"
  Hint (hidden := true) "入力例：`change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z`。変数名は画面に合わせてください。"
  change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z
  Hint "型変換で値が変わらない定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.intCodeCast z`。変数名は画面に合わせてください。"
  exact TextII.intCodeCast z

NewTheorem TextII.intCodeNatPos
NewDefinition TextII.intToPos

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 intToPos の定義を展開します。 Lean：`change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z`\n2. 得られた証明を現在の結論に適用する。 型変換で値が変わらない定理を使います。 Lean：`exact TextII.intCodeCast z`"
