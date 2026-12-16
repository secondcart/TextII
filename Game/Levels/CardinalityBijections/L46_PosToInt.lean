import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 46
Title "演習18.5-A：正の自然数から整数への単射"

Introduction "第4回で導入した PosNat を再利用します。自然数を整数へ変換しても異なる値は同一視されません。"

/-- 演習18.5-A：正の自然数から整数への単射。 -/
Statement : Function.Injective TextII.posToInt := by
  Hint "二つの入力の整数としての値が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "整数への型変換を明示します。"
  Hint (hidden := true) "入力例：`change (a.val : ℤ) = (b.val : ℤ) at hab`。変数名は画面に合わせてください。"
  change (a.val : ℤ) = (b.val : ℤ) at hab
  Hint "整数への変換で自然数の値の情報が失われないことを使います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.sizeLTIffCardLT
NewDefinition TextII.posToInt

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力の整数としての値が等しいと仮定します。 Lean：`intro a b hab`\n2. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n3. 定義上等しい具体的な式に読み替える。 整数への型変換を明示します。 Lean：`change (a.val : ℤ) = (b.val : ℤ) at hab`\n4. 整数・自然数の線形算術を確認する。 整数への変換で自然数の値の情報が失われないことを使います。 Lean：`omega`"
