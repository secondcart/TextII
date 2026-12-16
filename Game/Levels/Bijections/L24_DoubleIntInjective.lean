import Game.Topics.Bijections

World "Bijections"
Level 24
Title "演習14.4(1)-A：整数の二倍は単射"

Introduction "doubleInt は整数から整数への写像 n ↦ 2n です。"

/-- 演習14.4(1)-A：整数の二倍は単射。 -/
Statement : Function.Injective TextII.doubleInt := by
  Hint "二つの整数と二倍した値の等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "整数上の二倍写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * a = 2 * b at hab`。変数名は画面に合わせてください。"
  change 2 * a = 2 * b at hab
  Hint "整数の線形等式から a = b を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.doubleInt

Conclusion "整数上でも二倍写像は単射です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの整数と二倍した値の等号を導入します。 Lean：`intro a b hab`\n2. 定義上等しい具体的な式に読み替える。 整数上の二倍写像の定義を展開します。 Lean：`change 2 * a = 2 * b at hab`\n3. 整数・自然数の線形算術を確認する。 整数の線形等式から a = b を導きます。 Lean：`omega`"
