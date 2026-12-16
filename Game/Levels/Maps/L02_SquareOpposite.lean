import Game.Topics.Maps

World "Maps"
Level 2
Title "異なる入力でも同じ値"

Introduction "一つの入力に一つの出力が対応しますが、異なる入力が同じ出力を持っても構いません。"

/-- 異なる入力でも同じ値。表示された命題を証明してください。 -/
Statement (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  Hint "両方の平方写像を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.squareMap`。変数名は画面に合わせてください。"
  unfold TextII.squareMap
  Hint "符号の異なる実数の平方は等しいです。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

Conclusion "写像の一意性は入力ごとの条件で、単射性とは異なります。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 両方の平方写像を展開します。 Lean：`unfold TextII.squareMap`\n2. 環の演算規則で多項式の等式を確認する。 符号の異なる実数の平方は等しいです。 Lean：`ring`"
