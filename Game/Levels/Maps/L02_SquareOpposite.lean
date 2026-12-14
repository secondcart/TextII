import Game.Topics.Maps

World "Maps"
Level 2
Title "異なる入力でも同じ値"

Introduction "一つの入力に一つの出力が対応しますが、異なる入力が同じ出力を持っても構いません。"

/-- 異なる入力でも同じ値。表示された命題を証明してください。 -/
Statement (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  Hint "両方の平方写像を展開します。"
  unfold TextII.squareMap
  Hint "符号の異なる実数の平方は等しいです。"
  ring

Conclusion "写像の一意性は入力ごとの条件で、単射性とは異なります。"
