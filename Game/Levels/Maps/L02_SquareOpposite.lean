import Game.Topics.Maps

World "Maps"
Level 2
Title "異なる入力でも同じ値"

Introduction "
第1問の入力の符号を変えると、出力も変わるでしょうか。今度は任意の実数 x について、x と −x をそれぞれ入力した結果を比べます。
"

/-- 異なる入力でも同じ値。 -/
Statement (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  Hint "両方の平方写像を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint "符号の異なる実数の平方は等しいです。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
x と −x は二乗すると同じ値になります。特に x ≠ 0 なら、異なる二つの入力が同じ出力を与えます。これと「各入力の出力が一つに決まること」は両立します。
"
