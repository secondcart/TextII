import Game.Topics.Bijections

World "Bijections"
Level 6
Title "平方写像の二つの値"

Introduction "
二乗した値から、元の実数の符号まで分かるでしょうか。ゴールの二つの入力について、`TextII.squareMap` の値を比べてみましょう。
"

/-- 平方写像の二つの値。 -/
Statement : TextII.squareMap 1 = TextII.squareMap (-1) := by
  Hint "両辺で同じ平方写像の定義を開きましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint "左右の数を二乗し、符号の違いが残るか確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
1 と −1 は異なる実数ですが、平方はどちらも 1 です。平方を取ると元の数の符号が失われます。
"
