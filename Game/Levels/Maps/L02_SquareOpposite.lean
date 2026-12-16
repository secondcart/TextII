import Game.Topics.Maps

World "Maps"
Level 2
Title "異なる入力でも同じ値"

Introduction "
写像のグラフでは、第一成分を入力と決めると第二成分はただ一つに決まります。入力と出力を取り違えないようにします。

一つの入力に一つの出力が対応しますが、異なる入力が同じ出力を持っても構いません。
"

/-- 異なる入力でも同じ値。 -/
Statement (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  Hint (strict := true) "両方の平方写像を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint (strict := true) "符号の異なる実数の平方は等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
x と −x を平方すると同じ値です。一つの入力に一つの出力が定まっていても、出力から入力を一意に戻せるとは限りません。
"
