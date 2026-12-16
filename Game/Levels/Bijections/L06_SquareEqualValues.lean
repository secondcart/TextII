import Game.Topics.Bijections

World "Bijections"
Level 6
Title "平方写像の二つの値"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

単射でないことを示す反例を準備します。1 と -1 は異なる入力です。
"

/-- 平方写像の二つの値。 -/
Statement : TextII.squareMap 1 = TextII.squareMap (-1) := by
  Hint (strict := true) "二つの平方写像の値を平方の式に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint (strict := true) "1 と -1 の平方が等しいことを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
1 と −1 は異なる実数ですが、平方はどちらも 1 です。平方を取ると元の数の符号が失われます。
"
