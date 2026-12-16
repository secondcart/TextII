import Game.Topics.Maps

World "Maps"
Level 1
Title "平方写像の値"

Introduction "
写像の型には定義域と終域が含まれます。squareMap は実数から実数への写像で、入力 x に x² を対応させます。
"

/-- 平方写像の値。 -/
Statement : TextII.squareMap 3 = 9 := by
  Hint (strict := true) "平方写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint (strict := true) "3の二乗を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.squareMap

Conclusion "
### 紙の証明
平方写像は、入力された実数をそれ自身と掛けた値を返す。定義の x に 3 を代入すると 3² = 3 × 3 = 9 である。定義を開く段階と、数値を計算する段階が分かれている。
"
