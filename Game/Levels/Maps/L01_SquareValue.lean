import Game.Topics.Maps

World "Maps"
Level 1
Title "平方写像の値"

Introduction "
`TextII.squareMap : ℝ → ℝ` は実数を受け取り、その二乗を返します。矢印の左が定義域、右が終域です。まず入力を一つ決めて、対応の規則どおりに値を求めましょう。
"

/-- 平方写像の値。 -/
Statement : TextII.squareMap 3 = 9 := by
  Hint "平方写像の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.squareMap`"
  unfold TextII.squareMap
  Hint "定義を開いた後に残った数の式を計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.squareMap

Conclusion "
### 紙の証明
平方写像は実数 x を x² に移します。定義に 3 を入れると 3² となり、3 × 3 = 9 です。Lean でも、`unfold` で規則を読み出し、`norm_num` で数値を計算しました。
"
