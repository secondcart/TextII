import Game.Topics.Maps

World "Maps"
Level 1
Title "平方写像の値"

Introduction "写像の型には定義域と終域が含まれます。squareMap は実数から実数への写像で、入力 x に x² を対応させます。"

/-- 平方写像の値。表示された命題を証明してください。 -/
Statement : TextII.squareMap 3 = 9 := by
  Hint "平方写像の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.squareMap`。変数名は画面に合わせてください。"
  unfold TextII.squareMap
  Hint "3の二乗を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.squareMap

Conclusion "定義を展開すれば、既習の等式の問題になります。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 平方写像の定義を展開します。 Lean：`unfold TextII.squareMap`\n2. 具体的な数値を計算する。 3の二乗を計算します。 Lean：`norm_num`"
