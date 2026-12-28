import Game.Topics.SetFamilies

World "SetFamilies"
Level 17
Title "半径 1/n は正である"

Introduction "
`radius n` は実数としての 1/n です。n は正の自然数なので、分母は0になりません。正の数同士の商は正です。
"

/-- 半径 1/n は正である。 -/
Statement (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  Hint "半径を定義に戻すと、分子が 1、分母が添字の値の分数です。"
  Hint (hidden := true) "入力例　`change 0 < 1 / ({n}.val : ℝ)`"
  change 0 < 1 / (n.val : ℝ)
  Hint (strict := true) "第16問の `TextII.indexCastPos` で、実数に移した分母が正であることを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 < ({n}.val : ℝ) := TextII.indexCastPos {n}`"
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint "正の数を正の数で割ると正になります。分子と分母の符号を別々に調べます。"
  Hint (hidden := true) "入力例　`apply div_pos`"
  apply div_pos
  Hint "分子は 1 で、確かに正です。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "分母については、すでに実数に移した正値性があります。"
  Hint (hidden := true) "入力例　`exact {hn}`"
  exact hn

NewDefinition TextII.radius
NewTheorem div_pos TextII.indexCastPos

Conclusion "
### 証明を振り返る
分子 1 と分母 n がともに正なので、半径 1/n も正です。このため、半径がいくら小さくなっても、中心 0 は開区間の内部にとどまります。
"
