import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 10
Title "実数に変換した桁の範囲"

Introduction "
ここからは解析学の先取りです。二進級数には 0.1000… と 0.0111… の一致があるため、三進級数の桁0と2を使います。
"

/-- 実数に変換した桁の範囲。 -/
Statement (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  Hint (strict := true) "false と true の場合に定義を展開し、数値の不等式を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b} <;> norm_num [TextII.digit]`"
  cases b <;> norm_num [TextII.digit]

NewDefinition TextII.digit

Conclusion "
### 証明を振り返る
二値を実数の 0 と 1 に読み替えると、どちらの場合も 0 以上 1 以下です。この一様な範囲を使って級数の各項を評価します。
"
