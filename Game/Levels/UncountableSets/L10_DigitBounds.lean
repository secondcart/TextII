import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 10
Title "実数に変換した桁の範囲"

Introduction "ここからは解析学の先取りです。二進級数には 0.1000… と 0.0111… の一致があるため、三進級数の桁0と2を使います。"

/-- 実数に変換した桁の範囲。 -/
Statement (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  Hint "false と true の場合に定義を展開し、数値の不等式を確認します。"
  Hint (hidden := true) "入力例：`cases b <;> norm_num [TextII.digit]`。変数名は画面に合わせてください。"
  cases b <;> norm_num [TextII.digit]

NewDefinition TextII.digit

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 false と true の場合に定義を展開し、数値の不等式を確認します。 Lean：`cases b <;> norm_num [TextII.digit]`"
